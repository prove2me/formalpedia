-- Prove2me | solution 1 for Formalism.L2.Col.mem_localization_iff_forall_localBasis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:22:57.634091+00:00
-- url     : https://prove2.me/submissions/78b41078-19c4-4c2c-b3d3-f8b458b60c67

import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Theorems.hex_d6.hex_33.Thm_Formalism_L2_Col_vl_coordF
import Theorems.hex_d0.hex_f7.Thm_Formalism_L2_Col_vl_exists_of_mem_intSpan
import Theorems.hex_33.hex_a9.Thm_Formalism_L2_Col_vl_isBasisAt_tauLat
import Theorems.hex_12.hex_03.Thm_Formalism_L2_Col_vl_map_mem_intSpan
import Theorems.hex_24.hex_d8.Thm_Formalism_L2_DIV_du_dualFr_lattice
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds
import Theorems.hex_8c.hex_86.Thm_Formalism_L2_DIV_nablaDeltaLocal_holds
import Theorems.hex_a5.hex_a7.Thm_Formalism_L2_DIV_pb_isBasisAt_dualFr
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_b6.hex_fa.Thm_Formalism_L2_DIV_tauLatticeLattice_holds
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
section Dense
variable {ι : Type} [Fintype ι] {n : ℕ}
end Dense
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
section Dense
variable {ι : Type} [Fintype ι] {n : ℕ}
end Dense
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
section Dense
variable {ι : Type} [Fintype ι] {n : ℕ}
end Dense
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
section Inj
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Inj
end Formalism.L2.Col
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] (Pl : Rows.Places K)
  (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K) (s : K →+* ℂ)
include hval
theorem solution (w : Pl.Pl) (J : Matrix (Fin n) (Fin n) E) (lam lam' : ι → DomWeight n)
    (hn : ∀ τ, (lam τ).natW = (lam' τ).natW) (M : ι → Submodule (𝓞 E) (Fin n → E)) (hM : ∀ τ, Submodule.IsLattice E (M τ))
    (F : VV K lam) :
    F ∈ localization₂ (pw w).asIdeal (delK lam fun τ => dualFr (tauLat emb τ (M τ))) ↔
      ∀ B : ι → GL (Fin n) E, (∀ τ, IsLocBasis (Pl.resChar w) (M τ : Set (Fin n → E)) (B τ)) →
        ∃ P ∈ vlIntSpan s Pl w lam', evV emb J lam s F = fnOf _ (shiftOf lam)
          (fun τ => atInf (embAt s emb) (((B τ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ) P := by
  have hbas : ∀ B : ι → GL (Fin n) E, (∀ τ, IsLocBasis (Pl.resChar w) (M τ : Set (Fin n → E)) (B τ)) →
      ∀ τ, IsBasisAt (pw w) (dualFr (tauLat emb τ (M τ))) (vlBdF emb B τ) := fun B hB τ =>
    pb_isBasisAt_dualFr (pw w) _ (tauLatticeLattice_holds E K ι n emb τ (M τ) (hM τ)).fg _
      (vl_isBasisAt_tauLat Pl pw hval emb τ w (M τ) (B τ) (hB τ))
  have hlat : ∀ τ, Submodule.IsLattice K (dualFr (tauLat emb τ (M τ))) := fun τ =>
    du_dualFr_lattice latticeBasisExists_holds _ (tauLatticeLattice_holds E K ι n emb τ (M τ) (hM τ))
  have hmem : ∀ B : ι → GL (Fin n) E, (∀ τ, IsLocBasis (Pl.resChar w) (M τ : Set (Fin n → E)) (B τ)) →
      (F ∈ localization₂ (pw w).asIdeal (delK lam fun τ => dualFr (tauLat emb τ (M τ))) ↔
        actP lam (vlBdF emb B)⁻¹ F.1 ∈ localization₂ (pw w).asIdeal (delStd K lam)) := by
    intro B hB
    have h1 : F ∈ localization₂ (pw w).asIdeal (delK lam fun τ => dualFr (tauLat emb τ (M τ))) ↔
        F.1 ∈ localization₂ (pw w).asIdeal (delP lam fun τ => dualFr (tauLat emb τ (M τ))) := Iff.rfl
    rw [h1, (nablaDeltaLocal_holds K ι n lam _ hlat (pw w) _ (hbas B hB)).2]
    constructor
    · rintro ⟨G, hG, hGF⟩
      have e : actP lam (vlBdF emb B)⁻¹ F.1 = G := by
        rw [← hGF]
        show actP lam (vlBdF emb B)⁻¹ (actP lam (vlBdF emb B) G) = G
        rw [← polyAction_mul, inv_mul_cancel, polyAction_one₂]
      rw [e]
      exact hG
    · intro h
      refine ⟨_, h, ?_⟩
      show actP lam (vlBdF emb B) (actP lam (vlBdF emb B)⁻¹ F.1) = F.1
      rw [← polyAction_mul, mul_inv_cancel, polyAction_one₂]
  constructor
  · intro h B hB
    exact ⟨_, vl_map_mem_intSpan Pl pw hval s w lam lam' hn ((hmem B hB).1 h), vl_coordF emb s J lam B F⟩
  · intro h
    have : Fact (Pl.resChar w).Prime := ⟨Pl.resChar_prime w⟩
    choose B hB using fun τ => Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (Pl.resChar w) E (M τ) (hM τ).fg (hM τ).span_eq_top
    obtain ⟨P, hP, hPe⟩ := h B hB
    obtain ⟨G, hG, rfl⟩ := vl_exists_of_mem_intSpan Pl pw hval s w lam lam' hn hP
    rw [vl_coordF emb s J lam B F] at hPe
    have hinj := fnOf_injective (gramC J (embAt s emb)) (shiftOf lam)
      (fun τ => atInf (embAt s emb) (((B τ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ)
      (fun τ => Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map (embAt s emb τ) (B τ)⁻¹)) ⟨fun _ => 1, fun _ => by simp⟩ hPe
    have hG' : actP lam (vlBdF emb B)⁻¹ F.1 = G := MvPolynomial.map_injective s s.injective hinj
    rw [hmem B hB, hG']
    exact hG
