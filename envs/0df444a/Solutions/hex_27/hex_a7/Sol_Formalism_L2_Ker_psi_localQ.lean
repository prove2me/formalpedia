-- Prove2me | solution 1 for Formalism.L2.Ker.psi_localQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:16.448632+00:00
-- url     : https://prove2.me/submissions/f25d2522-1bc5-471f-8141-b1d9a8b862a9

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution (al : L.β m2) (b : L.β (m2 + 1)) (hPsi : PsiLaw Ch sel mu cst L m2 al b) (hPsiQ : PsiLawQ Ch sel mu cst L m2 al b)
    (g₀ : FrmG (L.levG m2 al) (L.levQ m2 al)) (g : FrmG (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b)) (w : rowSG Pr sel mu)
    (κ₀ : ↥(GLint X.E (R.N m2) w.1)) (κ : ↥(GLint X.E (R.N (m2 + 1)) w.1))
    (hκr₀ : ∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N m2) w.1, redV w.1 (κ₀.1 x) =
      (((g₀.2.1 : GLG X.E (R.N m2) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x))
    (hκQ₀ : ∀ hw : w.1 ∉ Pr.vGs, κ₀ = ((g₀.2.2 : GLQ X.E (R.N m2) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹)
    (hκr : ∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N (m2 + 1)) w.1, redV w.1 (κ.1 x) =
      (((g.2.1 : GLG X.E (R.N (m2 + 1)) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x))
    (hκQ : ∀ hw : w.1 ∉ Pr.vGs, κ = ((g.2.2 : GLQ X.E (R.N (m2 + 1)) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹)
    (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))) :
    rhoS Ch sel mu m2 w (LinearEquiv.det κ₀.1 : X.Eˣ) * rhoT Ch sel mu m2 w (LinearEquiv.det κ.1 : X.Eˣ) *
        PsiAt Ch sel mu cst m2 w (L.h m2 al w) (κ.1.symm.toLinearMap ∘ₗ x₀ ∘ₗ κ₀.1.toLinearMap) (κ.1.symm y') =
      locChr sel mu (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b) g w * (locChr sel mu (L.levG m2 al) (L.levQ m2 al) g₀ w)⁻¹ *
        PsiAt Ch sel mu cst m2 w (L.h m2 al w) x₀ y' := by
  unfold locChr
  by_cases hw : w.1 ∈ Pr.vGs
  · rw [dif_pos hw, dif_pos hw, ← Units.val_inv_eq_inv_val]
    exact hPsi w hw _ _ κ₀ κ (hκr₀ hw) (hκr hw) x₀ y'
  · rw [dif_neg hw, dif_neg hw, ← Units.val_inv_eq_inv_val]
    have hk := hκQ₀ hw
    have hk' := hκQ hw
    subst hk
    subst hk'
    exact hPsiQ w hw
      ⟨(g₀.2.2 : GLQ X.E (R.N m2) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩, g₀.2.2.2 _ (Set.mem_univ _)⟩
      ⟨(g.2.2 : GLQ X.E (R.N (m2 + 1)) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩, g.2.2.2 _ (Set.mem_univ _)⟩ x₀ y'
end Formalism.L2.Ker
