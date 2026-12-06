-- Prove2me | solution 2 for GlobalTheory.DefFree.exists_mult_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:02.815528+00:00
-- url     : https://prove2.me/submissions/e417bc76-db84-432d-8aad-ff089ef88b56

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_a5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefinite
import Theorems.hex_83.hex_26.Thm_GlobalTheory_DefFree_exists_form_value
import Theorems.hex_e5.hex_c0.Thm_GlobalTheory_DefFree_form_mul_level
import Theorems.hex_b5.hex_fa.Thm_GlobalTheory_DefFree_toMap_apply
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_b7.Thm_Formalism_IndefR_Lev_mem_levA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_5d.Thm_GlobalTheory_DefFree_AdelCls_mem_levA
import Theorems.hex_e0.hex_53.Thm_GlobalTheory_DefFree_evAt_apply
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_1e.hex_3d.Thm_GlobalTheory_DefiniteEnd_isMultMap_toMap
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefFree
section
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}
set_option maxHeartbeats 1000000 in
private theorem exists_mult_evAt_eq_and_vanish_off_class : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (c : CoefA V) (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank), IsInfFam θ → V.SigOK → V.IsDefinite → c.Is → IsDualPair θ M c pr → Function.Surjective pr → (∀ x, levFn β (flag1L L) x = 1) → (∀ c₀ : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)), Gam c₀ = ⊥) → ∀ (h : GA D V) (ℓ : MultilinearMap ℂ (fun τ : D.what₂.Tau => M.sm τ) ℂ), ∃ T ∈ Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)), evAt M h T = ℓ ∧ ∀ h' : GA D V, clsA V (lev D.sp.cm V.gram β (flag1L L)) h' ≠ clsA V (lev D.sp.cm V.gram β (flag1L L)) h → evAt M h' T = 0 := by
  intro D θ V S M c pr β L hθ hs hd hc hpr hsurj hχ hG h ℓ
  obtain ⟨w, hw⟩ := hsurj (PiTensorProduct.lift ℓ)
  obtain ⟨f, hf, hfx, hf0⟩ := exists_form_value c hχ hG h (c.ρ h w)
  have hM := GlobalTheory.DefiniteEnd.isMultMap_toMap hθ hs hd M hc hpr hf
  have hval : ∀ (v : M.Vec) (g : GA D V), PiTensorProduct.lift.symm (c.toMap pr f) v g =
      pr (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g))) (PiTensorProduct.tprod ℂ v) :=
    fun v g => toMap_apply c pr f v g
  have hinv : c.ρ h⁻¹ (c.ρ h w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine ⟨PiTensorProduct.lift.symm (c.toMap pr f), Submodule.subset_span ?_, ?_, ?_⟩
  · show IsMultMap θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) _
    refine { hM with lev := ?_ }
    intro v k hk g
    have hk0 : k ∈ levA V (lev D.sp.cm V.gram β (flag1L L)) := hk
    have hk' : k ∈ GfC V ∧ finE V k ∈ lev D.sp.cm V.gram β (flag1L L) := Formalism.IndefR.Lev.mem_levA.1 hk0
    have hchi : levChi V β (flag1L L) k = 1 := by
      show ((Formalism.L2.DIV.levFn β (flag1L L) (finE V k) : ℂˣ) : ℂ) = 1
      rw [hχ, Units.val_one]
    have hρ : c.ρ k⁻¹ = 1 := hc.1 _ ((GfC V).inv_mem hk'.1)
    rw [hval, hval, hchi, one_mul, form_mul_level hχ hf g hk, mul_inv_rev, map_mul, Module.End.mul_apply, hρ,
      Module.End.one_apply]
  · ext v
    rw [evAt_apply, hval, hfx, hinv, hw, PiTensorProduct.lift.tprod]
  · intro h' hne
    ext v
    rw [evAt_apply, hval, hf0 h' hne, map_zero, map_zero, LinearMap.zero_apply, MultilinearMap.zero_apply]
end
end GlobalTheory.DefFree
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefFree
namespace GlobalTheory.DefFree
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (c : CoefA V) (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank), IsInfFam θ → V.SigOK → V.IsDefinite → c.Is → IsDualPair θ M c pr → Function.Surjective pr → (∀ x, levFn β (flag1L L) x = 1) → (∀ c₀ : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)), Gam c₀ = ⊥) → ∀ (h : GA D V) (ℓ : MultilinearMap ℂ (fun τ : D.what₂.Tau => M.sm τ) ℂ), ∃ T ∈ Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)), evAt M h T = ℓ ∧ ∀ h' : GA D V, clsA V (lev D.sp.cm V.gram β (flag1L L)) h' ≠ clsA V (lev D.sp.cm V.gram β (flag1L L)) h → evAt M h' T = 0 := by
  exact exists_mult_evAt_eq_and_vanish_off_class
end GlobalTheory.DefFree
