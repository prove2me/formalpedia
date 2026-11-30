-- Prove2me | solution 1 for GlobalTheory.PurityInvariants.noInv_of_pure_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:04.724907+00:00
-- url     : https://prove2.me/submissions/eb865b9e-b57a-455c-905a-e0ccc1d9ee29

import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttached
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeOfAttached
import Definitions.hex_58.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureOfAttached
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttached
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDualOfAttached
import Definitions.hex_fe.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttached
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPure
import Definitions.hex_e5.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_FrobDualOfTripleAttN
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_a2.hex_47.Thm_GlobalTheory_PurityInvariants_eigen_of_dual
import Theorems.hex_42.hex_58.Thm_GlobalTheory_PurityInvariants_isRoot_of_eigen
import Theorems.hex_b8.hex_eb.Thm_GlobalTheory_PurityInvariants_one_lt_norm
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PurityInvariants
namespace GlobalTheory.PurityInvariants
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (ι : FractionRing (D.ntw.O0 i) →+* ℂ), PureN i s ι → ∀ v, v ∉ placesOver D.host.E (D.ntw.l i) → v ∉ Spl (X := D.ntw) i → NoInv i (Tmat i s) v ∧ NoInv i (Tdual i s) v := by
  intro D i s ι hP v hl hS
  have hq := one_lt_norm v
  refine ⟨fun A hA x hx => ?_, fun A hA x hx => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_isFrob (F := D.host.E) hA
    by_contra hx0
    have h1 := isRoot_of_eigen (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) ι (Tmat i s σ) 1 x hx0
      (by rw [one_smul]; exact hx σ hσ.1)
    have h2 := hP v hl hS A hA σ hσ _ h1
    rw [map_one, norm_one] at h2
    linarith
  · obtain ⟨σ, hσ⟩ := exists_isFrob (F := D.host.E) hA
    by_contra hx0
    have hdet : IsUnit (Tmat i s σ).det := by
      rw [← Tgl_coe]
      exact Matrix.isUnits_det_units _
    have he : ((eps0 D.ntw i σ : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) = (normV v : ℕ) := by
      have h := cycZ_of_isFrob (F := D.host.E) (l := D.ntw.l i) hl hA hσ
      show algebraMap ℤ_[D.ntw.l i] (D.ntw.O0 i) _ = _
      rw [← map_natCast (algebraMap ℤ_[D.ntw.l i] (D.ntw.O0 i))]
      exact congrArg _ h
    have h0 := eigen_of_dual (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) (Tmat i s σ) hdet _ x (hx σ hσ.1)
    have h1 := isRoot_of_eigen (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) ι _ _ x hx0 h0
    rw [Matrix.charpoly_transpose] at h1
    have h2 := hP v hl hS A hA σ hσ _ h1
    rw [he, map_natCast, map_natCast, Complex.norm_natCast] at h2
    linarith
end GlobalTheory.PurityInvariants
