-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.general_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:49.220271+00:00
-- url     : https://prove2.me/submissions/10d340c2-6c50-4d9f-ae19-c9c7aec23a3e

import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
import Definitions.hex_03.hex_eb.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagFld
import Theorems.hex_f8.hex_18.Thm_PositivityTheory_UnitarySelfGeneration_GF_gen_map
import Theorems.hex_fa.hex_f2.Thm_PositivityTheory_UnitarySelfGeneration_GF_det_trunc_map
import Theorems.hex_21.hex_4c.Thm_PositivityTheory_UnitarySelfGeneration_GF_exists_general


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {S : Type} {r : S → ℕ} {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.GF
theorem _root_.solution {F : Type} [Field F] [Algebra Ω F] (u : ∀ σ, Matrix (Fin (r σ)) (Fin (r σ)) F)
    (hu : ∀ σ, Uni (u σ)) (hi : AlgebraicIndependent Ω (ent u)) (g : ∀ σ, Matrix (Fin (r σ)) (Fin (r σ)) Ω)
    (hg : ∀ σ, (g σ).det ≠ 0) (σ : S) (k : Fin (r σ)) :
    (trunc k ((g σ).map (algebraMap Ω F) * u σ)).det ≠ 0 := by
  choose w hw hw' using fun σ => exists_general (g σ) (hg σ)
  have key : ∀ (F : Type) [Field F] [Algebra Ω F] (u : ∀ σ, Matrix (Fin (r σ)) (Fin (r σ)) F),
      (∀ σ, Uni (u σ)) → (trunc k ((g σ).map (algebraMap Ω F) * u σ)).det =
        MvPolynomial.aeval (R := Ω) (ent u) (trunc k ((g σ).map MvPolynomial.C * gen Ω r σ)).det := by
    intro F _ _ u hu
    have := det_trunc_map (MvPolynomial.aeval (R := Ω) (ent u)).toRingHom k ((g σ).map MvPolynomial.C * gen Ω r σ)
    rw [Matrix.map_mul, gen_map u hu σ, Matrix.map_map] at this
    have e : (⇑(MvPolynomial.aeval (R := Ω) (ent u)).toRingHom ∘ ⇑MvPolynomial.C) = algebraMap Ω F := by
      funext a
      simp
    rw [e] at this
    exact this
  intro h0
  rw [key F u hu, map_eq_zero_iff _ hi] at h0
  exact hw' σ k (by rw [key _ w hw, h0, map_zero])
end PositivityTheory.UnitarySelfGeneration.GF
