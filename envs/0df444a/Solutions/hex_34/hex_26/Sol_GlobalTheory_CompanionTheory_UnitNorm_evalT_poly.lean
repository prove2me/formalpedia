-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.evalT_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:15.154743+00:00
-- url     : https://prove2.me/submissions/161978e2-49e8-4efe-867b-53d7c2c41d6d

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
import Theorems.hex_25.hex_b6.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalRight_mk
import Theorems.hex_7e.hex_1a.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (S : Subring E) (hS : ∀ x, j x ∈ S) (t : O' ⊗[O] AdjoinRoot P) :
    ∃ p : E[X], evalT j P M hM t = aeval M p ∧ ∀ i, p.coeff i ∈ S := by
  have hO : ∀ a : O, algebraMap O E a ∈ S := fun a => by
    rw [← j.commutes a]; exact hS _
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp [S.zero_mem]⟩
  | tmul x r =>
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨C (j x) * f.map (algebraMap O E), ?_, fun i => ?_⟩
    · rw [evalT_tmul, evalRight_mk, map_mul, aeval_C, aeval_map_algebraMap]
    · rw [coeff_C_mul, coeff_map]; exact S.mul_mem (hS x) (hO _)
  | add a b ha hb =>
    obtain ⟨p, hp, hp'⟩ := ha
    obtain ⟨q, hq, hq'⟩ := hb
    refine ⟨p + q, by rw [map_add, hp, hq, map_add], fun i => ?_⟩
    rw [coeff_add]; exact S.add_mem (hp' i) (hq' i)
end GlobalTheory.CompanionTheory.UnitNorm
