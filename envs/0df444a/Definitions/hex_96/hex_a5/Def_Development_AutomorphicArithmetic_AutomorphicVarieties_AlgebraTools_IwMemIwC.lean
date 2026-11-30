-- Prove2me | Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:26.516606+00:00
-- url     : https://prove2.me/theorems/96a5b564-57b8-4c00-8fda-4ba4988507d8
-- title:
--   Iw Mem Iw C
-- statement:
--   Definitions and structural lemmas for Iw Mem Iw C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwMemIwC.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
section Ring
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] [LinearOrder n]
theorem diag_mul {a b : GL n R} (ha : a ∈ borel R n) (hb : b ∈ borel R n) (i : n) :
    ((a * b : GL n R) : Matrix n n R) i i = (a : Matrix n n R) i i * (b : Matrix n n R) i i := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [(mem_borel R).mp ha i k h, zero_mul]
  · rw [(mem_borel R).mp hb k i h, mul_zero]
theorem diag_inv {a : GL n R} (ha : a ∈ borel R n) (i : n) :
    (a : Matrix n n R) i i * ((a⁻¹ : GL n R) : Matrix n n R) i i = 1 := by
  rw [← diag_mul ha (inv_mem ha), mul_inv_cancel, Units.val_one, one_apply_eq]
variable (n) in
def BC (C : Subgroup Rˣ) : Subgroup (GL n R) where
  carrier := {g | g ∈ borel R n ∧ ∀ i, ∃ c ∈ C, (c : R) = (g : Matrix n n R) i i}
  one_mem' := ⟨one_mem _, fun i => ⟨1, one_mem _, by simp⟩⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun i => by
    obtain ⟨c, hc, e⟩ := ha.2 i
    obtain ⟨d, hd, e'⟩ := hb.2 i
    exact ⟨c * d, mul_mem hc hd, by rw [diag_mul ha.1 hb.1, Units.val_mul, e, e']⟩⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun i => by
    obtain ⟨c, hc, e⟩ := ha.2 i
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    have := diag_inv ha.1 i
    rw [← e] at this
    exact Units.inv_eq_of_mul_eq_one_right this⟩
end Ring
section Loc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
end Loc
end UpperTheory.V.AlgebraTools


