-- Prove2me | Definitions.hex_47.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:33.814771+00:00
-- url     : https://prove2.me/theorems/4750bd27-1157-50a3-9839-bedae0aa84ab
-- title:
--   Span For Subsingleton
-- statement:
--   Definitions and structural lemmas for Span For Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanForSubsingleton.lean

import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
def zdata (N : ℕ) : WData (Multiplicative (Fin N → ℤ)) (Multiplicative (Fin (N + 1) → ℤ)) where
  ι := { toFun := fun g => Multiplicative.ofAdd (Fin.cons 0 (Multiplicative.toAdd g))
         map_one' := by
           apply Multiplicative.toAdd.injective; funext i
           refine Fin.cases ?_ (fun j => ?_) i <;> simp
         map_mul' := fun g h => by
           apply Multiplicative.toAdd.injective; funext i
           refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  ρ := { toFun := fun p => Multiplicative.ofAdd (Fin.tail (Multiplicative.toAdd p))
         map_one' := rfl
         map_mul' := fun _ _ => rfl }
  ℓ := { toFun := fun x => (Multiplicative.toAdd (Additive.toMul x)) 0
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
  t := Multiplicative.ofAdd (Fin.cons 1 0)
  ρι := fun _ => rfl
  ρt := rfl
  ℓι := fun g => by simp
  ℓt := by simp
  tc := fun z => mul_comm _ _
  dec := fun p => by
    apply Multiplicative.toAdd.injective; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
      try rfl
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
namespace PositivityTheory.KB.SplitAffineSpectral
open PrismSpan
end PositivityTheory.KB.SplitAffineSpectral
end


