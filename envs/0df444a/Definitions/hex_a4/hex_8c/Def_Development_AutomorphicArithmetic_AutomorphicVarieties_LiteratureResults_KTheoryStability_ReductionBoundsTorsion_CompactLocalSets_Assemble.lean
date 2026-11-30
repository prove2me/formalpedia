-- Prove2me | Definitions.hex_a4.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Assemble
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Assemble
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:21:20.775289+00:00
-- url     : https://prove2.me/theorems/a48c9315-254c-5891-b5f0-be9448e7278e
-- title:
--   Assemble
-- statement:
--   Definitions and structural lemmas for Assemble, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Assemble.lean

import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ENNReal NNReal
namespace PositivityTheory.KB.LocalOverlapAverage
instance countable_O (L : Type) [Field L] [NumberField L] : Countable (𝓞 L) :=
  (RingOfIntegers.basis L).equivFun.toEquiv.injective.countable
instance countable_SL (L : Type) [Field L] [NumberField L] (N : ℕ) :
    Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 L)) :=
  @Function.Injective.countable _ (Fin N → Fin N → 𝓞 L) _
    (fun A : Matrix.SpecialLinearGroup (Fin N) (𝓞 L) => ((A : Matrix (Fin N) (Fin N) (𝓞 L)) : Fin N → Fin N → 𝓞 L))
    Subtype.val_injective
instance countable_latS (L : Type) [Field L] [NumberField L] (N : ℕ) : Countable (latS L N) := by
  unfold latS
  exact (MonoidHom.rangeRestrict_surjective _).countable
end PositivityTheory.KB.LocalOverlapAverage
end


