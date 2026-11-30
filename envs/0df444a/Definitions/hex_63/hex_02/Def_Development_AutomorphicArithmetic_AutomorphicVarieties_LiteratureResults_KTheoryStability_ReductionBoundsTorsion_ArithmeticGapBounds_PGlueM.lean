-- Prove2me | Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:03:58.44333+00:00
-- url     : https://prove2.me/theorems/63028239-f67d-5066-814d-4f14ba3cccc5
-- title:
--   PGlue M
-- statement:
--   Definitions and structural lemmas for PGlue M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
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
namespace PositivityTheory.KB.SpectralGap.GlueM
instance instLCSL (n : ℕ) : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin n) ℂ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
instance instSCSL (n : ℕ) : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℂ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
instance instCountSL : Countable (Matrix.SpecialLinearGroup (Fin N) L) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.symm.toEquiv
  have : Countable (Matrix (Fin N) (Fin N) L) := inferInstanceAs (Countable (Fin N → Fin N → L))
  exact inferInstanceAs (Countable (Subtype _))
end PositivityTheory.KB.SpectralGap.GlueM
end


