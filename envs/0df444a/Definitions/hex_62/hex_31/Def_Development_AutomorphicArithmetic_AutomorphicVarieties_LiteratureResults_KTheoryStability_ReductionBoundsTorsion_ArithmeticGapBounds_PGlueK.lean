-- Prove2me | Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:03:58.878377+00:00
-- url     : https://prove2.me/theorems/6231578c-6e47-5019-b1fb-1c31626c99e8
-- title:
--   PGlue K
-- statement:
--   Definitions and structural lemmas for PGlue K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean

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
namespace PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
abbrev Hq (π : 𝓞 L) (hπ : π ≠ 0) : Subgroup (Gm L N) :=
  ((toK L N).range.map (MulAut.conj (qel L N π hπ)⁻¹).toMonoidHom).comap (toK L N)
abbrev iO : Matrix.SpecialLinearGroup (Fin N) (𝓞 L) →* Matrix.SpecialLinearGroup (Fin N) L :=
  Matrix.SpecialLinearGroup.map (algebraMap (𝓞 L) L)
end PositivityTheory.KB.SpectralGap.GlueK
end


