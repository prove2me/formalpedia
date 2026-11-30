-- Prove2me | Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:10.407942+00:00
-- url     : https://prove2.me/theorems/259f3b2a-9646-521a-9688-bed2820aec36
-- title:
--   Ph Mem Unitary
-- statement:
--   Definitions and structural lemmas for Ph Mem Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/PhMemUnitary.lean

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
abbrev ph {w : InfinitePlace L} (hw : w.IsComplex) :
    Matrix (Fin N) (Fin N) w.Completion →+* Matrix (Fin N) (Fin N) ℂ :=
  (Completion.ringEquivComplexOfIsComplex hw).toRingHom.mapMatrix
end PositivityTheory.KB.MomentRationality.Cz.Arch
namespace PositivityTheory.KB
open MomentRationality MomentRationality.RedGL MomentRationality.Cz.Arch
end PositivityTheory.KB
end


