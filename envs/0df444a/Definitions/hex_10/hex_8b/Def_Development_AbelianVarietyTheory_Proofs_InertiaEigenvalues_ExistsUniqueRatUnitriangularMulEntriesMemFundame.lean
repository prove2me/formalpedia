-- Prove2me | Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundame
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:32:07.534046+00:00
-- url     : https://prove2.me/theorems/108b2b81-a798-597b-adce-47b70375ead0
-- title:
--   Exists Unique Rat Unitriangular Mul Entries Mem Fundame
-- statement:
--   Definitions and structural lemmas for Exists Unique Rat Unitriangular Mul Entries Mem Fundame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueRatUnitriangularMulEntriesMemFundame.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
noncomputable section
namespace GlobalTheory.CellDec.RatUnip
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec.RatUnip
namespace GlobalTheory.CellDec
open GlobalTheory.CellDec.RatUnip
end GlobalTheory.CellDec


