-- Prove2me | Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:33:24.121802+00:00
-- url     : https://prove2.me/theorems/f946ec18-cd32-5a45-b2c1-48ee1ae7e3a5
-- title:
--   Exists Unitary Of Self Dual
-- statement:
--   Definitions and structural lemmas for Exists Unitary Of Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUnitaryOfSelfDual.lean

import Mathlib
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AdaptUnitary
open NumberField IsDedekindDomain
open scoped Matrix
section Genus
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.GenusSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Genus
end GlobalTheory.AdaptUnitary


