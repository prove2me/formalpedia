-- Prove2me | Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalIntegralLiftOfOrthogon
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalIntegralLiftOfOrthogon
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:56:46.098055+00:00
-- url     : https://prove2.me/theorems/4938a8aa-5f2d-474e-8475-f301b8103ede
-- title:
--   Exists Stabilizer Nilradical Integral Lift Of Orthogon
-- statement:
--   Definitions and structural lemmas for Exists Stabilizer Nilradical Integral Lift Of Orthogon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalIntegralLiftOfOrthogon.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
namespace GlobalTheory.NilLift
section Form
variable {E : Type} [Field E] [StarRing E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
local notation "𝒽" => Formalism.UG.hform (starRingEnd E) J
end Form
end GlobalTheory.NilLift


