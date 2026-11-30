-- Prove2me | Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:24.377781+00:00
-- url     : https://prove2.me/theorems/37ab9bc4-8eb6-50e6-b321-354541eaa049
-- title:
--   PDiv Group Residue Field Tate Level Section
-- statement:
--   Definitions and structural lemmas for PDiv Group Residue Field Tate Level Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupResidueFieldTateLevelSection.lean

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomLiftResiduePointFiniteFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
namespace GlobalTheory.TateResidue
open WithConv
end GlobalTheory.TateResidue


