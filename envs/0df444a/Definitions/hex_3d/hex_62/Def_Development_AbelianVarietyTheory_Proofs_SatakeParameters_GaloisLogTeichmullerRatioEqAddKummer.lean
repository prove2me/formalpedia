-- Prove2me | Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:37.847742+00:00
-- url     : https://prove2.me/theorems/3d62ea64-ef2e-55a5-a1d2-916ed933ee6e
-- title:
--   Galois Log Teichmuller Ratio Eq Add Kummer
-- statement:
--   Definitions and structural lemmas for Galois Log Teichmuller Ratio Eq Add Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisLogTeichmullerRatioEqAddKummer.lean

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
namespace GlobalTheory.Pst.StLat
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Pst.StLat


