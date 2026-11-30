-- Prove2me | Definitions.hex_ac.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlocksLeadSandwich
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlocksLeadSandwich
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:09.847141+00:00
-- url     : https://prove2.me/theorems/ac7e2df4-34b7-5bcf-b416-35f301565e3e
-- title:
--   PBlocks Lead Sandwich
-- statement:
--   Definitions and structural lemmas for PBlocks Lead Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlocksLeadSandwich.lean

import Mathlib
import Definitions.hex_12.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
import Definitions.hex_ae.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEventualPolyLine
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
namespace BlocksLeadSandwich
def lineRestr {K : Type*} (p : MvPolynomial K ℚ) (a m : K → ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval (fun k => Polynomial.C (m k) + Polynomial.C (a k) * Polynomial.X) p
end BlocksLeadSandwich
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


