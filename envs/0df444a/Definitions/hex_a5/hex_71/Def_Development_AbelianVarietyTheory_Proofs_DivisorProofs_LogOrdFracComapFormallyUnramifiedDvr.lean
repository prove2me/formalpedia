-- Prove2me | Definitions.hex_a5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOrdFracComapFormallyUnramifiedDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOrdFracComapFormallyUnramifiedDvr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T14:30:54.437797+00:00
-- url     : https://prove2.me/theorems/a57181d7-00c9-5894-be8f-61539b864817
-- title:
--   Log Ord Frac Comap Formally Unramified Dvr
-- statement:
--   Definitions and structural lemmas for Log Ord Frac Comap Formally Unramified Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogOrdFracComapFormallyUnramifiedDvr.lean

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_66.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeDivisorEtalePullbackOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RestrictOrd
open IsLocalRing
end GlobalTheory.RestrictOrd


