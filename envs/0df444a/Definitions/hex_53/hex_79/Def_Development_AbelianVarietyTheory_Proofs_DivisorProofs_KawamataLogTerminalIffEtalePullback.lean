-- Prove2me | Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalIffEtalePullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalIffEtalePullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:46.857769+00:00
-- url     : https://prove2.me/theorems/5379c976-936f-517a-92f5-6648527372c6
-- title:
--   Kawamata Log Terminal Iff Etale Pullback
-- statement:
--   Definitions and structural lemmas for Kawamata Log Terminal Iff Etale Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KawamataLogTerminalIffEtalePullback.lean

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_92.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEq
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_24.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeDivisorEtalePullbackOrdersStatement
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorOverRestrictEtaleStatement
import Definitions.hex_7f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorLiftAlongEtaleMapStatement
import Definitions.hex_09.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTopFormPullbackNeZeroOfEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaleKlt
end GlobalTheory.EtaleKlt


