-- Prove2me | Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:57:31.576939+00:00
-- url     : https://prove2.me/theorems/b1c4e14e-9371-56c0-bc07-86c6b16dcef4
-- title:
--   PSegre Fibres Nef
-- statement:
--   Definitions and structural lemmas for PSegre Fibres Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreFibresNef.lean

import Mathlib
import Definitions.hex_2b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTail
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_3b.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
import Definitions.hex_63.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


