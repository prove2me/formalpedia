-- Prove2me | Definitions.hex_3f.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneHeightslock
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneHeightslock
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:14.146127+00:00
-- url     : https://prove2.me/theorems/3f048ded-723d-5e03-a5fd-641507592e38
-- title:
--   MIdeal Over One Heightslock
-- statement:
--   Definitions and structural lemmas for MIdeal Over One Heightslock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneHeightslock.lean

import Mathlib
import Definitions.hex_aa.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerTail
import Definitions.hex_93.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraAlt
import Definitions.hex_96.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestRest
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
section Block
variable {F : Type} [Field F] {K : Type} {ι : K → Type} {L : Type} [Field L] [Algebra F L]
end Block
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


