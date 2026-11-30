-- Prove2me | Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdExp
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdExp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:40.757985+00:00
-- url     : https://prove2.me/theorems/2b2cb19c-dba4-5ae3-8c9b-9f834e40bed4
-- title:
--   Prod Exp
-- statement:
--   Definitions and structural lemmas for Prod Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdExp.lean

import Mathlib
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
section Model
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
end Model
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


