-- Prove2me | Definitions.hex_c9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHypothesisInHalfGeometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHypothesisInHalfGeometry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:02:45.788736+00:00
-- url     : https://prove2.me/theorems/c9ef41ae-ed0b-5c5f-81b7-96afa5ffe81e
-- title:
--   Rational Hypothesis In Half Geometry
-- statement:
--   Definitions and structural lemmas for Rational Hypothesis In Half Geometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHypothesisInHalfGeometry.lean

import Mathlib
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullHeckeRealDatMovedReadings
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfSpan
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLeOfAntilinear
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.BigOn GlobalTheory.BigOn.Exp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RealGeo GlobalTheory.Unframe GlobalTheory.UnframePt
set_option autoImplicit false
noncomputable section
end


