-- Prove2me | Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLowerBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLowerBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:30:21.121955+00:00
-- url     : https://prove2.me/theorems/926c8d21-adb4-55c1-a22b-1090b2691896
-- title:
--   Riemannian Haar Frame Ball Lower Bound Statement
-- statement:
--   Definitions and structural lemmas for Riemannian Haar Frame Ball Lower Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarFrameBallLowerBoundStatement.lean

import Mathlib
import Definitions.hex_24.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLowerBound
import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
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
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar


