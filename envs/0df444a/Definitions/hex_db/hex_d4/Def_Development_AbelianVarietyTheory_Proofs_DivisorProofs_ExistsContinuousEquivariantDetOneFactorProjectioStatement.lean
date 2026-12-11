-- Prove2me | Definitions.hex_db.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousEquivariantDetOneFactorProjectioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousEquivariantDetOneFactorProjectioStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:52:29.918347+00:00
-- url     : https://prove2.me/theorems/dbd49722-f8bf-5491-a427-3052b1e3ab63
-- title:
--   Exists Continuous Equivariant Det One Factor Projectio Statement
-- statement:
--   Definitions and structural lemmas for Exists Continuous Equivariant Det One Factor Projectio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousEquivariantDetOneFactorProjectioStatement.lean

import Mathlib
import Definitions.hex_5f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousEquivariantDetOneFactorProjectio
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


