-- Prove2me | Definitions.hex_ce.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRowOfLocalAllStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRowOfLocalAllStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T07:04:17.978402+00:00
-- url     : https://prove2.me/theorems/cebdc561-6522-53a4-bbdf-29c91a7a357c
-- title:
--   Hecke Row Of Local All Statement
-- statement:
--   Definitions and structural lemmas for Hecke Row Of Local All Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRowOfLocalAllStatement.lean

import Mathlib
import Definitions.hex_d1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRowOfLocalAll
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Fin3
attribute [local instance] Formalism.BasicNotions.Host.cmStar


