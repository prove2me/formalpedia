-- Prove2me | Definitions.hex_5f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDataAtLevelPrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDataAtLevelPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T04:57:22.216383+00:00
-- url     : https://prove2.me/theorems/5f928cf0-a187-503f-810d-3dda904dd6e0
-- title:
--   Hermitian Data At Level Prime
-- statement:
--   Definitions and structural lemmas for Hermitian Data At Level Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianDataAtLevelPrime.lean

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSeenPrimeConditionHermitianSideStatement
import Definitions.hex_c8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualModClassLatticeEquivQuotientStatement
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_af.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabiliserMapHyperplaneEqConjClassMapStatement
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianUpMoveAtLevelPrimePlaceStatement
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHermitianDownMoveAtLevelPrimePlaceStatement
import Definitions.hex_d2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrimeStatement
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSideClassesEqFormClassesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section


