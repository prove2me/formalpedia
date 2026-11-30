-- Prove2me | Definitions.hex_3c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VPowLatticeLeImageAddLPowOfFiniteCokernel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VPowLatticeLeImageAddLPowOfFiniteCokernel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:40.14005+00:00
-- url     : https://prove2.me/theorems/3c054b6e-05fc-5ae7-b5f4-78185264f2f4
-- title:
--   VPow Lattice Le Image Add LPow Of Finite Cokernel
-- statement:
--   Definitions and structural lemmas for VPow Lattice Le Image Add LPow Of Finite Cokernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VPowLatticeLeImageAddLPowOfFiniteCokernel.lean

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_3b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBoundStatement
import Definitions.hex_1c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVariablePowSmulEqZeroOfFiniteLengthStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobeniusStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpandStatement
import Definitions.hex_f3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobeniusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker


