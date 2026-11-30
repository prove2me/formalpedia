-- Prove2me | Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleCupNotCoboundaryFiniteLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleCupNotCoboundaryFiniteLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:51.252402+00:00
-- url     : https://prove2.me/theorems/05be9df7-e3a8-562c-b3e5-a75c816abc8a
-- title:
--   Exists Cocycle Cup Not Coboundary Finite Level
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Cup Not Coboundary Finite Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleCupNotCoboundaryFiniteLevel.lean

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeCompactPowSmulNhdsBasisStatement
import Definitions.hex_ed.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntRingHomCongrToZModPowStatement
import Definitions.hex_3e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterCongrRootOfUnityPowStatement
import Definitions.hex_e0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePowSmulTorsionLatticeQuotientStatement
import Definitions.hex_39.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualLatticePairingEqInvUniformizerStatement
import Definitions.hex_8d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionPairingEqInvUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
namespace GlobalTheory.LocDualFin
end GlobalTheory.LocDualFin


