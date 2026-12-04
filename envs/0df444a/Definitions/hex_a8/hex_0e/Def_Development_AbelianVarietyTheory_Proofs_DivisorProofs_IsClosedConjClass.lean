-- Prove2me | Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:30:43.877481+00:00
-- url     : https://prove2.me/theorems/a80ecd0d-fc92-5dbe-8f3b-60c8b90f65e0
-- title:
--   Is Closed Conj Class
-- statement:
--   Definitions and structural lemmas for Is Closed Conj Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedConjClass.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_c2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrbitCentralizerAlmostAll
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMeanValueNonnegative
import Definitions.hex_19.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactCentralizerTranslate
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFinIrr
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement
import Definitions.hex_e3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointExtOfComponentsStatement
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompactsStatement
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegralStatement
import Definitions.hex_68.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryAdelicComponentAtPlaceExplicitStatement
import Definitions.hex_56.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMemStatement
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlaceStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
import Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsLocallyCompactStatement
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompactStatement
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRingStatement
import Definitions.hex_24.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHomStatement
import Definitions.hex_33.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrderCentralizerStable
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocalStatement
import Definitions.hex_3a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtFixedNearOneCommutativeCentralizerStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
abbrev xV (G : HTGroup p) (x : (AfP p ⊗[ℚ] G.C)ˣ) (v : AwayP p) : (Qv v ⊗[ℚ] G.C)ˣ :=
  Units.map (Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)).toRingHom.toMonoidHom x
abbrev yV (G : HTGroup p) (y : G.Cˣ) (v : AwayP p) : (Qv v ⊗[ℚ] G.C)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : G.C →ₐ[ℚ] Qv v ⊗[ℚ] G.C).toMonoidHom y
end GlobalTheory.OrbFinAf.AwayIrr
namespace GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf.AwayIrr
namespace GlobalTheory.OrbFinAf.AwayIrr
open GlobalTheory.OrbFinAf.TorusNorm
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf.AwayIrr
namespace GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf.AwayIrr
namespace GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf.AwayIrr
namespace GlobalTheory.OrbFinAf.AwayIrr
open scoped Pointwise
end GlobalTheory.OrbFinAf.AwayIrr


