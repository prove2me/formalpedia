-- Prove2me | Definitions.hex_a1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyReal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:59:45.744115+00:00
-- url     : https://prove2.me/theorems/a180970b-c2ef-502d-954b-2ee4fd6fa1be
-- title:
--   Adelic Fourier Mem Schwartz Totally Real
-- statement:
--   Definitions and structural lemmas for Adelic Fourier Mem Schwartz Totally Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierMemSchwartzTotallyReal.lean

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
import Definitions.hex_96.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversion
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijective
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModel
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerIntertwinerScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
noncomputable section
namespace GlobalTheory.AdelicFourierSch
open Filter GlobalTheory.WeylFourier GlobalTheory.RatWeilOp GlobalTheory.WeylBij
end GlobalTheory.AdelicFourierSch


