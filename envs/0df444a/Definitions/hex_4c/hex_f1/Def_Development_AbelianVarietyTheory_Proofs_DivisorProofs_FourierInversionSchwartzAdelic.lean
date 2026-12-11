-- Prove2me | Definitions.hex_4c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierInversionSchwartzAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierInversionSchwartzAdelic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:35:18.127097+00:00
-- url     : https://prove2.me/theorems/4cf121d8-2508-55a4-8df1-91bdcb45ac63
-- title:
--   Fourier Inversion Schwartz Adelic
-- statement:
--   Definitions and structural lemmas for Fourier Inversion Schwartz Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierInversionSchwartzAdelic.lean

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
import Definitions.hex_96.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversion
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Definitions.hex_b8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyRealStatement
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaAdelicHaarEqMapProductMeasureStatement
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
namespace GlobalTheory.TamFourier
end GlobalTheory.TamFourier
end


