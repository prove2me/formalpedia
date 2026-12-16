-- Prove2me | Definitions.hex_48.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:30:05.914496+00:00
-- url     : https://prove2.me/theorems/482182bd-3e4a-5039-83b3-63e8a7275bc3
-- title:
--   Anisotropic Theta Lift Twist Identity Statement
-- statement:
--   Definitions and structural lemmas for Anisotropic Theta Lift Twist Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftTwistIdentityStatement.lean

import Mathlib
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentity
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


