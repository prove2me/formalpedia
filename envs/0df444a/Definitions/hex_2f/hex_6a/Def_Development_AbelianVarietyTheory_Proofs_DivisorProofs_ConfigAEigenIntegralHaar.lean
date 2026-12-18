-- Prove2me | Definitions.hex_2f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralHaar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralHaar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:24:45.96876+00:00
-- url     : https://prove2.me/theorems/2f6a665b-7257-58ee-aa57-37813abc58b6
-- title:
--   Config AEigen Integral Haar
-- statement:
--   Definitions and structural lemmas for Config AEigen Integral Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenIntegralHaar.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugateInverse
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentityStatement
import Definitions.hex_0e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHaarEigenUnfoldingStatement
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
open GlobalTheory.Doubling (absE)
noncomputable section


