-- Prove2me | Definitions.hex_b0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransferStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:51:08.072166+00:00
-- url     : https://prove2.me/theorems/b0ed290c-202d-5e32-a95e-7783608dc23f
-- title:
--   Hermitian Skew Model Eigen Transfer Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Skew Model Eigen Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSkewModelEigenTransferStatement.lean

import Mathlib
import Definitions.hex_28.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransfer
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
open GlobalTheory.Doubling (absE)
open scoped Classical


