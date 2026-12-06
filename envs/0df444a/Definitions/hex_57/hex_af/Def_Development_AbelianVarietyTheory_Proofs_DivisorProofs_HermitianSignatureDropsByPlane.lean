-- Prove2me | Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:18.952189+00:00
-- url     : https://prove2.me/theorems/57af3490-3fa5-5629-9005-458b466da55a
-- title:
--   Hermitian Signature Drops By Plane
-- statement:
--   Definitions and structural lemmas for Hermitian Signature Drops By Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSignatureDropsByPlane.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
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
namespace GlobalTheory
end GlobalTheory


