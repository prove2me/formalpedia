-- Prove2me | Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:45.865895+00:00
-- url     : https://prove2.me/theorems/9baaa5dc-1925-500a-8e6e-e50a9d05578d
-- title:
--   Low Irreducible Eigenspace Sup
-- statement:
--   Definitions and structural lemmas for Low Irreducible Eigenspace Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleEigenspaceSup.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.FockLowWt
open MvPolynomial Formalism.BasicNotions.TH
end GlobalTheory.FockLowWt
end


