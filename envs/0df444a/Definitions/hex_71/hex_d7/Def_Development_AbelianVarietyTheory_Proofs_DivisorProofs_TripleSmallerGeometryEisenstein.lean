-- Prove2me | Definitions.hex_71.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryEisenstein
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryEisenstein
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:54.631226+00:00
-- url     : https://prove2.me/theorems/71d76892-81ee-5f92-84f3-7ae24879d945
-- title:
--   Triple Smaller Geometry Eisenstein
-- statement:
--   Definitions and structural lemmas for Triple Smaller Geometry Eisenstein, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSmallerGeometryEisenstein.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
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
namespace GlobalTheory.LeviLineEval
end GlobalTheory.LeviLineEval


