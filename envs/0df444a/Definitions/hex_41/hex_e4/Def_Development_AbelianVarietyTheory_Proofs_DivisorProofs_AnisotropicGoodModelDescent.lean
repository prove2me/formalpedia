-- Prove2me | Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:32.710862+00:00
-- url     : https://prove2.me/theorems/41e4df27-127f-59d2-a44b-3a3c39c6476d
-- title:
--   Anisotropic Good Model Descent
-- statement:
--   Definitions and structural lemmas for Anisotropic Good Model Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicGoodModelDescent.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_4b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExists
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitian
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSignature
import Definitions.hex_df.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLattice
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_7e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartan
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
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
namespace GlobalTheory.ThK.ComplPair
end GlobalTheory.ThK.ComplPair


