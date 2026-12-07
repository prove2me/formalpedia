-- Prove2me | Definitions.hex_5b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTriple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTriple
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:54:42.523509+00:00
-- url     : https://prove2.me/theorems/5b28696f-f5db-510c-90d7-0cd2fa9f21c8
-- title:
--   Config AHaar Eigen Triple
-- statement:
--   Definitions and structural lemmas for Config AHaar Eigen Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarEigenTriple.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecayStatement
import Definitions.hex_6f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompareStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedEqualStatement
import Definitions.hex_c9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFoldStatement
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
noncomputable section
namespace GlobalTheory.ConeTate
end GlobalTheory.ConeTate


