-- Prove2me | Definitions.hex_92.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingGramLatticeFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingGramLatticeFirst
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:08.191477+00:00
-- url     : https://prove2.me/theorems/9285643c-b94b-53df-aa1c-33dede53981e
-- title:
--   Doubling Gram Lattice First
-- statement:
--   Definitions and structural lemmas for Doubling Gram Lattice First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingGramLatticeFirst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingStabilizerCompactStatement
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizersStatement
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
open GlobalTheory.Doubling
noncomputable section
namespace GlobalTheory.DoublingZeta
end GlobalTheory.DoublingZeta


