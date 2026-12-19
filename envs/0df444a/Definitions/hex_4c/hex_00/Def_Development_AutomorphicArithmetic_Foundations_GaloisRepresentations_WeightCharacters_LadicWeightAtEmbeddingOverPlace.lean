-- Prove2me | Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_LadicWeightAtEmbeddingOverPlace
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_LadicWeightAtEmbeddingOverPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:00:33.587419+00:00
-- url     : https://prove2.me/theorems/4c00caeb-c6af-521c-b52f-34075392fd8e
-- title:
--   Ladic Weight At Embedding Over Place
-- statement:
--   Definitions and structural lemmas for Ladic Weight At Embedding Over Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/LadicWeightAtEmbeddingOverPlace.lean

import Definitions.hex_85.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_DeltaNear
import Definitions.hex_f4.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_CAllFin
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicCharacterUnitary
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
namespace UpperTheory.Gal.Wt
end UpperTheory.Gal.Wt
end


