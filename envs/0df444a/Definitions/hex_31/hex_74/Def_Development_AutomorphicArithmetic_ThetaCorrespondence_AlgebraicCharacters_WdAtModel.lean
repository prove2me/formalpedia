-- Prove2me | Definitions.hex_31.hex_74.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_WdAtModel
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_WdAtModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:13:03.561381+00:00
-- url     : https://prove2.me/theorems/3174bc3f-68e5-5dde-b4ef-e8989de678cf
-- title:
--   Wd At Model
-- statement:
--   Definitions and structural lemmas for Wd At Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/WdAtModel.lean

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_90.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_PotRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Lit.CharWD GlobalTheory.Published
section SlopeTestRemainingChoices
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory.WeilRestrict Module
end SlopeTestRemainingChoices


