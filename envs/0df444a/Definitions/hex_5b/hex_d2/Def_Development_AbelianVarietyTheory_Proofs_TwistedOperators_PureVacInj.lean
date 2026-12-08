-- Prove2me | Definitions.hex_5b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureVacInj
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureVacInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:01:37.167338+00:00
-- url     : https://prove2.me/theorems/5bd2713c-5921-55f1-ad48-dfde3199cee6
-- title:
--   Pure Vac Inj
-- statement:
--   Definitions and structural lemmas for Pure Vac Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureVacInj.lean

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPtSSubset
import Definitions.hex_12.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallModelThetaTransformInjectiveProductsStatement
import Definitions.hex_a0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtThetaTransformHeisenbergRealLineStatement
import Definitions.hex_82.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumThetaFunctionDerivativeComplexStructurStatement
import Definitions.hex_e2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMapConj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
namespace GlobalTheory.SmallGauss
open GlobalTheory.SmallDat GlobalTheory.TripleCplxAt
open scoped ComplexConjugate
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}
end GlobalTheory.SmallGauss


