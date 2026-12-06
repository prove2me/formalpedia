-- Prove2me | Definitions.hex_93.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorSymplecticFormAtSplitFinitePlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorSymplecticFormAtSplitFinitePlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:38.112057+00:00
-- url     : https://prove2.me/theorems/93741ea1-c52b-54ef-8bfd-56742bf5fc38
-- title:
--   Tensor Symplectic Form At Split Finite Place
-- statement:
--   Definitions and structural lemmas for Tensor Symplectic Form At Split Finite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorSymplecticFormAtSplitFinitePlace.lean

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_46.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlaceStatement
import Definitions.hex_1f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumFourSwap
import Definitions.hex_80.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairChangeBasis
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
namespace GlobalTheory.FlipMatch.SplitSymp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.FlipMatch.SplitSymp
namespace GlobalTheory.FlipMatch.SplitSymp
end GlobalTheory.FlipMatch.SplitSymp


