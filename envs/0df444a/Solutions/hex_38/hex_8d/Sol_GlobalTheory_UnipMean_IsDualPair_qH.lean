-- Prove2me | solution 1 for GlobalTheory.UnipMean.IsDualPair.qH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:48.844499+00:00
-- url     : https://prove2.me/submissions/2d1c7846-a00f-44b6-a072-6fa206e40762

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_UnipMean_IsDualPair_pH
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} (W : HSp D) {s : ℕ}
variable {W}
variable {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
namespace GlobalTheory.UnipMean
namespace IsDualPair
theorem _root_.solution (h : IsDualPair W C C' L B) : (C' * B)ᴴ * W.gram = W.gram * (C * L) := by
  have := congrArg Matrix.conjTranspose h.pH
  rw [Matrix.conjTranspose_mul _ W.gram, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul W.gram,
    gram_conjTranspose] at this
  exact this.symm
end IsDualPair
end GlobalTheory.UnipMean
