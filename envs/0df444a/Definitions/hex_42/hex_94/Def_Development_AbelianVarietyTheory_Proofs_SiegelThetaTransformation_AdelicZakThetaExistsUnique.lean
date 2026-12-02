-- Prove2me | Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:23.17685+00:00
-- url     : https://prove2.me/theorems/4294b74b-ccaf-5835-b867-ddc472bac368
-- title:
--   Adelic Zak Theta Exists Unique
-- statement:
--   Definitions and structural lemmas for Adelic Zak Theta Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdelicZakThetaExistsUnique.lean

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussRMulFactor
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisGFixOfMemLattice
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.ZakEx
open GlobalTheory.WeilVacMove
variable {D : D7} {S T : HSp D}
theorem real_add {w w' : WO S T} (h : IsRealPt w) (h' : IsRealPt w') : IsRealPt (w + w') := by
  unfold IsRealPt at *
  rw [Matrix.map_add _ (map_add (finPart D)), h, h', add_zero]
theorem real_neg {w : WO S T} (h : IsRealPt w) : IsRealPt (-w) := by
  unfold IsRealPt at *
  rw [Matrix.map_neg _ (map_neg (finPart D)), h, neg_zero]
def thick (H : AddSubgroup (WO S T)) (N : ℕ) : AddSubgroup (WO S T) where
  carrier := {w | ∃ u ∈ H, IsRealPt (w - N • u)}
  zero_mem' := ⟨0, H.zero_mem, by rw [nsmul_zero, sub_zero]; exact Matrix.map_zero _ (map_zero _)⟩
  add_mem' := by
    rintro a b ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    refine ⟨u + u', H.add_mem hu hu', ?_⟩
    rw [nsmul_add, add_sub_add_comm]
    exact real_add h h'
  neg_mem' := by
    rintro a ⟨u, hu, h⟩
    refine ⟨-u, H.neg_mem hu, ?_⟩
    rw [neg_nsmul, neg_sub_neg, ← neg_sub]
    exact real_neg h
end GlobalTheory.Ker.ZakEx


