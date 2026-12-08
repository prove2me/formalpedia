-- Prove2me | solution 1 for GlobalTheory.FlatUnip.jacT_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:32:31.533938+00:00
-- url     : https://prove2.me/submissions/2176b887-3625-49c6-b3b9-f934c56692b4

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_84.hex_ee.Thm_GlobalTheory_FlatUnip_heisO_zero
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply
import Theorems.hex_b4.hex_50.Thm_GlobalTheory_MixModel_HypDec_levi_jY
import Theorems.hex_65.hex_b2.Thm_GlobalTheory_MixModel_HypDec_symplOH_incY_incY
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
namespace GlobalTheory.FlatUnip
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
    (a : GL (Fin ρ) (AE D)) (f : WO S T₀ → ℂ) : jacT ψ d S y (d.levi a) f = f := by
  have e : ∃ η, HMul.hMul (mt T (d.levi a)⁻¹) (d.incAdj S y : Mx D T.rank S.rank) = d.incY S η := by
    rw [← map_inv, d.incAdj_apply, d.incY_apply, ← Matrix.mul_assoc, d.levi_jY, Matrix.mul_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨η, e⟩ := e
  rw [jacT, cenT, ptT, e, d.incAdj_apply, d.symplOH_incY_incY, d.incY_apply, ← Matrix.mul_assoc, d.p0_jY, Matrix.zero_mul,
    heisO_zero, AddChar.map_zero_eq_one, one_smul]
end GlobalTheory.FlatUnip
