-- Prove2me | solution 1 for GlobalTheory.ChainScalar.inner_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:37:01.075665+00:00
-- url     : https://prove2.me/submissions/4e788ea7-cd21-493a-9dd8-83e8412f0e3e

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_23.hex_76.Thm_GlobalTheory_ChainScalar_ip_unique
import Theorems.hex_8c.hex_fa.Thm_GlobalTheory_ChainScalar_e_mem_EE
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_ChainScalar_isInnerProduct_zero_iff_isMultiplicityInner
import Theorems.hex_de.hex_bf.Thm_GlobalTheory_ChainScalar_exists_lifts
import Theorems.hex_d3.hex_07.Thm_GlobalTheory_ChainScalar_top_eq_adjoint
import Theorems.hex_04.hex_67.Thm_GlobalTheory_ChainScalar_mem_rowPart
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_SchurPolar_isMultiplicityInner_inner
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
open GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars
namespace GlobalTheory.ChainScalar
theorem _root_.solution (hM : R.IsModels) (hT : R.chain_Th) (hS : GlobalTheory.Hk3.SchurAll R) (t : T) (c : EigSys D) (Λ : ℕ → ℝ)
    (hΛ : ∀ j, j < D.R.m - 1 → StepScalar R t c j (Λ j)) (hΛ' : TopScalar R t c (Λ (D.R.m - 1)))
    {u₁ u₂ : R.HE.H} (h₁ : u₁ ∈ GlobalTheory.Hk3.EEc R (badPl R t) c) (h₂ : u₂ ∈ GlobalTheory.Hk3.EEc R (badPl R t) c)
    (z₁ : u₁ ≠ 0) (z₂ : u₂ ≠ 0) :
    ⟪LinearMap.adjoint (R.Th t) u₁, LinearMap.adjoint (R.Th t) u₂⟫_ℂ =
      ((∏ j ∈ Finset.range (D.R.m - 1 + 1), Λ j : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ := by
  have ha := (isInnerProduct_zero_iff_isMultiplicityInner (R := R) hM t (e_mem_EE (R := R) hM.HE u₁).1 (e_mem_EE (R := R) hM.HE u₂).1 _).2
    (GlobalTheory.SchurPolar.isMultiplicityInner_inner (R.MY 0) R.ν0 R.fd0 R.HE _ hM.HE u₁ u₂)
  have h0 := exists_lifts (R := R) t c Λ ((mem_rowPart (R := R) hM.HE).1 h₁)
    ((mem_rowPart (R := R) hM.HE).1 h₂) ha _ hΛ
  obtain ⟨x₁, m₁, x₂, m₂, l₁, l₂, hip⟩ := h0
  obtain ⟨hex, hsc⟩ := hΛ'
  have h0 := hex x₁ m₁
  obtain ⟨X₁, hX₁⟩ := h0
  have h0 := hex x₂ m₂
  obtain ⟨X₂, hX₂⟩ := h0
  have h0 := hsc x₁ m₁ x₂ m₂ X₁ X₂ hX₁ hX₂
  obtain ⟨b, hb1, hb2⟩ := h0
  have e₁ := top_eq_adjoint (R := R) hM hT hS t z₁ l₁ hX₁
  have e₂ := top_eq_adjoint (R := R) hM hT hS t z₂ l₂ hX₂
  have e₃ := ip_unique _ hb1 hip
  refine ((congrArg₂ (fun a b : (R.HX t).H => ⟪a, b⟫_ℂ) e₁ e₂).symm.trans hb2).trans ?_
  generalize ⟪u₁, u₂⟫_ℂ = a at e₃ ⊢
  rw [e₃, Finset.prod_range_succ, Complex.ofReal_mul]
  ring
end GlobalTheory.ChainScalar
