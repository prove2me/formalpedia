-- Prove2me | solution 1 for GlobalTheory.WtSplit.le_span_sup_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:25.870634+00:00
-- url     : https://prove2.me/submissions/86b2f283-0c6a-4c2b-bcee-81f4a7235123

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwarStatement
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensionalStatement
import Definitions.hex_5c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormulaStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeLeSpanInvariantVectorsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlaneStatement
import Definitions.hex_26.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnramified
import Theorems.hex_5d.hex_d8.Thm_P2M_GlobalTheory_WtSplit_isSemisimple_of_iSup_eigenspace__591ac9c73ee6
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.WtSplit
open Module
namespace GlobalTheory.WtSplit
theorem _root_.solution {P : Type} [AddCommGroup P] [Module ℂ P] (V : Submodule ℂ P) [FiniteDimensional ℂ V]
    {ι : Type} (A : ι → End ℂ P) (lam : ι → ℂ) (hmap : ∀ i, ∀ x ∈ V, A i x ∈ V)
    (hcomm : ∀ i j, ∀ x ∈ V, A i (A j x) = A j (A i x))
    (hss : ∀ i, V ≤ Submodule.span ℂ {x | x ∈ V ∧ ∃ c : ℂ, A i x = c • x}) :
    V ≤ Submodule.span ℂ {x | x ∈ V ∧ ∀ i, A i x = lam i • x} ⊔
      Submodule.span ℂ {x | x ∈ V ∧ ∃ i, ∃ c : ℂ, c ≠ lam i ∧ A i x = c • x} := by
  let B : ι → End ℂ V := fun i => (A i).restrict (hmap i)
  have hB : ∀ i (y : V), ((B i y : V) : P) = A i y := fun i y => rfl
  have hspan : ∀ i, ⨆ μ, (B i).eigenspace μ = ⊤ := by
    intro i
    rw [eq_top_iff]
    rintro y -
    have hy : (y : P) ∈ (⨆ μ, (B i).eigenspace μ).map V.subtype := by
      refine Submodule.span_le.2 ?_ (hss i y.2)
      rintro x ⟨hx, c, hc⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      refine Submodule.mem_iSup_of_mem c ?_
      rw [End.mem_eigenspace_iff]
      exact Subtype.ext hc
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    rwa [← this]
  have hsemi : ∀ i, (B i).IsSemisimple := fun i => isSemisimple_of_iSup_eigenspace' (hspan i)
  have hgen : ∀ i μ, (B i).maxGenEigenspace μ = (B i).eigenspace μ := fun i μ =>
    (hsemi i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have htop : ⨆ χ : ι → ℂ, ⨅ i, (B i).maxGenEigenspace (χ i) = ⊤ := by
    refine End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute B ?_ ?_
    · intro i j _
      refine LinearMap.ext fun y => Subtype.ext ?_
      exact hcomm i j y y.2
    · intro i
      simp_rw [hgen]
      exact hspan i
  intro x hx
  have hy : (⟨x, hx⟩ : V) ∈ (⨆ χ : ι → ℂ, ⨅ i, (B i).maxGenEigenspace (χ i)) := by rw [htop]; trivial
  have hle : (⨆ χ : ι → ℂ, ⨅ i, (B i).maxGenEigenspace (χ i)) ≤
      (Submodule.span ℂ {x | x ∈ V ∧ ∀ i, A i x = lam i • x} ⊔
        Submodule.span ℂ {x | x ∈ V ∧ ∃ i, ∃ c : ℂ, c ≠ lam i ∧ A i x = c • x}).comap V.subtype := by
    refine iSup_le fun χ z hz => ?_
    simp_rw [hgen] at hz
    have hz' : ∀ i, A i z = χ i • (z : P) := fun i => by
      have := (Submodule.mem_iInf _).1 hz i
      rw [End.mem_eigenspace_iff] at this
      exact congrArg Subtype.val this
    by_cases h : ∀ i, χ i = lam i
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨z.2, fun i => ?_⟩)
      show A i z = lam i • (z : P)
      rw [hz' i, h i]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Submodule.mem_sup_right (Submodule.subset_span (show (z : P) ∈ _ from ⟨z.2, i, χ i, hi, hz' i⟩))
  exact hle hy
end GlobalTheory.WtSplit
