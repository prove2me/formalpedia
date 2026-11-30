-- Prove2me | Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:25:04.879723+00:00
-- url     : https://prove2.me/theorems/aba44cdc-1407-57de-ab6a-e54b9385d195
-- title:
--   Exists Short Vector Unimodular Hermitian Lattice Rank T
-- statement:
--   Definitions and structural lemmas for Exists Short Vector Unimodular Hermitian Lattice Rank T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShortVectorUnimodularHermitianLatticeRankT.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder MatrixOrder
namespace GlobalTheory.ShortVec
theorem denseRange_emb {K : Type} [Field K] (σ : K →+* ℂ) (h : ¬ ComplexEmbedding.IsReal σ) :
    DenseRange σ := by
  obtain ⟨x, hx⟩ : ∃ x, (σ x).im ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    show ComplexEmbedding.conjugate σ = σ
    ext a
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
    exact hcon a
  let T : Subring ℂ := σ.range.topologicalClosure
  have mem : ∀ y, y ∈ closure (Set.range σ) → y ∈ T := fun y hy => by
    show y ∈ closure (σ.range : Set ℂ)
    rw [RingHom.coe_range]
    exact hy
  have hR : ∀ r : ℝ, (r : ℂ) ∈ T := fun r => mem _ <|
    map_mem_closure Complex.continuous_ofReal (Rat.denseRange_cast r)
      (fun y hy => by
        obtain ⟨q, rfl⟩ := hy
        exact ⟨(q : K), by simp⟩)
  have hz : σ x ∈ T := mem _ (subset_closure ⟨x, rfl⟩)
  show ∀ w, w ∈ closure (Set.range σ)
  intro w
  have hw : w = (w.re : ℂ) + ((w.im / (σ x).im : ℝ) : ℂ) * (σ x - ((σ x).re : ℂ)) := by
    apply Complex.ext <;> simp [hx]
  have : w ∈ T := by
    rw [hw]
    exact T.add_mem (hR _) (T.mul_mem (hR _) (T.sub_mem hz (hR _)))
  have h2 : w ∈ closure (σ.range : Set ℂ) := this
  rwa [RingHom.coe_range] at h2
theorem posDef_map {K : Type} [Field K] [StarRing K] {n : ℕ} (σ : K →+* ℂ)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (hs : ∀ a, σ (star a) = starRingEnd ℂ (σ a))
    (G : Matrix (Fin n) (Fin n) K) (hG : Gᴴ = G)
    (h : ∀ y : Fin n → K, y ≠ 0 → 0 < (σ (star y ⬝ᵥ (G *ᵥ y))).re) : (G.map σ).PosDef := by
  have hH : (G.map σ).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply]
    rw [Complex.star_def, ← hs, ← conjTranspose_apply, hG]
  set f : (Fin n → K) → (Fin n → ℂ) := fun y i => σ (y i) with hf
  have hqv : ∀ y, star (f y) ⬝ᵥ (G.map σ *ᵥ f y) = σ (star y ⬝ᵥ (G *ᵥ y)) := by
    intro y
    simp [hf, dotProduct, mulVec, map_sum, map_mul, hs]
  have hnn : ∀ y : Fin n → K, 0 ≤ star (f y) ⬝ᵥ (G.map σ *ᵥ f y) := by
    intro y
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [hqv]
      by_cases hy : y = 0
      · simp [hy]
      · simpa using (h y hy).le
    · have h1 := hH.im_star_dotProduct_mulVec_self (f y)
      simp only [RCLike.im_to_complex] at h1
      simp [h1]
  have hd : DenseRange f := DenseRange.piMap (fun _ : Fin n => denseRange_emb σ hσ)
  have hpsd : ∀ w : Fin n → ℂ, 0 ≤ star w ⬝ᵥ (G.map σ *ᵥ w) := by
    intro w
    refine hd.induction_on (p := fun w => 0 ≤ star w ⬝ᵥ (G.map σ *ᵥ w)) w ?_ hnn
    refine isClosed_le continuous_const ?_
    simp only [dotProduct, mulVec]
    fun_prop
  have hpsdM : (G.map σ).PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hH hpsd
  refine PosDef.of_dotProduct_mulVec_pos hH fun w hw => lt_of_le_of_ne (hpsd w) fun h0 => ?_
  have hk : G.map σ *ᵥ w = 0 := (hpsdM.dotProduct_mulVec_zero_iff w).1 h0.symm
  have hdet : (G.map σ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, hk⟩
  have hdσ : σ G.det = 0 := by
    rw [RingHom.map_det]
    exact hdet
  obtain ⟨y, hy, hGy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((map_eq_zero σ).1 hdσ)
  have := h y hy
  simp [hGy] at this
section
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem gram_comb {m n : ℕ} (J : Matrix (Fin m) (Fin m) E) (v : Fin n → Fin m → E)
    (c : Fin n → E) :
    star c ⬝ᵥ ((Matrix.of fun i j => star (v i) ⬝ᵥ (J *ᵥ v j)) *ᵥ c) =
      star (∑ i, c i • v i) ⬝ᵥ (J *ᵥ ∑ i, c i • v i) := by
  have key : star (∑ i, c i • v i) ⬝ᵥ (J *ᵥ ∑ i, c i • v i) =
      ∑ i, ∑ j, star (c i) * c j * (star (v i) ⬝ᵥ (J *ᵥ v j)) := by
    simp only [star_sum, star_smul, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key]
  set g := fun i j => star (v i) ⬝ᵥ (J *ᵥ v j) with hg
  have e : ∀ i j, star (v i) ⬝ᵥ (J *ᵥ v j) = g i j := fun i j => rfl
  simp only [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem star_form {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (hJ : Jᴴ = J) (x y : Fin m → E) :
    star (star x ⬝ᵥ (J *ᵥ y)) = star y ⬝ᵥ (J *ᵥ x) := by
  rw [star_dotProduct, star_mulVec, star_star, hJ, ← dotProduct_mulVec]
noncomputable def fam [IsTotallyComplex E] (hs : ∀ (φ : E →+* ℂ) (a : E), φ (star a) = starRingEnd ℂ (φ a))
    {m : ℕ} (J : Matrix (Fin m) (Fin m) E) (hJ : Jᴴ = J)
    (hp : ∀ (φ : E →+* ℂ) (y : Fin m → E), y ≠ 0 → 0 < (φ (star y ⬝ᵥ (J *ᵥ y))).re) :
    ReciprocityTheory.GeometryOfNumbersTheory.HermFam E (Fin m → E) where
  form σ x y := σ (star x ⬝ᵥ (J *ᵥ y))
  add_right σ x y z := by rw [mulVec_add, dotProduct_add, map_add]
  smul_right σ a x y := by rw [mulVec_smul, dotProduct_smul, smul_eq_mul, map_mul]
  conj_symm σ x y := by rw [← hs, star_form hJ]
  posDef σ n v hv := by
    refine posDef_map σ (IsTotallyComplex.complexEmbedding_not_isReal σ) (hs σ)
      (Matrix.of fun i j => star (v i) ⬝ᵥ (J *ᵥ v j)) ?_ ?_
    · ext i j
      rw [conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_form hJ]
    · intro y hy
      rw [gram_comb]
      refine hp σ _ fun h0 => hy ?_
      funext i
      exact Fintype.linearIndependent_iff.1 hv y h0 i
end
end GlobalTheory.ShortVec


