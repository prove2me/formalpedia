-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_factorial_mul_basisCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:47.565955+00:00
-- url     : https://prove2.me/submissions/686c1192-1932-4595-8642-0faf61eb9ded

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_02.hex_20.Thm_GroundTheory_Automorphic_exists_int_factorial_mul_of_mulVec
import Theorems.hex_f7.hex_47.Thm_P2M_GroundTheory_Automorphic_ratForm_sum_left__a5a9b4d2ada0
import Theorems.hex_c7.hex_56.Thm_P2M_GroundTheory_Automorphic_ratForm_sum_right__85ffc401290b
import Theorems.hex_35.hex_77.Thm_GroundTheory_Automorphic_eq_sum_basisCoords
import Theorems.hex_1d.hex_2d.Thm_GroundTheory_Automorphic_basisCoords_sum
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_82.hex_8b.Thm_GroundTheory_Automorphic_ratForm_ratSmul_left
import Theorems.hex_0f.hex_f2.Thm_GroundTheory_Automorphic_ratForm_ratSmul_right
import Theorems.hex_cd.hex_f4.Thm_GroundTheory_Automorphic_ratForm_self_pos
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [DecidableEq κ]
namespace GroundTheory.Automorphic
theorem _root_.solution (hreal : ∀ w : InfinitePlace K, w.IsReal) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {c₀ : ℤ} (hc₀ : c₀ ≠ 0) {L : AddSubgroup (ι → K ⊗[K] E)}
    (hQint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, (c₀ : ℚ) * ratForm H θ x y = n)
    {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K)) {x : Fin N → ι → K ⊗[K] E}
    (hli : LinearIndependent ℝ fun i => ratEmb b (x i)) (hxL : ∀ i, x i ∈ L) {M : ℚ}
    (hM : ∀ i j, |ratForm H θ (x i) (x j)| ≤ M) (y : ι → K ⊗[K] E) (hy : y ∈ L) (i : Fin N) :
    ∃ n : ℤ, ((N.factorial * ⌈|(c₀ : ℚ)| * M⌉₊ ^ N).factorial : ℚ) * basisCoords b hN hli y i = n := by
  classical
  choose Z hZ using fun (j i : Fin N) => hQint (x i) (hxL i) (x j) (hxL j)
  set Zm : Matrix (Fin N) (Fin N) ℤ := Matrix.of Z
  set c := basisCoords b hN hli y
  have hyc : y = ∑ i, (c i : K) • x i := eq_sum_basisCoords b hN hli y

  have hZc : ∀ j, ∃ m : ℤ, (Zm.map (Int.cast : ℤ → ℚ) *ᵥ c) j = m := by
    intro j
    obtain ⟨n, hn⟩ := hQint y hy (x j) (hxL j)
    refine ⟨n, ?_⟩
    rw [← hn]
    conv_rhs => rw [hyc, ratForm_sum_left', Finset.mul_sum]
    simp only [mulVec, dotProduct, Matrix.map_apply, Zm, Matrix.of_apply, ← hZ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ratForm_ratSmul_left]
    ring

  have hZ0 : Zm.det ≠ 0 := by
    intro h0
    have h0' : (Zm.map (Int.cast : ℤ → ℚ)).det = 0 := by
      have := RingHom.map_det (Int.castRingHom ℚ) Zm
      rw [h0, map_zero] at this
      simpa [RingHom.mapMatrix_apply] using this.symm
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0'
    set u := ∑ i, (v i : K) • x i
    have hu : ∀ j, ratForm H θ u (x j) = 0 := by
      intro j
      have h := congrFun hv j
      simp only [mulVec, dotProduct, Matrix.map_apply, Zm, Matrix.of_apply, ← hZ,
        Pi.zero_apply] at h
      have : (c₀ : ℚ) * ratForm H θ u (x j) = 0 := by
        rw [ratForm_sum_left', Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ratForm_ratSmul_left]
        ring
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hc₀)
    have huu : ratForm H θ u u = 0 := by
      conv_lhs => arg 4; rw [show u = ∑ i, (v i : K) • x i from rfl]
      rw [ratForm_sum_right']
      exact Finset.sum_eq_zero fun j _ => by rw [ratForm_ratSmul_right, hu, mul_zero]
    have hu0 : u = 0 := by
      by_contra hne
      have := ratForm_self_pos b hreal hθ hne
      linarith
    apply hv0
    have hc := basisCoords_sum b hN hli v
    rw [show ∑ i, ((v i : ℚ) : K) • x i = u from rfl, hu0] at hc
    rw [← hc]
    funext i
    simp [basisCoords, ratCoords_zero]

  have hZb : Zm.det.natAbs ≤ N.factorial * ⌈|(c₀ : ℚ)| * M⌉₊ ^ N := by
    have hentry : ∀ j i, |Zm j i| ≤ (⌈|(c₀ : ℚ)| * M⌉₊ : ℤ) := by
      intro j i
      have h1 : ((|Zm j i| : ℤ) : ℚ) = |(c₀ : ℚ)| * |ratForm H θ (x i) (x j)| := by
        simp only [Zm, Matrix.of_apply, Int.cast_abs, ← hZ, abs_mul]
      have h2 : |(c₀ : ℚ)| * |ratForm H θ (x i) (x j)| ≤ |(c₀ : ℚ)| * M :=
        mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _)
      have h3 : |(c₀ : ℚ)| * M ≤ (⌈|(c₀ : ℚ)| * M⌉₊ : ℚ) := Nat.le_ceil _
      have : ((|Zm j i| : ℤ) : ℚ) ≤ ((⌈|(c₀ : ℚ)| * M⌉₊ : ℤ) : ℚ) := by
        rw [h1]; push_cast; linarith
      exact_mod_cast this
    have hdet := Matrix.det_le (abv := AbsoluteValue.abs) (A := Zm) hentry
    rw [Fintype.card_fin] at hdet
    have : (Zm.det.natAbs : ℤ) ≤ ((N.factorial * ⌈|(c₀ : ℚ)| * M⌉₊ ^ N : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      simpa [nsmul_eq_mul] using hdet
    exact_mod_cast this
  exact exists_int_factorial_mul_of_mulVec Zm hZ0 _ hZb c hZc i
end GroundTheory.Automorphic
