-- Prove2me | solution 1 for GlobalTheory.T.nearTerms_moderate_points_one_type_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:15:29.888272+00:00
-- url     : https://prove2.me/submissions/4ba0caae-0460-4727-903a-4177df708c8c

import Mathlib
import Definitions.hex_4c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTermsModeratePointsOneTypeBound
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_13.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTermsModeratePointsOneTypeBoundStatement
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_01.hex_af.Thm_GlobalTheory_CountSteps_steps
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_Dec_countHyp_numerics
import Theorems.hex_32.hex_94.Thm_GlobalTheory_FlagPush_lintegral_type_le
import Theorems.hex_da.hex_17.Thm_GlobalTheory_FlagPush_simplex_meas
import Theorems.hex_56.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NearNonzeroTerms_nearAbs_eq_zero
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_NearCount_exists_chain
import Theorems.hex_ef.hex_14.Thm_GlobalTheory_NearCount_finrank_piece
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_NearCount_finrank_sp
import Theorems.hex_95.hex_b8.Thm_GlobalTheory_NearCount_mem_lowSet
import Theorems.hex_a3.hex_9c.Thm_GlobalTheory_NearCount_mem_perpIn
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_NearCount_norm_opJ
import Theorems.hex_30.hex_23.Thm_GlobalTheory_NearCount_op_mem
import Theorems.hex_31.hex_cd.Thm_GlobalTheory_NearCount_op_sub
import Theorems.hex_2b.hex_3d.Thm_GlobalTheory_NearCount_pow_le_pow_ratio
import Theorems.hex_35.hex_61.Thm_GlobalTheory_NearCount_sp_mono
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_NearCount_sp_orth
import Theorems.hex_47.hex_42.Thm_GlobalTheory_NearCount_sp_skew
import Theorems.hex_06.hex_d2.Thm_GlobalTheory_NearLower_nearSet_eq
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_NearType_integral_count_dens
import Theorems.hex_f8.hex_dd.Thm_GlobalTheory_NearType_layerProd_meas
import Theorems.hex_33.hex_af.Thm_GlobalTheory_NearType_tsum_le_card
import Theorems.hex_84.hex_4b.Thm_GlobalTheory_PointFlag_flag_spec
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_fa.hex_f7.Thm_GlobalTheory_SizeSubToQuot_size_ineq_sub_to_quot
import Theorems.hex_d1.hex_c4.Thm_GlobalTheory_SplitRadical_isRadical_span_of_ncard_primesOver
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_exists_real_submodule_block_finrank_le
import Theorems.hex_57.hex_39.Thm_GlobalTheory_exists_submodule_skew_block_finrank_le
import Theorems.hex_0a.hex_24.Thm_GlobalTheory_finite_and_ncard_le_prod_of_levels
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_infDist_le_norm_block_mul
import Theorems.hex_e9.hex_1a.Thm_GlobalTheory_lowering_difference_of_isometries
import Theorems.hex_e4.hex_b3.Thm_GlobalTheory_packing_geometric_mean_subspaces
import Theorems.hex_d3.hex_89.Thm_GlobalTheory_prod_first_blocks_by_layers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
theorem block_count (a : ℕ) (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : G 0 = ⊥)
    (hmono : Monotone G) (hsat : ∀ p, IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (G p))
    (hperp : ∀ p ≤ 2 * a + 1, ∀ y, y ∈ G (2 * a + 1 - p) ↔ y ∈ G (2 * a + 1) ∧ ∀ s ∈ G p, hf I s y = 0)
    (hrk : ∀ p ≤ 2 * a + 1, rkK (G (2 * a + 1 - p)) + rkK (G p) = I.n)
    (q p : ℕ) (hqp : q < p) (hle : q + p ≤ 2 * a) (lo hi : ℝ) (hlo0 : 0 < lo) (hhi0 : 0 < hi)
    (hlo : ∀ N, G q < N → N ≤ lamX I x → lo ≤ sizeQ (bas I) (frm I x) N (G q))
    (hhi : G (p + 1) ≠ ⊥ → largestSize (bas I) (frm I x) (G (p + 1)) ≤ hi)
    (de : ℝ) (hde : 0 < de) (T : Finset (Matrix (Fin I.n) (Fin I.n) I.E))
    (hT : (↑T : Set _) ⊆ lowSet I x a G de)
    (hlev : ∀ γ ∈ T, ∀ γ' ∈ T, ∀ q' p' : ℕ, q' < p' → q' + p' ≤ 2 * a → p' - q' < p - q →
      ∀ y ∈ G (p' + 1), (γ - γ') *ᵥ y ∈ G q')
    (hsep : ∀ γ ∈ T, ∀ γ' ∈ T, (∀ y ∈ G (p + 1), (γ - γ') *ᵥ y ∈ G q) → γ = γ') :
    (T.card : ℝ) ≤ (1 + 2 * (2 * de) / (lo / hi)) ^ (dimB I a G q p * I.f) := by
  have := I.cm.cmUnram.1
  rcases T.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hadj := fun γ (hγ : γ ∈ T) γ' (hγ' : γ' ∈ T) =>
    GlobalTheory.lowering_difference_of_isometries I.E (𝓞 I.E) I.n I.J I.J_herm a G h0 hmono hperp γ γ' (hT hγ).1 (hT hγ').1
      (hT hγ).2.1 (hT hγ').2.1 (p - q) (by omega) (hlev γ hγ γ' hγ')
  have horth : ∀ i k, i + k ≤ 2 * a + 1 → ∀ s ∈ G i, ∀ y ∈ G k, hf I s y = 0 := fun i k h s hs y hy =>
    ((hperp i (by omega) y).1 (hmono (by omega) hy)).2 s hs
  let E := fun w => sp I x w (G (p + 1)) ⊓ (sp I x w (G p))ᗮ
  let E' := fun w => sp I x w (G (2 * a - q + 1)) ⊓ (sp I x w (G (2 * a - q)))ᗮ
  have hE : ∀ w r, Module.finrank ℂ ↥(sp I x w (G (r + 1)) ⊓ (sp I x w (G r))ᗮ) = rho I G r := by
    intro w r
    rw [finrank_piece (sp_mono I x w (hmono (Nat.le_succ r))), finrank_sp, finrank_sp, rho]
  let blk := fun w (φ : Matrix (Fin I.n) (Fin I.n) I.E) =>
    (E' w).starProjection ∘L (sg I w ∘L op I x w φ) ∘L (E w).starProjection
  have hsub : ∀ w φ ψ, blk w φ - blk w ψ = blk w (φ - ψ) := by
    intro w φ ψ
    simp only [blk, op_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  have hU : ∀ w, ∃ U : Submodule ℝ (Hn I.n →L[ℂ] Hn I.n), Module.finrank ℝ U ≤ dimB I a G q p ∧
      ∀ γ ∈ T, blk w (γ - γ₀) ∈ U := by
    intro w
    by_cases h : q + p = 2 * a
    · obtain ⟨U, h1, h2⟩ := GlobalTheory.exists_submodule_skew_block_finrank_le I.n (E w)
      refine ⟨U, by rw [dimB, if_pos h, ← hE w p]; exact h1, fun γ hγ => ?_⟩
      have hp : 2 * a - q = p := by omega
      simp only [blk, E', hp]
      refine h2 _ fun u hu z hz => sp_skew I x w _ (A := G (p + 1)) ?_ u hu.1 z hz.1
      exact fun s hs y hy => (hadj γ hγ γ₀ hγ₀).2 p p (by omega) (by omega) (by omega) s hs y hy
    · obtain ⟨U, h1, h2⟩ := GlobalTheory.exists_real_submodule_block_finrank_le I.n (E w) (E' w)
      exact ⟨U, by rw [dimB, if_neg h, ← hE w p, ← hE w (2 * a - q)]; exact h1, fun γ _ => h2 _⟩
  choose U hU1 hU2 using hU
  have hnorm : ∀ w φ, ‖blk w φ‖ ≤ ‖op I x w φ‖ := by
    intro w φ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    simp only [blk, ContinuousLinearMap.comp_apply]
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    rw [sg, norm_opJ]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) (norm_nonneg _))
  have hf' : Fintype.card (InfinitePlace I.E) = I.f := (FrameMajorant.frames_give_majorants I x).2.1
  have : FiniteDimensional ℝ (Hn I.n →L[ℂ] Hn I.n) := Module.Finite.trans ℂ _
  rw [← hf']
  refine GlobalTheory.packing_geometric_mean_subspaces (InfinitePlace I.E) (Hn I.n →L[ℂ] Hn I.n) U _ hU1 _ T
    (fun γ w => blk w (γ - γ₀)) (lo / hi) (2 * de) (div_pos hlo0 hhi0) (by positivity) ?_ ?_
  · intro γ hγ w
    refine ⟨hU2 w γ hγ, (hnorm w _).trans ?_⟩
    have : γ - γ₀ = (γ - 1) - (γ₀ - 1) := by abel
    rw [this, op_sub]
    have h1 := (hT hγ).2.2 w
    have h2 := (hT hγ₀).2.2 w
    exact (norm_sub_le _ _).trans (by linarith)
  · intro γ hγ γ' hγ' hne
    have hex : ∃ y ∈ G (p + 1), (γ - γ') *ᵥ y ∉ G q := by
      by_contra hcon
      push Not at hcon
      exact hne (hsep γ hγ γ' hγ' hcon)
    have hD := (hadj γ hγ γ' hγ').1
    have hA : ∀ y ∈ G (p + 1), (γ - γ') *ᵥ y ∈ G (q + 1) := fun y hy => by
      have := hD (p + 1) (by omega) y hy
      rwa [show p + 1 - (p - q) = q + 1 by omega] at this
    have hA' : ∀ y ∈ G p, (γ - γ') *ᵥ y ∈ G q := fun y hy => by
      have := hD p (by omega) y hy
      rwa [show p - (p - q) = q by omega] at this
    have hFG := (GlobalTheory.PointLattice.lamX_selfDual I x).2.1
    have hne0 : G (p + 1) ≠ ⊥ := by
      obtain ⟨y, hy, hy'⟩ := hex
      intro h
      rw [h, Submodule.mem_bot] at hy
      exact hy' (by rw [hy, Matrix.mulVec_zero]; exact zero_mem _)
    simp only [hsub, sub_sub_sub_cancel_right]
    refine GlobalTheory.SizeSubToQuot.size_ineq_sub_to_quot I.E I.n (frm I x) (FrameMajorant.frm_unit I x) (γ - γ') (G (p + 1)) (lamX I x)
      (G q) (Submodule.FG.of_le hFG (hsat _).1) hFG (hsat q) (fun y hy => (hsat _).1 (hA y hy)) hex lo hi hlo0
      hlo (hhi hne0) (fun w => ‖blk w (γ - γ')‖) (fun w => norm_nonneg _) fun w u hu => ?_
    refine GlobalTheory.infDist_le_norm_block_mul I.n (sp I x w (G (p + 1))) (sp I x w (G p)) (sp I x w (G (q + 1)))
      (sp I x w (G q)) (sp I x w (G (2 * a - q + 1))) (sp I x w (G (2 * a - q))) (sg I w)
      (op I x w (γ - γ')) (norm_opJ _) (sp_mono I x w (hmono (Nat.le_succ _)))
      (sp_mono I x w (hmono (Nat.le_succ _))) (sp_orth I x w (horth _ _ (by omega)))
      (sp_orth I x w (horth _ _ (by omega))) ?_ (op_mem I x w _ hA) (op_mem I x w _ hA') u hu
    rw [finrank_sp, finrank_sp, show 2 * a - q + 1 = 2 * a + 1 - q by omega]
    exact hrk q (by omega)
end GlobalTheory.NearCount
end
end
section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
theorem core_count (a : ℕ) (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : G 0 = ⊥)
    (hmono : Monotone G) (hsat : ∀ p, IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (G p))
    (hperp : ∀ p ≤ 2 * a + 1, ∀ y, y ∈ G (2 * a + 1 - p) ↔ y ∈ G (2 * a + 1) ∧ ∀ s ∈ G p, hf I s y = 0)
    (hrk : ∀ p ≤ 2 * a + 1, rkK (G (2 * a + 1 - p)) + rkK (G p) = I.n)
    (htop : G (2 * a + 1) = lamX I x) (t : ℕ → ℝ) (ht : ∀ p, 0 < t p)
    (hlo : ∀ q < a, ∀ N, G q < N → N ≤ lamX I x → t q ≤ sizeQ (bas I) (frm I x) N (G q))
    (hhi : ∀ p ≤ 2 * a, G (p + 1) ≠ ⊥ → largestSize (bas I) (frm I x) (G (p + 1)) ≤ t p)
    (de : ℝ) (hde : 0 < de) :
    (lowSet I x a G de).Finite ∧ (((lowSet I x a G de).ncard : ℕ) : ℝ) ≤
      ∏ b ∈ ((Finset.range a) ×ˢ (Finset.range (2 * a + 1))).filter
        (fun b : ℕ × ℕ => b.1 < b.2 ∧ b.1 + b.2 ≤ 2 * a),
        (1 + 2 * (2 * de) / (t b.1 / t b.2)) ^ (dimB I a G b.1 b.2 * I.f) := by
  have hmem : ∀ q p : ℕ, q < p → q + p ≤ 2 * a → (q, p) ∈ ((Finset.range a) ×ˢ
      (Finset.range (2 * a + 1))).filter (fun b : ℕ × ℕ => b.1 < b.2 ∧ b.1 + b.2 ≤ 2 * a) := by
    intro q p h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  refine GlobalTheory.finite_and_ncard_le_prod_of_levels _ (ℕ × ℕ) _ _ (fun b => b.2 - b.1)
    (fun b γ γ' => ∀ y ∈ G (b.2 + 1), (γ - γ') *ᵥ y ∈ G b.1) _ ?_ ?_ ?_
  · intro b
    refine ⟨fun γ y _ => by simp, fun {γ γ'} h y hy => ?_, fun {γ γ' γ''} h h' y hy => ?_⟩
    · rw [← neg_sub, Matrix.neg_mulVec]; exact neg_mem (h y hy)
    · rw [← sub_add_sub_cancel γ γ' γ'', Matrix.add_mulVec]; exact add_mem (h y hy) (h' y hy)
  · intro γ hγ γ' hγ' h
    have hD := (GlobalTheory.lowering_difference_of_isometries I.E (𝓞 I.E) I.n I.J I.J_herm a G h0 hmono hperp γ γ' hγ.1 hγ'.1
      hγ.2.1 hγ'.2.1 (2 * a + 1) (by omega) (fun q p h1 h2 _ => h (q, p) (hmem q p h1 h2))).1
      (2 * a + 1) le_rfl
    rw [Nat.sub_self, h0, htop] at hD
    have hspan := (GlobalTheory.PointLattice.lamX_selfDual I x).2.2.1
    have : Matrix.toLin' (γ - γ') = 0 := by
      refine LinearMap.ext_on hspan fun y hy => ?_
      simpa [Matrix.sub_mulVec] using hD y hy
    rw [← sub_eq_zero]
    exact Matrix.toLin'.injective (by rw [this, map_zero])
  · rintro ⟨q, p⟩ hb T hT hlev hsep
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    exact block_count I x a G h0 hmono hsat hperp hrk q p hb.2.1 hb.2.2 _ _ (ht q) (ht p)
      (hlo q hb.1.1) (hhi p (by omega)) de hde T hT
      (fun γ hγ γ' hγ' q' p' h1 h2 h3 => hlev γ hγ γ' hγ' (q', p') (hmem q' p' h1 h2) h3) hsep
end GlobalTheory.NearCount
end
end
section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
theorem near_count : ∀ (I : AutInst) (x : I.GA) (de : ℝ), 0 < de → de < 1 / 4 → ∀ (a : ℕ) (j : Fin a → ℕ) (τ : Fin a → ℝ), HasType I x j τ → (nearSet I x de).Finite ∧ (((nearSet I x de).ncard : ℕ) : ℝ) ≤ layerProd I.n I.f j τ (fun la => 1 + 12 * de / la) := by
  intro I x de hde hde' a j τ hty
  classical
  obtain ⟨G, t, h0, hmono, hsat, hperp, hLe, hLt, ht, hti, hta⟩ := exists_chain I x a j τ hty
  have hst := GlobalTheory.CountSteps.steps I x
  have htop : G (2 * a + 1) = lamX I x := by
    have := hperp 0 (by omega)
    rw [Nat.sub_zero, h0] at this
    rw [this]
    ext y
    rw [mem_perpIn]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
    rw [(Submodule.mem_bot _).1 hs]
    simp [hf, Formalism.UG.hform]
  have hrk : ∀ p ≤ 2 * a + 1, rkK (G (2 * a + 1 - p)) + rkK (G p) = I.n := fun p hp => by
    rw [hperp p hp]
    exact ((GlobalTheory.Count.PerpStep.main I x).2.2.2 _ _ (hsat p) (hsat p) le_rfl).2.1
  obtain ⟨hfin, hcard⟩ := core_count I x a G h0 hmono hsat
    (fun p hp y => by rw [hperp p hp, mem_perpIn, htop]) hrk htop t ht
    (fun q hq N h1 h2 => by
      rw [hLt q (by omega), if_neg hq.ne] at h1 ⊢
      exact (hst _ (ht q)).2.2.2.2.2.2.2.1 N h1 h2)
    (fun p hp hne => by
      rw [hLe p hp] at hne ⊢
      exact (hst _ (ht p)).2.2.2.2.1 hne) de hde
  let e : I.GA → Matrix (Fin I.n) (Fin I.n) I.E := fun g =>
    if h : g ∈ I.GFset then (h.choose : GL (Fin I.n) I.E) else 0
  have hmap : Set.MapsTo e (nearSet I x de) (lowSet I x a G de) := fun g hg => by
    have hs := hg.1.choose_spec
    simp only [e, dif_pos hg.1]
    exact mem_lowSet I x de hde hde' a G t ht hta hLe hLt g hg _ hs.1 hs.2.1 hs.2.2
  have hinj : Set.InjOn e (nearSet I x de) := fun g hg g' hg' h => by
    have hs := hg.1.choose_spec
    have hs' := hg'.1.choose_spec
    simp only [e, dif_pos hg.1, dif_pos hg'.1] at h
    refine Prod.ext (funext fun v => Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
    · exact (hs.2.1 v).trans (h ▸ (hs'.2.1 v).symm)
    · exact hs.2.2.trans (h ▸ hs'.2.2.symm)
  refine ⟨hfin.of_injOn hmap hinj, ?_⟩
  have hle : (((nearSet I x de).ncard : ℕ) : ℝ) ≤ ((lowSet I x a G de).ncard : ℕ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn e hmap hinj hfin
  refine hle.trans (hcard.trans ?_)
  rw [GlobalTheory.prod_first_blocks_by_layers a (fun q p => (1 + 2 * (2 * de) / (t q / t p)) ^ (dimB I a G q p * I.f))]
  have hτ : ∀ i, 0 < τ i := fun i => (hti i).1 ▸ ht i
  have r1 : ∀ i : Fin a, rho I G i = j i := fun i => by rw [rho, (hti i).2.2]; omega
  have r2 : ∀ i : Fin a, rho I G (2 * a - i) = j i := fun i => by
    have hi := i.2
    have e1 := hrk i (by omega)
    have e2 := hrk (i + 1) (by omega)
    have e3 := (hti i).2.2
    rw [show 2 * a + 1 - (i + 1) = 2 * a - i by omega] at e2
    rw [rho, show 2 * a - i + 1 = 2 * a + 1 - i by omega]
    omega
  have hsum : rkK (G a) = ∑ l, j l := by
    have key : ∀ m, m ≤ a → rkK (G m) = ∑ l ∈ Finset.range m, rho I G l := by
      intro m
      induction m with
      | zero => intro _; rw [h0]; simp [rkK]
      | succ m ih =>
        intro hm
        have e3 := (hti ⟨m, hm⟩).2.2
        have e4 := r1 ⟨m, hm⟩
        rw [Finset.sum_range_succ, ← ih (by omega)]
        dsimp only at e3 e4
        omega
    rw [key a le_rfl, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => r1 i
  have r3 : rho I G a = I.n - 2 * ∑ l, j l := by
    have e1 := hrk a (by omega)
    rw [show 2 * a + 1 - a = a + 1 by omega] at e1
    rw [rho]
    omega
  have hpos : ∀ q p m, 0 ≤ (1 + 2 * (2 * de) / (t q / t p)) ^ m := fun q p m => by
    have := ht q
    have := ht p
    positivity
  unfold layerProd
  refine mul_le_mul (Finset.prod_le_prod
      (fun i _ => Finset.prod_nonneg fun k _ => mul_nonneg (hpos _ _ _) (hpos _ _ _))
      fun i _ => Finset.prod_le_prod (fun k _ => mul_nonneg (hpos _ _ _) (hpos _ _ _)) fun k hk => ?_)
    (Finset.prod_le_prod (fun i _ => mul_nonneg (hpos _ _ _) (hpos _ _ _)) fun i _ => ?_)
    (Finset.prod_nonneg fun i _ => mul_nonneg (hpos _ _ _) (hpos _ _ _))
    (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => by
      have := hτ i
      have := hτ k
      positivity)
  · have hik : (i : ℕ) < k := (Finset.mem_filter.1 hk).2
    have hk' := k.2
    have := hτ i
    have := hτ k
    rw [dimB, dimB, if_neg (by omega), if_neg (by omega), r1, r2, r2, (hti i).1, (hti k).1, (hti k).2.1,
      div_inv_eq_mul]
    refine mul_le_mul (pow_le_pow_ratio hde (by positivity) ?_ _) (pow_le_pow_ratio hde (by positivity) ?_ _)
      (by positivity) (by positivity)
    · have : 0 < τ i / τ k := by positivity
      linarith
    · have : 0 < τ i * τ k := by positivity
      linarith
  · have hi := i.2
    have := hτ i
    rw [dimB, dimB, if_neg (by omega), if_pos (by omega), r2, r3, (hti i).1, hta, (hti i).2.1,
      div_inv_eq_mul]
    refine mul_le_mul (pow_le_pow_ratio hde (by positivity) (by linarith) _)
      (pow_le_pow_ratio hde (by positivity) (by nlinarith) _) (by positivity) (by positivity)
end GlobalTheory.NearCount
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.NearType
open GlobalTheory.FlagMeas
theorem near_terms_one_type : GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.Dec.NearUnip → GlobalTheory.Deep.PtBound → ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → 1 ≤ q → CountHyp B Cg n₀ d p q b → (∀ x, 1 / 2 ≤ least B.I x → GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d x = 0) ∧ ∀ (a : ℕ) (j : Fin a → ℕ), 1 ≤ a → (∀ i, 1 ≤ j i) → ∑ i, j i ≤ q → ∫⁻ x in {x | ∃ τ, HasType B.I x j τ} ∩ B.fund, {x | tauStar B q b ≤ least B.I x}.indicator (GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d) x ∂(B.I.muA B.μf) ≤ ENNReal.ofReal (mainTerm B d * (2 * GlobalTheory.FlagMeas.kapBd B.I.E p q j * (2 * B.I.f * q * (11 * q * Real.log (bigX B b))) ^ a)) := by
  intro hF hN hP B Cg n₀ d p q b hn0 hq hC
  obtain ⟨-, -, hf1, -, -, h2q, -, hmin, hdpos, hX16, htpos, hsmall, h, -, hgap, -, -, -, h120, -⟩ :=
    GlobalTheory.Dec.countHyp_numerics B Cg n₀ d p q b hn0 hC
  obtain ⟨hDS, hSig, hn0n, hq2, -, -, -, -, -, -, -, hg0p, hg0, hsplit, -⟩ := hC
  have hn1 : 1 ≤ B.I.n := by omega
  have hnpos : (0 : ℝ) < B.I.n := by exact_mod_cast (show 0 < B.I.n by omega)
  have hfpos : (0 : ℝ) < B.I.f := by exact_mod_cast (show 0 < B.I.f by omega)
  have hrad : (Ideal.span {(B.g₀ : 𝓞 B.I.E)}).IsRadical :=
    GlobalTheory.SplitRadical.isRadical_span_of_ncard_primesOver B.I.E B.g₀ hg0p hsplit

  set δ : ℝ := 3 * Real.sqrt (B.I.n * epN B) with hδdef
  obtain ⟨hnear, hδ4, hδq⟩ := hN B d (1 / 10 ^ 6) (by norm_num) (by norm_num) hn1 hg0 hrad (epN B) δ rfl rfl
  have hep : 0 < epN B := by
    unfold epN
    exact div_pos (by norm_num) (mul_pos (pow_pos hnpos 8) (pow_pos hfpos 2))
  have hδpos : 0 < δ := mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hnpos hep))
  have h120' : 120 * (B.I.n : ℝ) * ((min p q : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by rw [hmin]; exact h120
  obtain ⟨-, hbd, -, -, he1, -, -⟩ := hP B d p q h hDS hSig hgap h120'
  refine ⟨fun x hx => ?_, fun a j ha hj hjq => ?_⟩
  ·
    refine GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs_eq_zero B d x fun γ hγ => ?_
    have hmem := (hnear x γ hγ).2.2
    rw [GlobalTheory.NearLower.nearSet_eq B.I x δ hδpos hδ4 hx] at hmem
    exact hmem
  · set M : ℝ := (∏ v, d v) * (B.e 1).re with hMdef
    have hM : 0 ≤ M := mul_nonneg hdpos.le he1
    set lo : ℝ := tauStar B q b with hlodef
    have hlo2 : lo ≤ 1 / 2 := (hsmall hq).1.le
    have hmeasS : MeasurableSet {τ : Fin a → ℝ | ∀ i, lo ≤ τ i} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have hGm : Measurable (fun τ : Fin a → ℝ => {τ : Fin a → ℝ | ∀ i, lo ≤ τ i}.indicator
        (fun τ => ENNReal.ofReal (M * layerProd B.I.n B.I.f j τ (fun la => 1 + 12 * δ / la))) τ) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (layerProd_meas B.I.n B.I.f j δ))).indicator
        hmeasS

    have hΦ : ∀ x τ, HasType B.I x j τ →
        {x | tauStar B q b ≤ least B.I x}.indicator (GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d) x ≤
          {τ : Fin a → ℝ | ∀ i, lo ≤ τ i}.indicator
            (fun τ => ENNReal.ofReal (M * layerProd B.I.n B.I.f j τ (fun la => 1 + 12 * δ / la))) τ := by
      intro x τ hx
      by_cases hl : tauStar B q b ≤ least B.I x
      · obtain ⟨S, hS, -⟩ := id hx
        have h0 := ((GlobalTheory.PointFlag.flag_spec B.I x).2.2 a S τ hS).2 hn1
        have hapos : 0 < a := by omega
        have hlo : ∀ i, lo ≤ τ i := by
          intro i
          have hm : τ ⟨0, hapos⟩ ≤ τ i := hS.2.2.2.1.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
          rw [h0.2 hapos] at hm
          exact le_trans hl hm
        rw [Set.indicator_of_mem (show x ∈ {x | tauStar B q b ≤ least B.I x} from hl),
          Set.indicator_of_mem (show τ ∈ {τ : Fin a → ℝ | ∀ i, lo ≤ τ i} from hlo)]
        obtain ⟨hfin, hcount⟩ := GlobalTheory.NearCount.near_count B.I x δ hδpos hδ4 a j τ hx
        have hsub : GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearNe B d x ⊆ nearSet B.I x δ := fun γ hγ => (hnear x γ hγ.1).2.2
        calc GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d x
            ≤ ENNReal.ofReal (M * ((nearSet B.I x δ).ncard : ℝ)) :=
              tsum_le_card _ _ hsub hfin (fun y => phe B d (x⁻¹ * y * x)) M hM fun y => hbd _
          _ ≤ ENNReal.ofReal (M * layerProd B.I.n B.I.f j τ (fun la => 1 + 12 * δ / la)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcount hM)
      · simp [Set.indicator_apply, hl]
    have hfund := hF B.I B.μf B.fund B.fund_spec p q hSig h2q a j ha hj hjq (simplexH a)
      (GlobalTheory.FlagPush.simplex_meas a) le_rfl
    have hfin : B.I.muA B.μf B.fund ≠ ⊤ := hfund.2.2.1.ne
    have hint := integral_count_dens B.I.n B.I.f q a j δ lo M hjq (by omega) hδpos.le (hδq q hq2)
      htpos hlo2 hM

    have hX : 0 < bigX B b := lt_of_lt_of_le (by norm_num) hX16
    have hloX : lo * bigX B b ^ (11 * q) = 1 := by
      rw [hlodef]; unfold tauStar; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hX.ne')]
    have hL0 : 0 ≤ Real.log (1 / (2 * lo)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hL : Real.log (1 / (2 * lo)) ≤ 11 * q * Real.log (bigX B b) := by
      have h1 : 1 / (2 * lo) ≤ bigX B b ^ (11 * q) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hloX]
      calc Real.log (1 / (2 * lo)) ≤ Real.log (bigX B b ^ (11 * q)) :=
            Real.log_le_log (by positivity) h1
        _ = 11 * q * Real.log (bigX B b) := by rw [Real.log_pow]; push_cast; ring
    have hPQ : ∏ i, 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo)) ≤
        (2 * B.I.f * q * (11 * q * Real.log (bigX B b))) ^ a := by
      calc ∏ i, 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo))
          ≤ ∏ _i : Fin a, 2 * (B.I.f : ℝ) * q * (11 * q * Real.log (bigX B b)) := by
            refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
            have hji : (j i : ℝ) ≤ q := by
              exact_mod_cast le_trans (Finset.single_le_sum (fun k _ => Nat.zero_le (j k))
                (Finset.mem_univ i)) hjq
            have : 0 ≤ 2 * (B.I.f : ℝ) := by positivity
            calc 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo))
                ≤ 2 * (B.I.f : ℝ) * q * Real.log (1 / (2 * lo)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hji this) hL0
              _ ≤ 2 * (B.I.f : ℝ) * q * (11 * q * Real.log (bigX B b)) :=
                  mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmain : mainTerm B d = (B.I.muA B.μf B.fund).toReal * M := by
      rw [hMdef]; unfold mainTerm Formalism.MainNotions.S.AutInst.Dstar Formalism.MainNotions.S.AutInst.vol; ring
    calc ∫⁻ x in {x | ∃ τ, HasType B.I x j τ} ∩ B.fund,
          {x | tauStar B q b ≤ least B.I x}.indicator (GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d) x ∂(B.I.muA B.μf)
        ≤ B.I.muA B.μf B.fund * ENNReal.ofReal (GlobalTheory.FlagMeas.kapBd B.I.E p q j) *
            ∫⁻ τ in simplexH a, {τ : Fin a → ℝ | ∀ i, lo ≤ τ i}.indicator
              (fun τ => ENNReal.ofReal (M * layerProd B.I.n B.I.f j τ (fun la => 1 + 12 * δ / la))) τ *
              ENNReal.ofReal (GlobalTheory.FlagMeas.dens B.I.n B.I.f j τ) :=
          GlobalTheory.FlagPush.lintegral_type_le hF B p q hSig h2q a j ha hj hjq _ _ hGm hΦ
      _ ≤ B.I.muA B.μf B.fund * ENNReal.ofReal (GlobalTheory.FlagMeas.kapBd B.I.E p q j) *
            ENNReal.ofReal (M * 2 * ∏ i, 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo))) :=
          mul_le_mul' le_rfl hint
      _ ≤ _ := by
          by_cases hk : GlobalTheory.FlagMeas.kapBd B.I.E p q j ≤ 0
          · rw [ENNReal.ofReal_of_nonpos hk, mul_zero, zero_mul]
            positivity
          · push_neg at hk
            have hvol : 0 ≤ (B.I.muA B.μf B.fund).toReal := ENNReal.toReal_nonneg
            rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hvol,
              ← ENNReal.ofReal_mul (mul_nonneg hvol hk.le)]
            apply ENNReal.ofReal_le_ofReal
            rw [hmain]
            have hc : 0 ≤ (B.I.muA B.μf B.fund).toReal * M * (2 * GlobalTheory.FlagMeas.kapBd B.I.E p q j) :=
              mul_nonneg (mul_nonneg hvol hM) (by linarith)
            calc (B.I.muA B.μf B.fund).toReal * GlobalTheory.FlagMeas.kapBd B.I.E p q j *
                  (M * 2 * ∏ i, 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo)))
                = (B.I.muA B.μf B.fund).toReal * M * (2 * GlobalTheory.FlagMeas.kapBd B.I.E p q j) *
                    ∏ i, 2 * (B.I.f : ℝ) * j i * Real.log (1 / (2 * lo)) := by ring
              _ ≤ (B.I.muA B.μf B.fund).toReal * M * (2 * GlobalTheory.FlagMeas.kapBd B.I.E p q j) *
                    (2 * B.I.f * q * (11 * q * Real.log (bigX B b))) ^ a :=
                  mul_le_mul_of_nonneg_left hPQ hc
              _ = _ := by ring
end GlobalTheory.NearType
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.Dec.NearUnip → GlobalTheory.Deep.PtBound → ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → 1 ≤ q → CountHyp B Cg n₀ d p q b → (∀ x, 1 / 2 ≤ least B.I x → GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d x = 0) ∧ ∀ (a : ℕ) (j : Fin a → ℕ), 1 ≤ a → (∀ i, 1 ≤ j i) → ∑ i, j i ≤ q → ∫⁻ x in {x | ∃ τ, HasType B.I x j τ} ∩ B.fund, {x | tauStar B q b ≤ least B.I x}.indicator (GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d) x ∂(B.I.muA B.μf) ≤ ENNReal.ofReal (mainTerm B d * (2 * GlobalTheory.FlagMeas.kapBd B.I.E p q j * (2 * B.I.f * q * (11 * q * Real.log (bigX B b))) ^ a)) := by
  first | exact @GlobalTheory.NearType.near_terms_one_type | exact GlobalTheory.NearType.near_terms_one_type | (intros; apply GlobalTheory.NearType.near_terms_one_type <;> assumption)
