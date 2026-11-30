-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:50.873723+00:00
-- url     : https://prove2.me/submissions/499a000f-1eec-453f-9300-5d7ba41a8e65

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors
import Theorems.hex_ce.hex_67.Thm_ExplicitTensorBarrier694_Explicit_Found_ordinaryRank_le_iff
import Theorems.hex_a8.hex_dc.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_le_iff
import Theorems.hex_a7.hex_95.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_transform_le

open ExplicitTensorBarrier694.Explicit ExplicitTensorBarrier694.Explicit.Found
open scoped BigOperators
open Filter Topology

namespace L24Aux

/-- Restriction of the first factor by `q` covectors (the rows of `P`). -/
def restrictP {n b c q : ℕ} (S : Tensor n b c) (P : Fin q → Fin n → ℂ) : Tensor q b c :=
  fun m j k => ∑ i, P m i * S i j k

/-- `q × n` arrays with orthonormal rows. -/
def Orth (q n : ℕ) : Set (Fin q → Fin n → ℂ) :=
  {P | ∀ m m', ∑ i, star (P m i) * P m' i = if m = m' then 1 else 0}

lemma orth_isCompact (q n : ℕ) : IsCompact (Orth q n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : Orth q n = ⋂ m, ⋂ m', {P : Fin q → Fin n → ℂ |
        ∑ i, star (P m i) * P m' i = if m = m' then 1 else 0} := by
      ext P; simp [Orth]
    rw [this]
    refine isClosed_iInter fun m => isClosed_iInter fun m' => isClosed_eq ?_ continuous_const
    fun_prop
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun P hP => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h := hP m m
    simp only [if_true] at h
    have hsum : ∑ i, Complex.normSq (P m i) = 1 := by
      have : (∑ i, (Complex.normSq (P m i) : ℂ)) = 1 := by
        rw [← h]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]; rfl
      exact_mod_cast this
    have hle : Complex.normSq (P m i) ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun i => Complex.normSq (P m i))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have : ‖P m i‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hle
    nlinarith [norm_nonneg (P m i)]

lemma orth_linIndep {q n : ℕ} {P : Fin q → Fin n → ℂ} (hP : P ∈ Orth q n) :
    LinearIndependent ℂ P := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m'
  have h1 := congrArg (fun v : Fin n → ℂ => ∑ i, star (P m' i) * v i) hg
  have h2 : ∀ m, ∑ i, star (P m' i) * (g m * P m i) = g m * (if m' = m then 1 else 0) := by
    intro m; rw [← hP m' m, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Finset.mul_sum] at h1
  rw [Finset.sum_comm] at h1
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  exact h1

lemma sum_pure_rank_le {a b c : ℕ} {ι : Type*} [Fintype ι] (x : ι → Fin a → ℂ)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) :
    ordinaryRank (∑ l, pure (x l) (y l) (z l)) ≤ Fintype.card ι := by
  rw [ordinaryRank_le_iff]
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun k => x (e k), fun k => y (e k), fun k => z (e k), ?_⟩
  exact (Equiv.sum_comp e (fun l => pure (x l) (y l) (z l))).symm

/-- The contraction map as a linear map. -/
def contractL {n b c : ℕ} (S : Tensor n b c) : (Fin n → ℂ) →ₗ[ℂ] (Fin b → Fin c → ℂ) where
  toFun := contract S
  map_add' φ ψ := by funext j k; simp [contract, add_mul, Finset.sum_add_distrib]
  map_smul' t φ := by funext j k; simp [contract, Finset.mul_sum, mul_assoc]

lemma concise_eventually {n : ℕ} {T : Tensor n n n} (hT : AConcise T) {u : ℕ → Tensor n n n}
    (hu : Tendsto u atTop (𝓝 T)) : ∀ᶠ k in atTop, Function.Injective (contract (u k)) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (contractL T)
    (LinearMap.ker_eq_bot.2 hT)
  let D : Tensor n n n → Matrix (Fin n) (Fin n) ℂ :=
    fun S => Matrix.of fun i i' => L (contract S (Pi.single i' (1 : ℂ))) i
  have hDc : Continuous fun S => (D S).det := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun i' => ?_
    have hc : Continuous fun S : Tensor n n n => contract S (Pi.single i' (1 : ℂ)) := by
      unfold contract; fun_prop
    exact (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional L).comp hc)
  have hDT : (D T).det = 1 := by
    have : D T = 1 := by
      ext i i'
      simp only [D, Matrix.of_apply]
      have := congrArg (fun f => f (Pi.single i' (1 : ℂ)) i) hL
      simpa [contractL, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [this, Matrix.det_one]
  have hev := (hDc.tendsto T |>.comp hu).eventually_ne
    (show (D T).det ≠ 0 by rw [hDT]; exact one_ne_zero)
  have hmul : ∀ S φ, L (contract S φ) = (D S).mulVec φ := by
    intro S φ
    have hφ : φ = ∑ i', φ i' • Pi.single i' (1 : ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : contract S φ = contractL S φ := rfl
    rw [h0]
    conv_lhs => rw [hφ]
    simp only [map_sum, map_smul]
    funext i
    simp [Matrix.mulVec, dotProduct, D, contractL, Finset.sum_apply, mul_comm]
  filter_upwards [hev] with k hk
  intro φ ψ h
  have : (D (u k)).mulVec φ = (D (u k)).mulVec ψ := by rw [← hmul, ← hmul, h]
  exact (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hk))) this

lemma orth_basis_of {n q : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (hW : Module.finrank ℂ W = q) :
    ∃ P ∈ Orth q n, ∀ m, P m ∈ W := by
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let W' := W.map e.symm.toLinearMap
  have hW' : Module.finrank ℂ W' = q := by rw [← hW]; exact LinearEquiv.finrank_map_eq e.symm W
  let b := (stdOrthonormalBasis ℂ W').reindex (finCongr hW')
  refine ⟨fun m => e ((b m : W') : EuclideanSpace ℂ (Fin n)), ?_, ?_⟩
  · intro m m'
    have h := orthonormal_iff_ite.1 b.orthonormal m m'
    rw [← h, Submodule.coe_inner]
    simp [e, PiLp.inner_apply, mul_comm]
  · intro m
    obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.1 (b m).2
    show e ((b m : W') : EuclideanSpace ℂ (Fin n)) ∈ W
    rw [← hy']; simpa using hy

lemma key {n q r : ℕ} (hqn : q ≤ n) (S : Tensor n n n) (hS : Function.Injective (contract S))
    (hr : ordinaryRank S ≤ r) :
    n ≤ r ∧ ∃ P ∈ Orth q n, ordinaryRank (restrictP S P) ≤ r - (n - q) := by
  obtain ⟨x, y, z, hx⟩ := (ordinaryRank_le_iff S r).1 hr
  let X : Matrix (Fin r) (Fin n) ℂ := Matrix.of fun l i => x l i
  have hcon : ∀ φ, contract S φ = fun j k => ∑ l, (X.mulVec φ) l * y l j * z l k := by
    intro φ; subst hx; funext j k
    simp only [contract, ExplicitTensorBarrier694.Explicit.pure, Finset.sum_apply, X, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have hXinj : Function.Injective X.mulVec := by
    intro φ ψ h; apply hS; rw [hcon, hcon, h]
  have hrank : X.rank = n := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj (f := X.mulVecLin) (fun a b h => hXinj h)]
    simp
  have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range x)) = n := by
    have := Matrix.rank_eq_finrank_span_row X
    rw [hrank] at this; exact this.symm
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ x
  have : Finite κ := hli.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hli, hsp, hspan]
  have hnr : n ≤ r := by
    have := Fintype.card_le_of_injective a ha
    simpa [hcard] using this
  refine ⟨hnr, ?_⟩
  let g : Fin (n - q) → κ := fun t => (Fintype.equivFin κ).symm (Fin.castLE (by omega) t)
  have hg : Function.Injective g := by
    intro t t' h
    have := (Fintype.equivFin κ).symm.injective h
    exact Fin.castLE_injective _ this
  let L : Fin (n - q) → Fin r := fun t => a (g t)
  have hL : Function.Injective L := ha.comp hg
  let XJ : Matrix (Fin (n - q)) (Fin n) ℂ := Matrix.of fun t i => x (L t) i
  have hliJ : LinearIndependent ℂ (fun t => x (L t)) := hli.comp g hg
  have hrankJ : XJ.rank = n - q := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hliJ).trans (by simp)
  let W := LinearMap.ker XJ.mulVecLin
  have hW : Module.finrank ℂ W = q := by
    have h := LinearMap.finrank_range_add_finrank_ker XJ.mulVecLin
    have h2 : Module.finrank ℂ (LinearMap.range XJ.mulVecLin) = n - q := hrankJ
    simp only [Module.finrank_fin_fun] at h
    show Module.finrank ℂ (LinearMap.ker XJ.mulVecLin) = q
    omega
  obtain ⟨P, hPK, hPW⟩ := orth_basis_of W hW
  refine ⟨P, hPK, ?_⟩
  have hzero : ∀ m t, ∑ i, P m i * x (L t) i = 0 := by
    intro m t
    have h := congrFun (LinearMap.mem_ker.1 (hPW m)) t
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, XJ, Matrix.of_apply,
      Pi.zero_apply] at h
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by ring
  let px : Fin r → Fin q → ℂ := fun l m => ∑ i, P m i * x l i
  have hR : restrictP S P = ∑ l, pure (px l) (y l) (z l) := by
    subst hx; funext m j k
    simp only [restrictP, ExplicitTensorBarrier694.Explicit.pure, px, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  set s : Finset (Fin r) := (Finset.univ.image L)ᶜ with hs
  have hR2 : restrictP S P = ∑ l ∈ s, pure (px l) (y l) (z l) := by
    rw [hR]; symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    simp only [hs, Finset.mem_compl, not_not, Finset.mem_image, Finset.mem_univ,
      true_and] at hl
    obtain ⟨t, rfl⟩ := hl
    have : px (L t) = 0 := funext fun m => hzero m t
    rw [this]; funext i j k; simp [ExplicitTensorBarrier694.Explicit.pure]
  rw [hR2, ← Finset.sum_coe_sort s]
  refine (sum_pure_rank_le (fun l : s => px l) (fun l : s => y l) (fun l : s => z l)).trans ?_
  rw [Fintype.card_coe, hs, Finset.card_compl, Finset.card_image_of_injective _ hL,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

lemma restrictP_continuous {n q : ℕ} :
    Continuous fun p : Tensor n n n × (Fin q → Fin n → ℂ) => restrictP p.1 p.2 := by
  unfold restrictP; fun_prop

lemma restrict_le_restrictP {n q : ℕ} (T : Tensor n n n) (P : Fin q → Fin n → ℂ) :
    borderRank (restrict T (Submodule.span ℂ (Set.range P))) ≤ borderRank (restrictP T P) := by
  set W := Submodule.span ℂ (Set.range P)
  have hc : ∀ l, ∃ c : Fin q → ℂ, ∑ m, c m • P m = ((Module.finBasis ℂ W l : W) : Fin n → ℂ) :=
    fun l => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Module.finBasis ℂ W l).2
  choose C hC using hc
  have := borderRank_transform_le (restrictP T P) (Matrix.of fun l m => C l m)
    (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)
  convert this using 2
  funext l j k
  have hs : ∀ X : Tensor q n n, (∑ i₀, ∑ j₀, ∑ k₀, Matrix.of (fun l m => C l m) l i₀ *
      (1 : Matrix (Fin n) (Fin n) ℂ) j j₀ * (1 : Matrix (Fin n) (Fin n) ℂ) k k₀ * X i₀ j₀ k₀) =
      ∑ m, C l m * X m j k := by
    intro X
    simp [Matrix.one_apply]
  rw [hs]
  simp only [restrict, contract, ← hC l, restrictP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

end L24Aux

open L24Aux in
theorem solution {n : ℕ} (T : Tensor n n n) (hT : AConcise T)
    (q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (n : ℤ) - (q : ℤ) + (restrictionMinimum T q : ℤ) ≤ (borderRank T : ℤ) := by
  set r := borderRank T with hrdef
  have hcl : T ∈ closure {S : Tensor n n n | ordinaryRank S ≤ r} := (borderRank_le_iff T r).1 le_rfl
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (concise_eventually hT hlim)
  have hkey : ∀ k, n ≤ r ∧ ∃ P ∈ Orth q n, ordinaryRank (restrictP (u (k + N)) P) ≤ r - (n - q) :=
    fun k => key hqn (u (k + N)) (hN _ (by omega)) (hu _)
  have hnr : n ≤ r := (hkey 0).1
  choose P hPK hPr using fun k => (hkey k).2
  obtain ⟨P0, hP0K, φ, hφ, hPlim⟩ := (orth_isCompact q n).tendsto_subseq hPK
  have hulim : Tendsto (fun k => u (φ k + N)) atTop (𝓝 T) :=
    hlim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hc := (restrictP_continuous (n := n) (q := q)).tendsto (T, P0)
  have hpair : Tendsto (fun k => (u (φ k + N), P (φ k))) atTop (𝓝 (T, P0)) :=
    hulim.prodMk_nhds hPlim
  have hRlim := hc.comp hpair
  have hmem : restrictP T P0 ∈ closure {S' : Tensor q n n | ordinaryRank S' ≤ r - (n - q)} := by
    refine mem_closure_of_tendsto hRlim (Eventually.of_forall fun k => ?_)
    exact hPr (φ k)
  have hb := (borderRank_le_iff _ _).2 hmem
  have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range P0)) = q := by
    rw [finrank_span_eq_card (orth_linIndep hP0K)]; simp
  have h1 : restrictionMinimum T q ≤ borderRank (restrict T (Submodule.span ℂ (Set.range P0))) :=
    Nat.sInf_le ⟨_, hW, rfl⟩
  have h2 := restrict_le_restrictP T P0
  omega
