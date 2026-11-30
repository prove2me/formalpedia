-- Prove2me | solution 1 for DeepONetError.optimal_linear_subspace
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:35:26.444384+00:00
-- url     : https://prove2.me/submissions/9dbb0260-2f7f-432d-a491-8e531c3ca132

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (nu : Measure H) (hnu : IsP2 nu)
    (lam : ℕ → ℝ) (phi : ℕ → H) (hspec : IsSpectralDecomp (uncovOp nu) lam phi)
    (p : ℕ) (hp : 1 ≤ p) :
    (∃ V : Submodule ℝ H, IsOptimalSubspace nu p V) ∧
    (∀ V : Submodule ℝ H, Module.finrank ℝ V = p →
      (IsOptimalSubspace nu p V ↔
        eigSpan (uncovOp nu) (Set.Ioi (lam (p - 1))) ≤ V ∧
          V ≤ eigSpan (uncovOp nu) (Set.Ici (lam (p - 1))))) ∧
    (lam p < lam (p - 1) → ∀ V W : Submodule ℝ H,
      IsOptimalSubspace nu p V → IsOptimalSubspace nu p W → V = W) ∧
    (∀ V : Submodule ℝ H, IsOptimalSubspace nu p V →
      projErr nu (V : Set H) = ∑' k, ENNReal.ofReal (lam (k + p))) := by
  classical
  have heig (i : ℕ) : uncovOp nu (phi i) = lam i • phi i := by
    have hs := (hspec.2.2 (phi i)).tsum_eq.symm
    rw [hs]
    simp [orthonormal_iff_ite.mp hspec.1, mul_ite, ite_smul]
  let V := Submodule.span ℝ (Set.range (fun i : Fin p => phi i))
  have hdim : Module.finrank ℝ V = p := by
    simpa [V, Function.comp_def] using finrank_span_eq_card
      (hspec.1.comp (fun i : Fin p => (i : ℕ)) Fin.val_injective).linearIndependent
  have hupper : V ≤ eigSpan (uncovOp nu) (Set.Ici (lam (p-1))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨_, hspec.2.1 (by omega : i.val ≤ p - 1), heig i⟩
  have hnorm : Integrable (fun v : H => ‖v‖ ^ 2) nu := by
    refine ⟨by fun_prop, ?_⟩
    simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using hnu.2
  have henergy (i : ℕ) : (∫ v, (inner ℝ v (phi i)) ^ 2 ∂nu) = lam i := by
    have hint : Integrable (fun v : H => inner ℝ v (phi i) • v) nu := by
      apply hnorm.mono' (by fun_prop)
      filter_upwards with v
      rw [norm_smul, Real.norm_eq_abs, pow_two]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      simpa [hspec.1.norm_eq_one i] using abs_real_inner_le_norm v (phi i)
    calc
      _ = ∫ v, inner ℝ (phi i) (inner ℝ v (phi i) • v) ∂nu := by
        congr 1
        ext v
        rw [real_inner_smul_right, real_inner_comm (phi i) v, pow_two]
      _ = inner ℝ (phi i) (uncovOp nu (phi i)) := integral_inner hint _
      _ = lam i := by simp [heig, real_inner_smul_right, hspec.1.norm_eq_one]
  have hnonneg (i : ℕ) : 0 ≤ lam i := by
    rw [← henergy i]
    exact integral_nonneg fun v => sq_nonneg _
  have hcoeff (i : ℕ) : Integrable (fun v : H => (inner ℝ v (phi i)) ^ 2) nu := by
    apply hnorm.mono' (by fun_prop)
    filter_upwards with v
    have hle : |inner ℝ v (phi i)| ≤ ‖v‖ := by
      simpa [hspec.1.norm_eq_one] using abs_real_inner_le_norm v (phi i)
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsum (s : Finset ℕ) : ∑ k ∈ s, lam k ≤ ∫ v, ‖v‖ ^ 2 ∂nu := by
    simp_rw [← henergy]
    rw [← integral_finsetSum s (fun i _ => hcoeff i)]
    apply integral_mono (integrable_finsetSum _ (fun i _ => hcoeff i)) hnorm
    intro v
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm v] using
      (hspec.1.sum_inner_products_le (s := s) v)
  have hlamSummable : Summable lam := summable_of_sum_le hnonneg hsum
  have hcoordinate (x : H) (i : ℕ) :
      inner ℝ (phi i) (uncovOp nu x) = lam i * inner ℝ (phi i) x := by
    have hs := ((innerSL ℝ (phi i)).hasSum (hspec.2.2 x)).tsum_eq.symm
    simpa [innerSL_apply_apply, real_inner_smul_right, orthonormal_iff_ite.mp hspec.1,
      mul_ite] using hs
  have hcut (x : H) (c : ℝ) (he : uncovOp nu x = c • x)
      (hc : lam p < c) : x ∈ V := by
    have hc0 : c ≠ 0 := ne_of_gt (lt_of_le_of_lt (hnonneg p) hc)
    have hz (k : ℕ) (hk : k ∉ Finset.range p) :
        (lam k * inner ℝ (phi k) x) • phi k = 0 := by
      have hlt := lt_of_le_of_lt (hspec.2.1 (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))) hc
      have h := hcoordinate x k
      rw [he, real_inner_smul_right] at h
      have hzero : inner ℝ (phi k) x = 0 := by
        apply (mul_eq_zero.mp (_ : (c - lam k) * inner ℝ (phi k) x = 0)).resolve_left
        · exact sub_ne_zero.mpr (ne_of_gt hlt)
        · linarith only [h]
      simp [hzero]
    have hs := (hspec.2.2 x).unique (hasSum_sum_of_ne_finset_zero hz)
    have hmem : c • x ∈ V := by
      rw [← he, hs]
      apply Submodule.sum_mem
      intro k hk
      exact V.smul_mem _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa [smul_smul, hc0] using V.smul_mem c⁻¹ hmem
  have hlower : eigSpan (uncovOp nu) (Set.Ioi (lam (p-1))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro x ⟨c, hc, he⟩
    exact hcut x c he (lt_of_le_of_lt (hspec.2.1 (Nat.sub_le p 1)) hc)
  have hgapSpan (hg : lam p < lam (p-1)) :
      eigSpan (uncovOp nu) (Set.Ici (lam (p-1))) = V := by
    apply le_antisymm _ hupper
    apply Submodule.span_le.mpr
    rintro x ⟨c, hc, he⟩
    exact hcut x c he (lt_of_lt_of_le hg hc)
  have hunit (x : H) (hx : ‖x‖ ≤ 1) :
      (∫⁻ v, ENNReal.ofReal (inner ℝ v x ^ 2) ∂nu) =
        ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (inner ℝ (phi k) x ^ 2) := by
    have hab (v : H) : |inner ℝ v x| ≤ ‖v‖ := by
      simpa using (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg v))
    have hi : Integrable (fun v : H => inner ℝ v x • v) nu := by
      apply hnorm.mono' (by fun_prop)
      filter_upwards with v
      rw [norm_smul, Real.norm_eq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hab v) (norm_nonneg _)
    have hi2 : Integrable (fun v : H => inner ℝ v x ^ 2) nu := by
      apply hnorm.mono' (by fun_prop)
      filter_upwards with v
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hab v) 2
    have hm : (∫ v, inner ℝ v x ^ 2 ∂nu) = inner ℝ x (uncovOp nu x) := by
      calc
        _ = ∫ v, inner ℝ x (inner ℝ v x • v) ∂nu := by
          congr 1
          ext v
          simp [real_inner_smul_right, real_inner_comm x v, pow_two]
        _ = _ := integral_inner hi x
    have hs : HasSum (fun k => lam k * inner ℝ (phi k) x ^ 2) (inner ℝ x (uncovOp nu x)) := by
      simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x, pow_two, mul_assoc]
        using (innerSL ℝ x).hasSum (hspec.2.2 x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _), hm,
      ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (sq_nonneg _)) hs.summable]
    exact tsum_congr fun k => ENNReal.ofReal_mul (hnonneg k)
  obtain ⟨J, b, _⟩ := exists_hilbertBasis ℝ H
  haveI : Countable J := by
    apply Set.countable_univ_iff.mp
    have hd : (Set.univ : Set J).PairwiseDisjoint (fun j => Metric.ball (b j) (1/2)) := by
      intro i _ j _ hij
      apply Metric.ball_disjoint_ball
      have hh := norm_sub_sq_real (b i) (b j)
      rw [b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, b.orthonormal.2 hij] at hh
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    exact hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.mpr (by norm_num))
  have hparse (v : H) : (∑' j, ENNReal.ofReal (inner ℝ v (b j) ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
    have hs : HasSum (fun j => inner ℝ v (b j) ^ 2) (‖v‖ ^ 2) := by
      simpa [pow_two, real_inner_comm (b _) v, real_inner_self_eq_norm_sq, sq] using b.hasSum_inner_mul_inner v v
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs.summable, hs.tsum_eq]
  have htrace : (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂nu) = ∑' k, ENNReal.ofReal (lam k) := by
    simp_rw [← hparse]
    rw [lintegral_tsum (fun j => by fun_prop)]
    simp_rw [hunit _ (b.orthonormal.norm_eq_one _).le]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hparse, hspec.1.norm_eq_one]
    simp
  have hproject (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
      (∫⁻ v, ENNReal.ofReal (‖U.starProjection v‖ ^ 2) ∂nu) =
        ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖U.starProjection (phi k)‖ ^ 2) := by
    simp_rw [← hparse, U.inner_starProjection_left_eq_right]
    rw [lintegral_tsum (fun j => by fun_prop)]
    have hu (j : J) : ‖U.starProjection (b j)‖ ≤ 1 :=
      (U.norm_starProjection_apply_le _).trans (b.orthonormal.norm_eq_one _).le
    simp_rw [hunit _ (hu _)]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
  have herr (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
      projErr nu (U : Set H) = ∑' k, ENNReal.ofReal (lam k) *
        ENNReal.ofReal (‖Uᗮ.starProjection (phi k)‖ ^ 2) := by
    rw [← hproject]
    apply lintegral_congr
    intro v
    have hd : Metric.infDist v (U : Set H) = ‖v - U.starProjection v‖ := by
      simp only [Metric.infDist_eq_iInf, dist_eq_norm, Submodule.starProjection_minimal]
      rfl
    have hf := Metric.infEDist_ne_top (x := v) (show (U : Set H).Nonempty from ⟨0, U.zero_mem⟩)
    rw [← ENNReal.ofReal_toReal hf, ← Metric.infDist, hd, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [Submodule.starProjection_orthogonal]
  haveI : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  have hfirst (k : ℕ) (hk : k < p) : phi k ∈ V :=
    Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  have hlast (k : ℕ) (hk : p ≤ k) : phi k ∈ Vᗮ := by
    have hle : V ≤ (ℝ ∙ phi k)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      exact hspec.1.2 (by omega : k ≠ i.val)
    exact (Submodule.mem_orthogonal _ _).mpr fun x hx =>
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx))
  have htail : projErr nu (V : Set H) = ∑' k, ENNReal.ofReal (lam (k+p)) := by
    let f (k : ℕ) := ENNReal.ofReal (lam k) * ENNReal.ofReal (‖Vᗮ.starProjection (phi k)‖ ^ 2)
    rw [herr V]
    change ∑' k, f k = _
    refine (Summable.sum_add_tsum_nat_add' (f := f) (k := p) ENNReal.summable).symm.trans ?_
    have hz (i : ℕ) (hi : i ∈ Finset.range p) : Vᗮ.starProjection (phi i) = 0 := by
      simp [Submodule.starProjection_orthogonal, V.starProjection_eq_self_iff.mpr (hfirst i (Finset.mem_range.mp hi))]
    rw [Finset.sum_eq_zero (fun i hi => by dsimp only [f]; rw [hz i hi]; simp), zero_add]
    apply tsum_congr
    intro k
    dsimp only [f]
    rw [Vᗮ.starProjection_eq_self_iff.mpr (hlast (k+p) (by omega)), hspec.1.norm_eq_one]
    simp
  have hbudget (U : Submodule ℝ H) [Module.Finite ℝ U] (s : Finset ℕ) :
      ∑ k ∈ s, ‖U.starProjection (phi k)‖ ^ 2 ≤ Module.finrank ℝ U := by
    let e := stdOrthonormalBasis ℝ U
    have hrow (k : ℕ) : ‖U.starProjection (phi k)‖ ^ 2 =
        ∑ i, inner ℝ (phi k) (e i : H) ^ 2 := by
      change ‖U.orthogonalProjectionOnto (phi k)‖ ^ 2 = _
      rw [← e.sum_sq_inner_right]
      exact Finset.sum_congr rfl fun i _ => by
        rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin (Module.finrank ℝ U), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : ‖(e i : H)‖ = 1 := e.orthonormal.norm_eq_one i
        simpa [Real.norm_eq_abs, sq_abs, hi] using hspec.1.sum_inner_products_le (s := s) (e i : H)
      _ = _ := by simp
  have hbest (U : Submodule ℝ H) (hd : Module.finrank ℝ U = p) :
      projErr nu (V : Set H) ≤ projErr nu (U : Set H) := by
    haveI : Module.Finite ℝ U := Module.finite_of_finrank_pos (by omega)
    let a (k : ℕ) := ‖U.starProjection (phi k)‖ ^ 2
    let r (k : ℕ) := ‖Uᗮ.starProjection (phi k)‖ ^ 2
    let c := lam (p-1)
    have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
    have hr (k : ℕ) : 0 ≤ r k := sq_nonneg _
    have har (k : ℕ) : a k + r k = 1 := by
      simpa [a,r,hspec.1.norm_eq_one] using (U.norm_sq_eq_add_norm_sq_starProjection (phi k)).symm
    have hbound (s : Finset ℕ) : ∑ k ∈ s, a k ≤ p := by simpa [a,hd] using hbudget U s
    have sa := summable_of_sum_le ha hbound
    have sb : Summable (fun k => lam k * r k) := hlamSummable.of_nonneg_of_le
      (fun k => mul_nonneg (hnonneg k) (hr k)) (fun k => by simpa using mul_le_mul_of_nonneg_left (show r k ≤ 1 by linarith [har k, ha k]) (hnonneg k))
    have sata := (summable_nat_add_iff p).2 sa
    have slta := (summable_nat_add_iff p).2 hlamSummable
    have srta := (summable_nat_add_iff p).2 sb
    have hb : ∑' k, a (k+p) ≤ ∑ k ∈ Finset.range p, r k := by
      have ht := sa.tsum_le_of_sum_le hbound
      rw [← sa.sum_add_tsum_nat_add p] at ht
      have hsumar : (∑ k ∈ Finset.range p, a k) + ∑ k ∈ Finset.range p, r k = p := by
        rw [← Finset.sum_add_distrib]
        simp [har]
      linarith
    have hhead : c * ∑ k ∈ Finset.range p, r k ≤ ∑ k ∈ Finset.range p, lam k * r k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hspec.2.1 (by have := Finset.mem_range.mp hk; omega)) (hr k)
    have htcomp : ∑' k, lam (k+p) ≤ (∑' k, lam (k+p) * r (k+p)) + c * ∑' k, a (k+p) := by
      rw [← sata.tsum_mul_left, ← srta.tsum_add (sata.mul_left c)]
      apply slta.tsum_le_tsum _ (srta.add (sata.mul_left c))
      intro k
      have hl : lam (k+p) ≤ c := hspec.2.1 (by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (ha (k+p)),
        congrArg (fun z : ℝ => lam (k+p) * z) (har (k+p))]
    have hreal : ∑' k, lam (k+p) ≤ ∑' k, lam k * r k := by
      rw [← sb.sum_add_tsum_nat_add p]
      linarith [mul_le_mul_of_nonneg_left hb (hnonneg (p-1))]
    rw [htail, herr U]
    convert ENNReal.ofReal_le_ofReal hreal using 1 <;>
      simp only [ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg (k+p)) slta,
        ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (hr k)) sb,
        ENNReal.ofReal_mul (hnonneg _), r]
  have hvopt : IsOptimalSubspace nu p V := ⟨hdim, hbest⟩
  suffices hchar : ∀ W : Submodule ℝ H, Module.finrank ℝ W = p →
      (IsOptimalSubspace nu p W ↔ eigSpan (uncovOp nu) (Set.Ioi (lam (p-1))) ≤ W ∧
        W ≤ eigSpan (uncovOp nu) (Set.Ici (lam (p-1)))) by
    refine ⟨⟨V,hvopt⟩, hchar, ?_, ?_⟩
    · intro hg W T hw ht
      have he (S : Submodule ℝ H) (hs : IsOptimalSubspace nu p S) : S = V := by
        apply Submodule.eq_of_le_of_finrank_eq _ (hs.1.trans hdim.symm)
        simpa only [hgapSpan hg] using ((hchar S hs.1).mp hs).2
      exact (he W hw).trans (he T ht).symm
    · intro W hw
      exact (le_antisymm (hw.2 V hdim) (hbest W hw.1)).trans htail
  intro W hd
  haveI : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega)
  have hopterr : IsOptimalSubspace nu p W ↔ projErr nu (W : Set H) = projErr nu (V : Set H) := by
    constructor
    · intro hw
      exact le_antisymm (hw.2 V hdim) (hbest W hd)
    · intro he
      exact ⟨hd,fun T ht => he ▸ hbest T ht⟩
  have heigmem (c : ℝ) (hc : 0 < c) (x : H) (hx : uncovOp nu x = c • x)
      (hm : ∀ k, lam k = c → phi k ∈ W) : x ∈ W := by
    have hf : ∀ᶠ k in Filter.atTop, lam k < c :=
      hlamSummable.tendsto_atTop_zero.eventually_lt_const hc
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hf
    let f (k : ℕ) := (lam k * inner ℝ (phi k) x) • phi k
    have hz (k : ℕ) (hk : lam k ≠ c) : f k = 0 := by
      have hh := hcoordinate x k
      rw [hx, real_inner_smul_right] at hh
      have hh' : (c - lam k) * inner ℝ (phi k) x = 0 := by linarith only [hh]
      simp [f, (mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr hk.symm)]
    have hs := (hspec.2.2 x).unique (hasSum_sum_of_ne_finset_zero
      (s := Finset.range N) (f := f) fun k hk => hz k (ne_of_lt (hN k (by simpa using hk))))
    have hh : c • x ∈ W := by
      rw [← hx, hs]
      apply Submodule.sum_mem
      intro k _
      by_cases hk : lam k = c
      · exact W.smul_mem _ (hm k hk)
      · rw [hz k hk]
        exact W.zero_mem
    simpa [smul_smul, hc.ne'] using W.smul_mem c⁻¹ hh
  by_cases hc0 : lam (p-1) = 0
  · have hz (k : ℕ) (hk : p ≤ k) : lam k = 0 :=
      le_antisymm ((hspec.2.1 (by omega : p-1 ≤ k)).trans_eq hc0) (hnonneg k)
    have htv : projErr nu (V : Set H) = 0 := by simp [htail, hz _ (Nat.le_add_left _ _)]
    have hu : (⊤ : Submodule ℝ H) ≤ eigSpan (uncovOp nu) (Set.Ici (lam (p-1))) := by
      intro x _
      let y := x - V.starProjection x
      have hy : y ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
      have hh : uncovOp nu y = 0 := by
        rw [← (hspec.2.2 y).tsum_eq]
        have hzero (k : ℕ) : (lam k * inner ℝ (phi k) y) • phi k = 0 := by
          by_cases hk : k < p
          · simp [(V.mem_orthogonal _).mp hy _ (hfirst k hk)]
          · simp [hz k (by omega)]
        simp only [hzero, tsum_zero]
      have hym : y ∈ eigSpan (uncovOp nu) (Set.Ici (lam (p-1))) :=
        Submodule.subset_span ⟨0, hc0.le, by simpa using hh⟩
      simpa [y] using (eigSpan (uncovOp nu) (Set.Ici (lam (p-1)))).add_mem hym
        (hupper (V.starProjection_apply_mem x))
    rw [hopterr, htv, herr W]
    constructor
    · intro he
      refine ⟨Submodule.span_le.mpr ?_, le_top.trans hu⟩
      rintro x ⟨c,hc,hx⟩
      have hpos : 0 < c := hc0 ▸ hc
      apply heigmem c hpos x hx
      intro k hk
      have hterm := ENNReal.tsum_eq_zero.mp he k
      have he0 := (mul_eq_zero.mp hterm).resolve_left (ENNReal.ofReal_pos.mpr (hk ▸ hpos)).ne'
      have hproj : Wᗮ.starProjection (phi k) = 0 := by
        have := ENNReal.ofReal_eq_zero.mp he0
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Wᗮ.starProjection (phi k))])
      apply W.starProjection_eq_self_iff.mp
      exact (sub_eq_zero.mp (show phi k - W.starProjection (phi k) = 0 by simpa [Submodule.starProjection_orthogonal] using hproj)).symm
    · rintro ⟨hl,_⟩
      apply ENNReal.tsum_eq_zero.mpr
      intro k
      by_cases hk : lam k = 0
      · simp [hk]
      have hmem := hl (Submodule.subset_span (show ∃ c ∈ Set.Ioi (lam (p-1)), uncovOp nu (phi k) = c • phi k from
        ⟨lam k, hc0 ▸ lt_of_le_of_ne (hnonneg k) (Ne.symm hk), heig k⟩))
      simp [Submodule.starProjection_orthogonal, W.starProjection_eq_self_iff.mpr hmem]
  · have hcpos := lt_of_le_of_ne (hnonneg (p-1)) (Ne.symm hc0)
    let c := lam (p-1)
    obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.1 (hlamSummable.tendsto_atTop_zero.eventually_lt_const hcpos)
    have hex : ∃ k, lam k < c := ⟨N0, hN0 _ le_rfl⟩
    let N := Nat.find hex
    have hN : lam N < c := Nat.find_spec hex
    have hpre (k : ℕ) (hk : k < N) : c ≤ lam k := le_of_not_gt (Nat.find_min hex hk)
    have hpN : p ≤ N := by
      by_contra! hh
      exact hN.not_ge (hspec.2.1 (by omega : N ≤ p-1))
    let s := Finset.range N
    let T := Submodule.span ℝ ((s.image phi : Finset H) : Set H)
    let t := OrthonormalBasis.span hspec.1 s
    haveI : Module.Finite ℝ T := Module.Finite.of_basis t.toBasis
    have ht (i : s) : (t i : H) = phi i := OrthonormalBasis.span_apply hspec.1 s i
    have hTmem {k : ℕ} (hk : k ∈ s) : phi k ∈ T :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
    have hupp : eigSpan (uncovOp nu) (Set.Ici c) = T := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨d,hdc,hx⟩
        have hdpos := lt_of_lt_of_le hcpos hdc
        let f (k : ℕ) := (lam k * inner ℝ (phi k) x) • phi k
        have hz (k : ℕ) (hk : k ∉ s) : f k = 0 := by
          have hlt := lt_of_le_of_lt (hspec.2.1 (by simpa [s] using hk : N ≤ k)) (hN.trans_le hdc)
          have hh := hcoordinate x k
          rw [hx, real_inner_smul_right] at hh
          have hm : (d - lam k) * inner ℝ (phi k) x = 0 := by linarith only [hh]
          simp [f, (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hlt.ne')]
        have hdx : d • x ∈ T := by
          rw [← hx, (hspec.2.2 x).unique (hasSum_sum_of_ne_finset_zero hz)]
          exact T.sum_mem fun k hk => T.smul_mem _ (hTmem hk)
        simpa [smul_smul,hdpos.ne'] using T.smul_mem d⁻¹ hdx
      · apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
        exact Submodule.subset_span ⟨lam k, hpre k (Finset.mem_range.mp hk), heig k⟩
    let a (k : ℕ) := ‖W.starProjection (phi k)‖ ^ 2
    have hac (k : ℕ) : a k ≤ 1 := by
      have hh := W.norm_starProjection_apply_le (phi k)
      rw [hspec.1.norm_eq_one] at hh
      simpa [a] using pow_le_pow_left₀ (norm_nonneg _) hh 2
    have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
    have hcap : (∑ k ∈ s, a k) = p ↔ W ≤ T := by
      let e := stdOrthonormalBasis ℝ W
      have row (k : ℕ) : a k = ∑ i, inner ℝ (e i : H) (phi k) ^ 2 := by
        change ‖W.orthogonalProjectionOnto (phi k)‖ ^ 2 = _
        simp only [← e.sum_sq_inner_right, W.inner_orthogonalProjectionOnto_eq_of_mem_left]
      have col (x : H) : (∑ k ∈ s, inner ℝ x (phi k) ^ 2) = ‖T.starProjection x‖ ^ 2 := by
        change _ = ‖T.orthogonalProjectionOnto x‖ ^ 2
        rw [← t.sum_sq_inner_right, ← Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro i _
        rw [T.inner_orthogonalProjectionOnto_eq_of_mem_left, ht, real_inner_comm]
      have heq : (∑ k ∈ s, a k) = ∑ i, ‖T.starProjection (e i : H)‖ ^ 2 := by
        simp_rw [row]
        rw [Finset.sum_comm]
        simp_rw [col]
      have he1 (i) : ‖(e i : H)‖ = 1 := e.orthonormal.norm_eq_one i
      have hnum : (∑ _ : Fin (Module.finrank ℝ W), (1 : ℝ)) = p := by simp [hd]
      rw [heq, ← hnum]
      constructor
      · intro heq'
        have hle (i) : ‖T.starProjection (e i : H)‖ ^ 2 ≤ 1 := by
          have hh := (T.norm_starProjection_apply_le (e i : H)).trans (he1 i).le
          simpa using pow_le_pow_left₀ (norm_nonneg _) hh 2
        have hm (i) : (e i : H) ∈ T := by
          apply (T.mem_iff_norm_starProjection _).mpr
          rw [he1]
          have he : ‖T.starProjection (e i : H)‖ ^ 2 = 1 := by
            by_contra! hn
            exact (Finset.sum_lt_sum (fun j _ => hle j)
              ⟨i,Finset.mem_univ _, lt_of_le_of_ne (hle i) hn⟩).ne heq'
          nlinarith [norm_nonneg (T.starProjection (e i : H))]
        intro x hx
        let y : W := ⟨x,hx⟩
        change (y : H) ∈ T
        rw [← e.sum_repr y, Submodule.coe_sum]
        exact T.sum_mem fun i _ => T.smul_mem _ (hm i)
      · intro hw
        exact Finset.sum_congr rfl fun i _ => by
          rw [T.starProjection_eq_self_iff.mpr (hw (e i).property), he1]; norm_num
    let r (k : ℕ) := ‖Wᗮ.starProjection (phi k)‖ ^ 2
    have hr (k : ℕ) : 0 ≤ r k := sq_nonneg _
    have har (k : ℕ) : a k + r k = 1 := by
      simpa [a,r,hspec.1.norm_eq_one] using (W.norm_sq_eq_add_norm_sq_starProjection (phi k)).symm
    have hbound (u : Finset ℕ) : ∑ i ∈ u, a i ≤ p := by simpa [a,hd] using hbudget W u
    have sa := summable_of_sum_le ha hbound
    let g (k : ℕ) := lam k * a k
    have hg (k : ℕ) : 0 ≤ g k := mul_nonneg (hnonneg _) (ha _)
    have sg : Summable g := hlamSummable.of_nonneg_of_le hg
      (fun k => by simpa [g] using mul_le_mul_of_nonneg_left (hac k) (hnonneg k))
    have sr : Summable (fun k => lam k * r k) := hlamSummable.of_nonneg_of_le
      (fun k => mul_nonneg (hnonneg _) (hr _)) (fun k => by
        simpa using mul_le_mul_of_nonneg_left (show r k ≤ 1 by linarith only [har k, ha k]) (hnonneg k))
    have hobj : IsOptimalSubspace nu p W ↔ ∑' k, g k = ∑ k ∈ Finset.range p, lam k := by
      have htotal : (∑' k, g k) + (∑' k, lam k * r k) = ∑' k, lam k := by
        rw [← sg.tsum_add sr]
        apply tsum_congr
        intro k
        simp only [g, ← mul_add, har, mul_one]
      have sl := (summable_nat_add_iff p).2 hlamSummable
      have heW : projErr nu (W : Set H) = ENNReal.ofReal (∑' k, lam k * r k) := by
        rw [herr W, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg _) (hr _)) sr]
        exact tsum_congr fun k => (ENNReal.ofReal_mul (hnonneg k)).symm
      rw [hopterr, heW, htail, ← ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg (k+p)) sl,
        ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k => mul_nonneg (hnonneg _) (hr _))
          (tsum_nonneg fun k => hnonneg (k+p))]
      constructor <;> intro hh <;> linarith only [htotal, hlamSummable.sum_add_tsum_nat_add p, hh]
    let P := ∑ k ∈ Finset.range p, lam k
    let A := ∑ k ∈ s, a k
    let F := ∑ k ∈ s, (lam k - c) * (1 - a k)
    have hfpos (k : ℕ) (hk : k ∈ s) : 0 ≤ (lam k - c) * (1-a k) :=
      mul_nonneg (sub_nonneg.mpr (hpre k (Finset.mem_range.mp hk))) (sub_nonneg.mpr (hac k))
    have hF : 0 ≤ F := Finset.sum_nonneg hfpos
    have hA : A ≤ p := hbound s
    have hextra : (∑ k ∈ s, (lam k - c)) = P - c*p := by
      have hsub : Finset.range p ⊆ s := Finset.range_mono hpN
      rw [← Finset.sum_subset hsub (fun k hk hkp => show lam k - c = 0 from
        sub_eq_zero.mpr (le_antisymm (hspec.2.1 ((Nat.sub_le p 1).trans (by simpa using hkp : p ≤ k)))
          (hpre k (Finset.mem_range.mp hk)))), Finset.sum_sub_distrib]
      simp [P, mul_comm]
    have hfinite : (∑ k ∈ s, g k) + F = P - c * (p - A) := by
      calc
        _ = ∑ k ∈ s, ((lam k - c) + c * a k) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by dsimp [g]; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hextra]; dsimp only [A]; ring
    have htailBound : (∑' k, g (k+N)) ≤ lam N * (p - A) := by
      have sta := (summable_nat_add_iff N).2 sa
      have hh := sa.tsum_le_of_sum_le hbound
      rw [← sa.sum_add_tsum_nat_add N] at hh
      calc
        _ ≤ ∑' k, lam N * a (k+N) := ((summable_nat_add_iff N).2 sg).tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_right (hspec.2.1 (Nat.le_add_left _ _)) (ha _)) (sta.mul_left _)
        _ ≤ _ := by rw [sta.tsum_mul_left]; exact mul_le_mul_of_nonneg_left (by dsimp [A,s]; linarith only [hh]) (hnonneg N)
    have hcrit : (∑' k, g k) = P ↔ F = 0 ∧ A = p := by
      have split : (∑ k ∈ s, g k) + (∑' k, g (k+N)) = ∑' k, g k := sg.sum_add_tsum_nat_add N
      constructor
      · intro hh
        have hle : (c - lam N) * (p-A) + F ≤ 0 := by linarith only [htailBound, hfinite, split, hh]
        have hz := mul_nonneg (sub_nonneg.mpr hN.le) (sub_nonneg.mpr hA)
        have hprod : (c-lam N)*(p-A) = 0 := by linarith only [hle,hF,hz]
        exact ⟨by linarith only [hle,hz,hF], (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hN.ne'))).symm⟩
      · rintro ⟨h1,h2⟩
        rw [h1,h2,sub_self,mul_zero] at hfinite
        rw [h2,sub_self,mul_zero] at htailBound
        have htail0 : 0 ≤ ∑' k, g (k+N) := tsum_nonneg fun k => hg (k+N)
        linarith only [hfinite, split, htailBound, htail0]
    change IsOptimalSubspace nu p W ↔ eigSpan (uncovOp nu) (Set.Ioi c) ≤ W ∧ W ≤ eigSpan (uncovOp nu) (Set.Ici c)
    rw [hobj, hcrit, hupp, ← hcap]
    apply and_congr_left
    intro _
    constructor
    · intro h
      apply Submodule.span_le.mpr
      rintro x ⟨d,hdc,hx⟩
      apply heigmem d (hcpos.trans hdc) x hx
      intro k hk
      have hks : k ∈ s := Finset.mem_range.mpr (by
        by_contra! hnk
        exact (show lam k < c from lt_of_le_of_lt (hspec.2.1 hnk) hN).not_ge (hk ▸ hdc.le))
      have hmul := (Finset.sum_eq_zero_iff_of_nonneg hfpos).mp h k hks
      have hone := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hk ▸ hdc.ne')))
      apply (W.mem_iff_norm_starProjection _).mpr
      rw [hspec.1.norm_eq_one]
      dsimp only [a] at hone
      nlinarith [norm_nonneg (W.starProjection (phi k))]
    · intro hl
      apply Finset.sum_eq_zero
      intro k hk
      rcases (hpre k (Finset.mem_range.mp hk)).eq_or_lt with he|he
      · rw [he,sub_self,zero_mul]
      · have hm : phi k ∈ W := hl (Submodule.subset_span ⟨lam k, he, heig k⟩)
        simp only [a, W.starProjection_eq_self_iff.mpr hm, hspec.1.norm_eq_one, one_pow, sub_self, mul_zero]

end DeepONetError
