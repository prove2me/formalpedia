-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_majorant
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T10:20:06.243901+00:00
-- url     : https://prove2.me/submissions/8397dae0-fafa-4208-94f4-c215736906da

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff12
open scoped BigOperators
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget

theorem norm_convex_chord {p R t B D : ℝ} (hp : 1 ≤ p) (hR : 0 < R)
    (ht0 : 0 ≤ t) (htR : t ≤ R) (x y : Fin 3 → ℝ)
    (hx : lpNorm p x ≤ B) (hy : lpNorm p y ≤ B+D*R) :
    lpNorm p ((1-t/R) • x+(t/R) • y) ≤ B+D*t := by
  have hs : 0 ≤ t/R := div_nonneg ht0 hR.le
  have hs1 : t/R ≤ 1 := (div_le_one hR).mpr htR
  have h := (convexOn_lpNorm hp).2 (Set.mem_univ x) (Set.mem_univ y)
    (show 0 ≤ 1-t/R by linarith) hs (by ring)
  simp only [smul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-t/R by linarith)
  have h2 := mul_le_mul_of_nonneg_left hy hs
  have he : (1-t/R)*B+(t/R)*(B+D*R) = B+D*t := by field_simp <;> ring
  linarith

theorem signed_majorant_unit {p a rho alpha u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (hu : 0 ≤ u) (huR : u ≤ rho) (hv : 0 ≤ v) (hvR : v ≤ rho) :
    lpNorm p ![1,u,v] ≤ 1+alpha*(u+v) := by
  have hp0 : 0 < p := by linarith
  have har : 0 ≤ alpha*rho := mul_nonneg halpha hrho.le
  have h00 : lpNorm p ![(1 : ℝ),0,0] ≤ 1 := by
    simp [lpNorm,Fin.sum_univ_three,Real.zero_rpow hp0.ne']
  have h01 : lpNorm p ![(1 : ℝ),0,rho] ≤ 1+alpha*rho := by
    apply norm_cap_power_sum hp0 ha.le hap (by positivity)
    · intro i; fin_cases i <;> simp [abs_of_pos hrho] <;> linarith
    · simpa [Fin.sum_univ_three,Real.zero_rpow ha.ne',abs_of_pos hrho] using hcorner1
  have h10 : lpNorm p ![(1 : ℝ),rho,0] ≤ 1+alpha*rho := by
    apply norm_cap_power_sum hp0 ha.le hap (by positivity)
    · intro i; fin_cases i <;> simp [abs_of_pos hrho] <;> linarith
    · simpa [Fin.sum_univ_three,Real.zero_rpow ha.ne',abs_of_pos hrho] using hcorner1
  have h11 : lpNorm p ![(1 : ℝ),rho,rho] ≤ (1+alpha*rho)+alpha*rho := by
    apply norm_cap_power_sum hp0 ha.le hap (by positivity)
    · intro i; fin_cases i <;> simp [abs_of_pos hrho] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_pos hrho,show (1+alpha*rho)+alpha*rho = 1+2*alpha*rho by ring,
        show 1+rho^a+rho^a = 1+2*rho^a by ring] using hcorner2
  have h0v : lpNorm p ![(1 : ℝ),0,v] ≤ 1+alpha*v := by
    have h := norm_convex_chord hp hrho hv hvR _ _ h00 h01
    have he : (1-v/rho) • ![(1 : ℝ),0,0]+(v/rho) • ![(1 : ℝ),0,rho] = ![1,0,v] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rwa [he] at h
  have h1v : lpNorm p ![(1 : ℝ),rho,v] ≤ (1+alpha*rho)+alpha*v := by
    have h := norm_convex_chord hp hrho hv hvR _ _ h10 h11
    have he : (1-v/rho) • ![(1 : ℝ),rho,0]+(v/rho) • ![(1 : ℝ),rho,rho] = ![1,rho,v] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rwa [he] at h
  have h1v' : lpNorm p ![(1 : ℝ),rho,v] ≤ (1+alpha*v)+alpha*rho := by linarith
  have h := norm_convex_chord hp hrho hu huR _ _ h0v h1v'
  have he : (1-u/rho) • ![(1 : ℝ),0,v]+(u/rho) • ![(1 : ℝ),rho,v] = ![1,u,v] := by
    ext i; fin_cases i <;> simp <;> field_simp <;> ring
  rw [he] at h
  linarith

theorem signed_majorant {p a rho alpha M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (hM : 0 ≤ M) (hu : |u| ≤ rho*M) (hv : |v| ≤ rho*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ M+alpha*(|u|+|v|) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hM with hzero | hpos
  · have hM0 : M=0 := hzero.symm
    subst M
    have hu0 : u=0 := abs_nonpos_iff.mp (by simpa using hu)
    have hv0 : v=0 := abs_nonpos_iff.mp (by simpa using hv)
    subst u v
    simp [Real.zero_rpow hp0.ne',Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have h := signed_majorant_unit hp ha hap hrho hrho1 halpha hcorner1 hcorner2
      (div_nonneg (abs_nonneg u) hpos.le) ((div_le_iff₀ hpos).mpr hu)
      (div_nonneg (abs_nonneg v) hpos.le) ((div_le_iff₀ hpos).mpr hv)
    have he : M • ![(1 : ℝ),|u|/M,|v|/M] = ![M,|u|,|v|] := by
      ext i;fin_cases i <;> simp <;> field_simp
    have hh := mul_le_mul_of_nonneg_left h hpos.le
    rw [← abs_of_pos hpos, ← lpNorm_smul hp0, abs_of_pos hpos, he] at hh
    simp only [lpNorm,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Real.norm_eq_abs,abs_abs] at hh
    have he2 : M*(1+alpha*(|u|/M+|v|/M)) = M+alpha*(|u|+|v|) := by field_simp <;> ring
    rw [he2] at hh
    simpa using hh

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 2000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

/-- The three vertices of the ordered triangle give a sharper norm majorant
than the four vertices of the square. The exponent may vary above `a`. -/
theorem ordered_majorant_unit {p a rho alpha beta u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (hv : 0 ≤ v) (hvu : v ≤ u) (huR : u ≤ rho) :
    lpNorm p ![1,u,v] ≤ 1+alpha*u+beta*v := by
  have hp0 : 0 < p := by linarith
  have hu : 0 ≤ u := hv.trans hvu
  have h00 : lpNorm p ![(1 : ℝ),0,0] ≤ 1 := by
    simp [lpNorm,Fin.sum_univ_three,Real.zero_rpow hp0.ne']
  have h10 : lpNorm p ![(1 : ℝ),rho,0] ≤ 1+alpha*rho := by
    apply norm_cap_power_sum hp0 ha.le hap (by positivity)
    · intro i; fin_cases i <;> simp [abs_of_pos hrho] <;> nlinarith
    · simpa [Fin.sum_univ_three,Real.zero_rpow ha.ne',abs_of_pos hrho] using hcorner1
  have h11 : lpNorm p ![(1 : ℝ),rho,rho] ≤ (1+alpha*rho)+beta*rho := by
    apply norm_cap_power_sum hp0 ha.le hap (by positivity)
    · intro i; fin_cases i <;> simp [abs_of_pos hrho] <;> nlinarith
    · simpa [Fin.sum_univ_three,abs_of_pos hrho,
        show (1+alpha*rho)+beta*rho = 1+(alpha+beta)*rho by ring,
        show 1+rho^a+rho^a = 1+2*rho^a by ring] using hcorner2
  rcases eq_or_lt_of_le hu with hzero | hpos
  · have hu0 : u = 0 := hzero.symm
    have hv0 : v = 0 := le_antisymm (by linarith) hv
    simpa [hu0,hv0] using h00
  · have hvu0 : 0 ≤ v/u := div_nonneg hv hpos.le
    have hvu1 : v/u ≤ 1 := (div_le_one hpos).mpr hvu
    have htop : lpNorm p ![1,rho,rho*(v/u)] ≤ (1+alpha*rho)+beta*(rho*(v/u)) := by
      have h := norm_convex_chord hp hrho (mul_nonneg hrho.le hvu0)
        (show rho*(v/u) ≤ rho by nlinarith) _ _ h10 h11
      have he : (1-rho*(v/u)/rho) • ![(1 : ℝ),rho,0] +
          (rho*(v/u)/rho) • ![(1 : ℝ),rho,rho] = ![1,rho,rho*(v/u)] := by
        ext i; fin_cases i <;> simp <;> field_simp <;> ring
      rwa [he] at h
    have htop' : lpNorm p ![1,rho,rho*(v/u)] ≤ 1+(alpha+beta*(v/u))*rho := by
      nlinarith [htop]
    have h := norm_convex_chord hp hrho hu huR _ _ h00 htop'
    have he : (1-u/rho) • ![(1 : ℝ),0,0] +
        (u/rho) • ![(1 : ℝ),rho,rho*(v/u)] = ![1,u,v] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rw [he] at h
    have he' : 1+(alpha+beta*(v/u))*u = 1+alpha*u+beta*v := by
      field_simp <;> ring
    rwa [he'] at h

theorem ordered_majorant {p a rho alpha beta M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (hM : 0 ≤ M) (hvu : |v| ≤ |u|) (hu : |u| ≤ rho*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ M+alpha*|u|+beta*|v| := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hM with hzero | hpos
  · have hM0 : M=0 := hzero.symm
    subst M
    have hu0 : u=0 := abs_nonpos_iff.mp (by simpa using hu)
    have hv0 : v=0 := abs_nonpos_iff.mp (by simpa [hu0] using hvu)
    subst u v
    simp [Real.zero_rpow hp0.ne',Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have h := ordered_majorant_unit hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2
      (div_nonneg (abs_nonneg v) hpos.le) (div_le_div_of_nonneg_right hvu hpos.le)
      ((div_le_iff₀ hpos).mpr hu)
    have he : M • ![(1 : ℝ),|u|/M,|v|/M] = ![M,|u|,|v|] := by
      ext i;fin_cases i <;> simp <;> field_simp
    have hh := mul_le_mul_of_nonneg_left h hpos.le
    rw [← abs_of_pos hpos, ← lpNorm_smul hp0, abs_of_pos hpos, he] at hh
    simp only [lpNorm,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Real.norm_eq_abs,abs_abs] at hh
    have he2 : M*(1+alpha*(|u|/M)+beta*(|v|/M)) = M+alpha*|u|+beta*|v| := by
      field_simp <;> ring
    rw [he2] at hh
    simpa using hh

end HlawkaSchatten.DiagonalCutoff4


set_option autoImplicit false
set_option maxHeartbeats 2000000
open HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

/-- An affine bound on the three vertices bounds the norm throughout the
ordered tail triangle, including when both tails have a positive lower bound. -/
theorem ordered_interval_majorant {p lo hi c alpha beta u v : ℝ}
    (hp : 1 ≤ p) (hlohi : lo < hi)
    (h00 : lpNorm p ![1,lo,lo] ≤ c+alpha*lo+beta*lo)
    (h10 : lpNorm p ![1,hi,lo] ≤ c+alpha*hi+beta*lo)
    (h11 : lpNorm p ![1,hi,hi] ≤ c+alpha*hi+beta*hi)
    (hlov : lo ≤ v) (hvu : v ≤ u) (huhi : u ≤ hi) :
    lpNorm p ![1,u,v] ≤ c+alpha*u+beta*v := by
  have hlu : lo ≤ u := hlov.trans hvu
  have hR : 0 < hi-lo := by linarith
  rcases eq_or_lt_of_le hlu with heq | hpos
  · have hv : v=lo := by linarith
    simpa [← heq,hv] using h00
  · have hu0 : 0 < u-lo := by linarith
    have ht0 : 0 ≤ (v-lo)/(u-lo) := div_nonneg (by linarith) hu0.le
    have ht1 : (v-lo)/(u-lo) ≤ 1 := (div_le_one hu0).mpr (by linarith)
    have h11' : lpNorm p ![1,hi,hi] ≤ (c+alpha*hi+beta*lo)+beta*(hi-lo) := by
      nlinarith only [h11]
    have htop : lpNorm p ![1,hi,lo+(hi-lo)*((v-lo)/(u-lo))] ≤
        (c+alpha*hi+beta*lo)+beta*((hi-lo)*((v-lo)/(u-lo))) := by
      have h := norm_convex_chord hp hR (mul_nonneg hR.le ht0)
        (show (hi-lo)*((v-lo)/(u-lo)) ≤ hi-lo by nlinarith) _ _ h10 h11'
      have he : (1-(hi-lo)*((v-lo)/(u-lo))/(hi-lo)) • ![(1 : ℝ),hi,lo] +
          ((hi-lo)*((v-lo)/(u-lo))/(hi-lo)) • ![(1 : ℝ),hi,hi] =
          ![1,hi,lo+(hi-lo)*((v-lo)/(u-lo))] := by
        ext i; fin_cases i <;> simp <;> field_simp <;> ring
      rwa [he] at h
    have htop' : lpNorm p ![1,hi,lo+(hi-lo)*((v-lo)/(u-lo))] ≤
        (c+alpha*lo+beta*lo)+(alpha+beta*((v-lo)/(u-lo)))*(hi-lo) := by
      nlinarith only [htop]
    have h := norm_convex_chord hp hR (show 0 ≤ u-lo by linarith)
      (show u-lo ≤ hi-lo by linarith) _ _ h00 htop'
    have he : (1-(u-lo)/(hi-lo)) • ![(1 : ℝ),lo,lo] +
        ((u-lo)/(hi-lo)) • ![(1 : ℝ),hi,lo+(hi-lo)*((v-lo)/(u-lo))] = ![1,u,v] := by
      ext i; fin_cases i <;> simp <;> field_simp <;> ring
    rw [he] at h
    have he' : (c+alpha*lo+beta*lo)+(alpha+beta*((v-lo)/(u-lo)))*(u-lo) =
        c+alpha*u+beta*v := by field_simp <;> ring
    rwa [he'] at h

end HlawkaSchatten.DiagonalCutoff4


set_option autoImplicit false
set_option maxHeartbeats 2000000
open HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

/-- Equal tail coefficients extend the ordered triangle bound to a square. -/
theorem rectangle_majorant_unit {p lo hi c alpha u v : ℝ}
    (hp : 1 ≤ p) (hlohi : lo < hi)
    (h00 : lpNorm p ![1,lo,lo] ≤ c+alpha*lo+alpha*lo)
    (h10 : lpNorm p ![1,hi,lo] ≤ c+alpha*hi+alpha*lo)
    (h11 : lpNorm p ![1,hi,hi] ≤ c+alpha*hi+alpha*hi)
    (hlu : lo ≤ u) (huh : u ≤ hi) (hlv : lo ≤ v) (hvh : v ≤ hi) :
    lpNorm p ![1,u,v] ≤ c+alpha*u+alpha*v := by
  rcases le_total v u with hvu | huv
  · exact ordered_interval_majorant hp hlohi h00 h10 h11 hlv hvu huh
  · have h := ordered_interval_majorant hp hlohi h00 h10 h11 hlu huv hvh
    have he : lpNorm p ![1,v,u] = lpNorm p ![1,u,v] := by
      simp [lpNorm,Fin.sum_univ_three,add_comm,add_left_comm,add_assoc]
    rw [he] at h
    linarith

/-- Three power budgets certify a symmetric affine majorant on a positive tail rectangle. -/
theorem rectangle_majorant {p a lo hi c alpha M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (hM : 0 ≤ M) (hlu : lo*M ≤ u) (huh : u ≤ hi*M)
    (hlv : lo*M ≤ v) (hvh : v ≤ hi*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ c*M+alpha*(u+v) := by
  have hp0 : 0 < p := by linarith
  have hhi0 : 0 ≤ hi := hlo.trans hlohi.le
  have hcap00 : 1 ≤ c+alpha*lo+alpha*lo := by nlinarith only [hc]
  have hcap10 : 1 ≤ c+alpha*hi+alpha*lo := by
    nlinarith only [hc,mul_nonneg halpha (sub_nonneg.mpr hlohi.le)]
  have hcap11 : 1 ≤ c+alpha*hi+alpha*hi := by
    nlinarith only [hc,mul_nonneg halpha (sub_nonneg.mpr hlohi.le)]
  have h00 : lpNorm p ![1,lo,lo] ≤ c+alpha*lo+alpha*lo := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith)
    · intro i; fin_cases i <;> simp [abs_of_nonneg hlo] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hlo,
        show c+alpha*lo+alpha*lo=c+2*alpha*lo by ring,
        show 1+lo^a+lo^a=1+2*lo^a by ring] using hcorner00
  have h10 : lpNorm p ![1,hi,lo] ≤ c+alpha*hi+alpha*lo := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith)
    · intro i; fin_cases i <;> simp [abs_of_nonneg hlo,abs_of_nonneg hhi0] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hlo,abs_of_nonneg hhi0,
        show c+alpha*hi+alpha*lo=c+alpha*(hi+lo) by ring] using hcorner10
  have h11 : lpNorm p ![1,hi,hi] ≤ c+alpha*hi+alpha*hi := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith)
    · intro i; fin_cases i <;> simp [abs_of_nonneg hhi0] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hhi0,
        show c+alpha*hi+alpha*hi=c+2*alpha*hi by ring,
        show 1+hi^a+hi^a=1+2*hi^a by ring] using hcorner11
  rcases eq_or_lt_of_le hM with hz | hm
  · have he : M=0 := hz.symm
    subst M
    have hu : u=0 := by nlinarith only [hlu,huh]
    have hv : v=0 := by nlinarith only [hlv,hvh]
    subst u v
    simp [Real.zero_rpow hp0.ne',Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have h := rectangle_majorant_unit hp hlohi h00 h10 h11
      ((le_div_iff₀ hm).mpr hlu) ((div_le_iff₀ hm).mpr huh)
      ((le_div_iff₀ hm).mpr hlv) ((div_le_iff₀ hm).mpr hvh)
    have he : M • ![(1 : ℝ),u/M,v/M] = ![M,u,v] := by
      ext i; fin_cases i <;> simp <;> field_simp
    have hh := mul_le_mul_of_nonneg_left h hm.le
    rw [← abs_of_pos hm, ← lpNorm_smul hp0, abs_of_pos hm, he] at hh
    simp only [lpNorm,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Real.norm_eq_abs] at hh
    have he2 : M*(c+alpha*(u/M)+alpha*(v/M))=c*M+alpha*(u+v) := by
      field_simp
      ring
    rwa [he2] at hh

end HlawkaSchatten.DiagonalCutoff4

theorem solution {p a lo hi c alpha M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (hM : 0 ≤ M) (hlu : lo*M ≤ u) (huh : u ≤ hi*M)
    (hlv : lo*M ≤ v) (hvh : v ≤ hi*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ c*M+alpha*(u+v) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11 hM hlu huh hlv hvh

#print axioms solution
