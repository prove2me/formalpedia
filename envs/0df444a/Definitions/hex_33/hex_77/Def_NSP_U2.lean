-- Prove2me | Definitions.hex_33.hex_77.Def_NSP_U2
-- name    : NSP_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:09:52.819639+00:00
-- url     : https://prove2.me/theorems/3377b068-8b25-57f4-a3e0-950303c452ce
-- title:
--   Norm toolkit, strong convexity of half squared l_r norms, lifted optimizers
-- statement:
--   Support library (part 2) for the nondual Lipschitz convex optimization formalization. Proves the basic facts about the finite-dimensional norms $\|x\|_e$ (Minkowski, Hölder, monotonicity in the exponent, comparison with the platform norm), Fact 16 of the paper (the hBstrong convexity of $\tfrac12\|x\|_r^2$ for <r\le 2$), the head–tail decomposition (Lemma 8), and existence, uniqueness and continuity of the minimizer of the lifted sample problem (13).
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_c8.hex_ba.Def_NSP_Core

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.NORM

variable {d : ℕ}

lemma powSum_nonneg (e : ℝ) (x : Vec d) : 0 ≤ powSum e x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

lemma nrm_pow {e : ℝ} (he : e ≠ 0) (x : Vec d) : nrm e x ^ e = powSum e x := by
  unfold nrm; rw [one_div]; exact Real.rpow_inv_rpow (powSum_nonneg e x) he

lemma nrm_le_one_iff {e : ℝ} (he : 0 < e) (x : Vec d) : nrm e x ≤ 1 ↔ powSum e x ≤ 1 := by
  unfold nrm
  constructor
  · intro h
    have := Real.rpow_le_rpow (Real.rpow_nonneg (powSum_nonneg e x) _) h he.le
    rwa [one_div, Real.rpow_inv_rpow (powSum_nonneg e x) he.ne', Real.one_rpow] at this
  · intro h; exact Real.rpow_le_one (powSum_nonneg e x) h (by positivity)

lemma term_le_powSum (e : ℝ) (x : Vec d) (i : Fin d) : |x i| ^ e ≤ powSum e x :=
  Finset.single_le_sum (f := fun i => |x i| ^ e) (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.mem_univ i)

end NSI.NORM

namespace NSI

variable {d : ℕ}

open NSI.NORM in
theorem nrm_nonneg (e : ℝ) (x : Vec d) : 0 ≤ nrm e x :=
  Real.rpow_nonneg (powSum_nonneg e x) _

theorem nrm_zero {e : ℝ} (he : 0 < e) : nrm e (0 : Vec d) = 0 := by
  unfold nrm powSum
  simp [Real.zero_rpow he.ne']
  exact Real.zero_rpow (by positivity)

theorem nrm_smul {e : ℝ} (he : 0 < e) (c : ℝ) (x : Vec d) :
    nrm e (c • x) = |c| * nrm e x := by
  unfold nrm powSum
  have : ∀ i, |(c • x) i| ^ e = |c| ^ e * |x i| ^ e := by
    intro i; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div, Real.rpow_rpow_inv (abs_nonneg _) he.ne']

theorem nrm_neg {e : ℝ} (x : Vec d) : nrm e (-x) = nrm e x := by
  unfold nrm powSum; simp

theorem nrm_eq_zero {e : ℝ} (he : 0 < e) (x : Vec d) : nrm e x = 0 ↔ x = 0 := by
  unfold nrm
  rw [Real.rpow_eq_zero (NSI.NORM.powSum_nonneg e x) (by positivity), powSum,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h; funext i
    have := h i
    rw [Real.rpow_eq_zero (abs_nonneg _) he.ne', abs_eq_zero] at this
    exact this
  · rintro rfl i; simp [Real.zero_rpow he.ne']

theorem nrm_continuous {e : ℝ} (he : 0 < e) : Continuous (nrm e : Vec d → ℝ) := by
  unfold nrm powSum
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((continuous_apply i).abs).rpow_const (fun _ => Or.inr he.le)

theorem abs_le_nrm {e : ℝ} (he : 0 < e) (x : Vec d) (i : Fin d) : |x i| ≤ nrm e x := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x i)) e)
    (NSI.NORM.term_le_powSum e x i) (show 0 ≤ 1 / e by positivity)
  rwa [one_div, Real.rpow_rpow_inv (abs_nonneg _) he.ne', ← one_div] at h

theorem abs_le_supAbs (x : Vec d) (i : Fin d) : |x i| ≤ supAbs x :=
  le_ciSup (f := fun j => |x j|) (Set.finite_range _).bddAbove i

theorem supAbs_nonneg (x : Vec d) : 0 ≤ supAbs x :=
  Real.iSup_nonneg fun i => abs_nonneg _

theorem supAbs_le_nrm {e : ℝ} (he : 0 < e) (x : Vec d) : supAbs x ≤ nrm e x :=
  Real.iSup_le (fun i => abs_le_nrm he x i) (nrm_nonneg e x)

theorem nrm_eq_lpNorm {e : ℝ} (he : 1 ≤ e) (x : Vec d) :
    nrm e x = lpNorm (ENNReal.ofReal e) x := by
  have he0 : 0 ≤ e := by linarith
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal he0]; linarith), ENNReal.toReal_ofReal he0]
  rfl

theorem nrm_add_le {e : ℝ} (he : 1 ≤ e) (x y : Vec d) :
    nrm e (x + y) ≤ nrm e x + nrm e y := by
  have : Fact (1 ≤ ENNReal.ofReal e) := ⟨by simpa using ENNReal.ofReal_le_ofReal he⟩
  rw [nrm_eq_lpNorm he, nrm_eq_lpNorm he, nrm_eq_lpNorm he]
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem nrm_convex {e : ℝ} (he : 1 ≤ e) : ConvexOn ℝ Set.univ (nrm e : Vec d → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  have he0 : 0 < e := by linarith
  calc nrm e (a • x + b • y) ≤ nrm e (a • x) + nrm e (b • y) := nrm_add_le he _ _
    _ = a • nrm e x + b • nrm e y := by
      rw [nrm_smul he0, nrm_smul he0, abs_of_nonneg ha, abs_of_nonneg hb]; rfl

open NSI.NORM in
theorem nrm_anti {e e' : ℝ} (he : 1 ≤ e) (hee : e ≤ e') (x : Vec d) : nrm e' x ≤ nrm e x := by
  have he0 : 0 < e := by linarith
  have he0' : 0 < e' := by linarith
  by_cases hx : x = 0
  · subst hx; rw [nrm_zero he0', nrm_zero he0]
  have hN : 0 < nrm e x :=
    lt_of_le_of_ne (nrm_nonneg e x) (fun h => hx ((nrm_eq_zero he0 x).1 h.symm))
  set z : Vec d := (nrm e x)⁻¹ • x with hz
  have hxz : x = nrm e x • z := by rw [hz, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have hz1 : nrm e z = 1 := by
    rw [hz, nrm_smul he0, abs_of_pos (inv_pos.2 hN), inv_mul_cancel₀ hN.ne']
  have hS : powSum e z ≤ 1 := (nrm_le_one_iff he0 z).1 hz1.le
  have hS' : powSum e' z ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hS
    have hi : |z i| ≤ 1 := hz1 ▸ abs_le_nrm he0 z i
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hi he0.le hee
  have h1 : nrm e' z ≤ 1 := (nrm_le_one_iff he0' z).2 hS'
  calc nrm e' x = nrm e x * nrm e' z := by
        conv_lhs => rw [hxz]
        rw [nrm_smul he0', abs_of_pos hN]
    _ ≤ nrm e x * 1 := mul_le_mul_of_nonneg_left h1 hN.le
    _ = nrm e x := mul_one _

open NSI.NORM in
theorem nrm_le_card {e e' : ℝ} (he : 1 ≤ e) (hee : e ≤ e') (x : Vec d) :
    nrm e x ≤ (d : ℝ) ^ (1 / e - 1 / e') * nrm e' x := by
  have he0 : 0 < e := by linarith
  have he0' : 0 < e' := by linarith
  have hp : 1 ≤ e' / e := by rw [le_div_iff₀ he0]; linarith
  have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i => |x i| ^ e) hp (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [Finset.card_univ, Fintype.card_fin] at key
  have h2 : ∀ i, (|x i| ^ e) ^ (e' / e) = |x i| ^ e' := fun i => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ he0.ne']
  simp only [h2] at key
  change powSum e x ^ (e' / e) ≤ (d : ℝ) ^ (e' / e - 1) * powSum e' x at key
  have key2 := Real.rpow_le_rpow (Real.rpow_nonneg (powSum_nonneg e x) _) key
    (show 0 ≤ 1 / e' by positivity)
  rw [← Real.rpow_mul (powSum_nonneg e x),
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (powSum_nonneg e' x),
    ← Real.rpow_mul (Nat.cast_nonneg d)] at key2
  unfold nrm
  convert key2 using 3
  · field_simp
  · field_simp

theorem holder {e e' : ℝ} (he : 1 < e) (hconj : 1 / e + 1 / e' = 1) (x y : Vec d) :
    |dotV x y| ≤ nrm e x * nrm e' y := by
  have hc : e.HolderConjugate e' := Real.holderConjugate_iff.2 ⟨he, by simpa [one_div] using hconj⟩
  have h1 := Real.inner_le_Lp_mul_Lq Finset.univ x y hc
  have h2 := Real.inner_le_Lp_mul_Lq Finset.univ (-x) y hc
  simp only [Pi.neg_apply, abs_neg, neg_mul, Finset.sum_neg_distrib] at h2
  unfold dotV nrm powSum
  rw [abs_le]; constructor <;> linarith

theorem holder_one (x y : Vec d) : |dotV x y| ≤ nrm 1 x * supAbs y := by
  unfold dotV nrm powSum
  simp only [Real.rpow_one, div_one]
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |x i| * supAbs y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_supAbs y i) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem abs_le_lpNorm (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) (i : Fin d) :
    |x i| ≤ lpNorm r x := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  simpa using PiLp.norm_apply_le (WithLp.toLp r x) i

theorem lpNorm_le_nrm (r : ℝ≥0∞) {a : ℝ} (ha : 1 ≤ a) (har : ENNReal.ofReal a ≤ r)
    (x : Vec d) : lpNorm r x ≤ nrm a x := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
    rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i => by simpa using abs_le_nrm (by linarith) x i)
      (nrm_nonneg a x)
  · have hr' : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr).symm
    have har' : a ≤ r.toReal := by
      rw [hr'] at har; exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 har
    rw [hr', ← nrm_eq_lpNorm (by linarith) x]
    exact nrm_anti ha har' x

theorem dot_le_dual (q : ℝ≥0∞) (hq : 1 < q) {b : ℝ} (hb : 1 < b) (hbq : ENNReal.ofReal b ≤ q)
    (g w : Vec d) : |dotV g w| ≤ lpNorm (dual q) g * nrm b w := by
  have hb0 : 0 < b := by linarith
  have hib : 1 / b < 1 := by rw [div_lt_one hb0]; exact hb
  have hc0 : 0 < 1 - 1 / b := by linarith
  set c : ℝ := (1 - 1 / b)⁻¹ with hc
  have hconj : 1 / b + 1 / c = 1 := by simp only [hc, one_div, inv_inv]; ring

  have ht1 : q⁻¹ < 1 := ENNReal.inv_lt_one.2 hq
  have htb : q⁻¹ ≤ ENNReal.ofReal (1 / b) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hb0]; exact ENNReal.inv_le_inv.2 hbq
  have ht'b : q⁻¹.toReal ≤ 1 / b := ENNReal.toReal_le_of_le_ofReal (by positivity) htb
  have ht'0 : 0 ≤ q⁻¹.toReal := ENNReal.toReal_nonneg
  have hpos : 0 < 1 - q⁻¹ := tsub_pos_iff_lt.2 ht1
  have hdt : dual q ≠ ⊤ := ENNReal.inv_ne_top.2 hpos.ne'
  have hr : (dual q).toReal = (1 - q⁻¹.toReal)⁻¹ := by
    unfold dual
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le ht1.le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hr0 : 0 < 1 - q⁻¹.toReal := by linarith
  have hr1 : 1 ≤ (dual q).toReal := by rw [hr]; exact (one_le_inv₀ hr0).2 (by linarith)
  have hrc : (dual q).toReal ≤ c := by rw [hr, hc]; exact inv_anti₀ hc0 (by linarith)
  have hL : lpNorm (dual q) g = nrm (dual q).toReal g := by
    rw [nrm_eq_lpNorm hr1, ENNReal.ofReal_toReal hdt]
  have hH := holder hb hconj w g
  have hsym : dotV g w = dotV w g := by unfold dotV; simp only [mul_comm]
  rw [hL, hsym, mul_comm]
  exact hH.trans (mul_le_mul_of_nonneg_left (nrm_anti hr1 hrc g) (nrm_nonneg b w))

open NSI.NORM in

theorem head_tail_lift (P : SP) (d H : ℕ) (hH : 1 ≤ H) (hP : LiftOK P d H) (y : Vec d)
    (hy : nrm P.a y ≤ 1) :
    nrm 1 (fun i => if P.thr < |y i| then y i else 0) ≤ P.R1 ∧
    nrm P.b (y - fun i => if P.thr < |y i| then y i else 0) ≤ P.Rb := by
  obtain ⟨ha1, hab, -, hb1, -, hR1, hRb, -, -, hthr⟩ := hP
  have ha0 : 0 < P.a := by linarith
  have hb0 : 0 < P.b := by linarith
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hS : powSum P.a y ≤ 1 := (nrm_le_one_iff ha0 y).1 hy
  have hthr0 : 0 < P.thr := by rw [hthr]; positivity
  have hthra : P.thr ^ P.a = (H : ℝ)⁻¹ := by
    rw [hthr, ← Real.rpow_mul hH0.le, neg_mul, one_div, inv_mul_cancel₀ ha0.ne',
      Real.rpow_neg_one]
  constructor
  · set A := Finset.univ.filter (fun i => P.thr < |y i|) with hA
    have hsumA : ∑ i ∈ A, |y i| ^ P.a ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hS
    have hcard : (A.card : ℝ) ≤ H := by
      have h1 : A.card • (H : ℝ)⁻¹ ≤ ∑ i ∈ A, |y i| ^ P.a := by
        refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
        rw [← hthra]
        exact Real.rpow_le_rpow hthr0.le (Finset.mem_filter.1 hi).2.le ha0.le
      rw [nsmul_eq_mul, ← div_eq_mul_inv] at h1
      exact (div_le_one hH0).1 (h1.trans hsumA)
    have hu : nrm 1 (fun i => if P.thr < |y i| then y i else 0) = ∑ i ∈ A, |y i| := by
      unfold nrm powSum
      simp only [Real.rpow_one, div_one, hA, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hsum0 : 0 ≤ ∑ i ∈ A, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have key := Real.rpow_sum_le_const_mul_sum_rpow A y ha1
    have k2 : (∑ i ∈ A, |y i|) ^ P.a ≤ (H : ℝ) ^ (P.a - 1) := by
      calc _ ≤ _ := key
        _ ≤ (H : ℝ) ^ (P.a - 1) * 1 :=
          mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)) hsumA
            (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
        _ = _ := mul_one _
    rw [hu, hR1]
    calc ∑ i ∈ A, |y i| = ((∑ i ∈ A, |y i|) ^ P.a) ^ (1 / P.a) := by
          rw [one_div, Real.rpow_rpow_inv hsum0 ha0.ne']
      _ ≤ ((H : ℝ) ^ (P.a - 1)) ^ (1 / P.a) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hsum0 _) k2 (by positivity)
      _ = _ := by rw [← Real.rpow_mul hH0.le]; congr 1; field_simp
  · set v : Vec d := (y - fun i => if P.thr < |y i| then y i else 0) with hvdef
    have hv : ∀ i, v i = if P.thr < |y i| then 0 else y i := by
      intro i; simp only [hvdef, Pi.sub_apply]; split_ifs <;> ring
    have hterm : ∀ i, |v i| ^ P.b ≤ P.thr ^ (P.b - P.a) * |y i| ^ P.a := by
      intro i; rw [hv i]; split_ifs with h
      · simp only [abs_zero, Real.zero_rpow hb0.ne']; positivity
      · replace h := not_lt.1 h
        have e1 : |y i| ^ P.b = |y i| ^ (P.b - P.a) * |y i| ^ P.a := by
          rw [← Real.rpow_add' (abs_nonneg _) (by ring_nf; exact hb0.ne')]; congr 1; ring
        rw [e1]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    have hPv : powSum P.b v ≤ P.thr ^ (P.b - P.a) := by
      calc powSum P.b v ≤ ∑ i, P.thr ^ (P.b - P.a) * |y i| ^ P.a :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = P.thr ^ (P.b - P.a) * powSum P.a y := by rw [← Finset.mul_sum]; rfl
        _ ≤ P.thr ^ (P.b - P.a) * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = _ := mul_one _
    calc nrm P.b v ≤ (P.thr ^ (P.b - P.a)) ^ (1 / P.b) :=
          Real.rpow_le_rpow (powSum_nonneg _ _) hPv (by positivity)
      _ = _ := by
          rw [hRb, hthr, ← Real.rpow_mul hH0.le, ← Real.rpow_mul hH0.le]; congr 1
          field_simp; ring

end NSI
end

section
open NondualStable.Optimization
open Finset

namespace NSI.STRCVX

variable {d : ℕ}

lemma holder_step {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a h : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    (∑ i, |h i| ^ r) ^ (2 / r) ≤
      (∑ i, a i ^ (r / 2)) ^ (2 / r - 1) * ∑ i, a i ^ (r / 2 - 1) * h i ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  have key := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset (Fin d)) hp
    (fun i => a i ^ (r / 2)) (fun i => |h i| ^ r * a i ^ (-(r / 2)))
    (fun i => (Real.rpow_pos_of_pos (ha i) _).le)
    (fun i => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (ha i) _).le)
  have e1 : ∀ i, a i ^ (r / 2) * (|h i| ^ r * a i ^ (-(r / 2))) = |h i| ^ r := by
    intro i
    rw [mul_left_comm, ← Real.rpow_add (ha i)]; simp
  have e2 : ∀ i, a i ^ (r / 2) * (|h i| ^ r * a i ^ (-(r / 2))) ^ (2 / r) =
      a i ^ (r / 2 - 1) * h i ^ 2 := by
    intro i
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (ha i) _).le,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (ha i).le]
    have h1 : r * (2 / r) = ((2 : ℕ) : ℝ) := by field_simp; norm_num
    have h2 : -(r / 2) * (2 / r) = -1 := by field_simp
    rw [h1, Real.rpow_natCast, sq_abs, h2, show r / 2 - 1 = r / 2 + (-1) by ring,
      Real.rpow_add (ha i)]
    ring
  simp only [e1, e2] at key
  have hpinv : (2 / r)⁻¹ = r / 2 := by rw [inv_div]
  rw [hpinv] at key
  have hS : 0 ≤ ∑ i, |h i| ^ r := sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hN : 0 ≤ ∑ i, a i ^ (r / 2) := sum_nonneg fun i _ => (Real.rpow_pos_of_pos (ha i) _).le
  have hT : 0 ≤ ∑ i, a i ^ (r / 2 - 1) * h i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (Real.rpow_pos_of_pos (ha i) _).le (sq_nonneg _)
  have := Real.rpow_le_rpow hS key (by positivity : (0:ℝ) ≤ 2 / r)
  rw [Real.mul_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg hT _), ← Real.rpow_mul hN,
    ← Real.rpow_mul hT] at this
  have q1 : (1 - r / 2) * (2 / r) = 2 / r - 1 := by field_simp
  have q2 : r / 2 * (2 / r) = 1 := by field_simp
  rwa [q1, q2, Real.rpow_one] at this

lemma one_dim {g D D' : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g (D t) t)
    (hD : ∀ t, HasDerivAt D (D' t) t) (hc : ∀ t, c ≤ D' t) :
    g 0 + D 0 + c / 2 ≤ g 1 := by
  have hk1 : ∀ t, HasDerivAt (fun t => D t - c * t) (D' t - c * 1) t := fun t =>
    (hD t).sub ((hasDerivAt_id' t).const_mul c)
  have hm1 : ∀ t, HasDerivAt (fun t => g t - D 0 * t - c / 2 * t ^ 2)
      (D t - D 0 * 1 - c / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) t := fun t =>
    ((hg t).sub ((hasDerivAt_id' t).const_mul (D 0))).sub ((hasDerivAt_pow 2 t).const_mul (c / 2))
  have hk : Monotone (fun t => D t - c * t) := by
    apply monotone_of_deriv_nonneg
    · intro t; exact (hk1 t).differentiableAt
    · intro t
      rw [(hk1 t).deriv]; linarith [hc t]
  have hm : MonotoneOn (fun t => g t - D 0 * t - c / 2 * t ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t => D t - D 0 - c * t)
    · intro t _
      exact (hm1 t).continuousAt.continuousWithinAt
    · intro t _
      exact ((hm1 t).congr_deriv (by push_cast; ring)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have := hk (le_of_lt ht)
      simp at this; linarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp at this; linarith

lemma termwise {r ε z hh A : ℝ} (hr2 : r ≤ 2) (hε : 0 < ε) (hA : A = z ^ 2 + ε) :
    (r - 1) * (A ^ (r / 2 - 1) * hh ^ 2) ≤
      (2 * z * hh * (r / 2 - 1) * A ^ (r / 2 - 1 - 1) * z + A ^ (r / 2 - 1) * hh) * hh := by
  have hApos : 0 < A := by rw [hA]; positivity
  rw [Real.rpow_sub_one hApos.ne' (r / 2 - 1)]
  have hP : 0 ≤ A ^ (r / 2 - 1) := (Real.rpow_pos_of_pos hApos _).le
  have key : (2 * z * hh * (r / 2 - 1) * (A ^ (r / 2 - 1) / A) * z + A ^ (r / 2 - 1) * hh) * hh -
      (r - 1) * (A ^ (r / 2 - 1) * hh ^ 2) = A ^ (r / 2 - 1) * hh ^ 2 * (2 - r) * ε / A := by
    field_simp
    rw [hA]; ring
  have : 0 ≤ A ^ (r / 2 - 1) * hh ^ 2 * (2 - r) * ε / A := by
    apply div_nonneg _ hApos.le
    apply mul_nonneg (mul_nonneg (mul_nonneg hP (sq_nonneg _)) (by linarith)) hε.le
  linarith

lemma eps_ineq {r ε : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (hε : 0 < ε) (hd : 0 < d)
    (x h : Fin d → ℝ) :
    (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 +
      (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
        ∑ i, (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i +
      (r - 1) * (∑ i, |h i| ^ r) ^ (2 / r) / 2 ≤
    (∑ i, ((x i + h i) ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  have h21 : 0 ≤ 2 / r - 1 := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Fin d → ℝ, A = fun t i => (x i + t * h i) ^ 2 + ε := ⟨_, rfl⟩
  have hAe : ∀ t i, A t i = (x i + t * h i) ^ 2 + ε := fun t i => by rw [hA]
  have hApos : ∀ t i, 0 < A t i := fun t i => by rw [hAe]; positivity
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hNpos : ∀ t, 0 < ∑ i, A t i ^ (r / 2) := fun t =>
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hApos t i) _) hne
  have hz : ∀ i t, HasDerivAt (fun t => x i + t * h i) (h i) t := fun i t =>
    (((hasDerivAt_id' t).mul_const (h i)).const_add (x i)).congr_deriv (by ring)
  have hAd : ∀ i t, HasDerivAt (fun t => A t i) (2 * (x i + t * h i) * h i) t := fun i t => by
    rw [hA]
    exact (((hz i t).pow 2).add_const ε).congr_deriv (by norm_num)
  have hF : ∀ i t, HasDerivAt (fun t => A t i ^ (r / 2))
      (2 * (x i + t * h i) * h i * (r / 2) * A t i ^ (r / 2 - 1)) t := fun i t =>
    (hAd i t).rpow_const (Or.inl (hApos t i).ne')
  have hN : ∀ t, HasDerivAt (fun t => ∑ i, A t i ^ (r / 2))
      (∑ i, 2 * (x i + t * h i) * h i * (r / 2) * A t i ^ (r / 2 - 1)) t := fun t =>
    HasDerivAt.fun_sum (A := fun i t => A t i ^ (r / 2)) (fun i _ => hF i t)
  have hNS : ∀ t, (∑ i, 2 * (x i + t * h i) * h i * (r / 2) * A t i ^ (r / 2 - 1)) =
      r * ∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i := fun t => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hg : ∀ t, HasDerivAt (fun t => (∑ i, A t i ^ (r / 2)) ^ (2 / r) / 2)
      ((∑ i, A t i ^ (r / 2)) ^ (2 / r - 1) * ∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i)
      t := fun t => by
    refine (((hN t).rpow_const (Or.inr hp)).div_const 2).congr_deriv ?_
    rw [hNS]; field_simp
  have hG : ∀ i t, HasDerivAt (fun t => A t i ^ (r / 2 - 1))
      (2 * (x i + t * h i) * h i * (r / 2 - 1) * A t i ^ (r / 2 - 1 - 1)) t := fun i t =>
    (hAd i t).rpow_const (Or.inl (hApos t i).ne')
  have hS : ∀ t, HasDerivAt (fun t => ∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i)
      (∑ i, (2 * (x i + t * h i) * h i * (r / 2 - 1) * A t i ^ (r / 2 - 1 - 1) * (x i + t * h i)
        + A t i ^ (r / 2 - 1) * h i) * h i) t := fun t =>
    HasDerivAt.fun_sum (A := fun i t => A t i ^ (r / 2 - 1) * (x i + t * h i) * h i)
      (fun i _ => ((hG i t).mul (hz i t)).mul_const (h i))
  have hD : ∀ t, HasDerivAt
      (fun t => (∑ i, A t i ^ (r / 2)) ^ (2 / r - 1) *
        ∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i)
      ((∑ i, 2 * (x i + t * h i) * h i * (r / 2) * A t i ^ (r / 2 - 1)) * (2 / r - 1) *
          (∑ i, A t i ^ (r / 2)) ^ (2 / r - 1 - 1) *
          (∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i) +
        (∑ i, A t i ^ (r / 2)) ^ (2 / r - 1) *
          ∑ i, (2 * (x i + t * h i) * h i * (r / 2 - 1) * A t i ^ (r / 2 - 1 - 1) *
            (x i + t * h i) + A t i ^ (r / 2 - 1) * h i) * h i) t := fun t =>
    ((hN t).rpow_const (Or.inl (hNpos t).ne')).mul (hS t)
  have hc : ∀ t, (r - 1) * (∑ i, |h i| ^ r) ^ (2 / r) ≤
      (∑ i, 2 * (x i + t * h i) * h i * (r / 2) * A t i ^ (r / 2 - 1)) * (2 / r - 1) *
          (∑ i, A t i ^ (r / 2)) ^ (2 / r - 1 - 1) *
          (∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i) +
        (∑ i, A t i ^ (r / 2)) ^ (2 / r - 1) *
          ∑ i, (2 * (x i + t * h i) * h i * (r / 2 - 1) * A t i ^ (r / 2 - 1 - 1) *
            (x i + t * h i) + A t i ^ (r / 2 - 1) * h i) * h i := fun t => by
    rw [hNS]
    set S := ∑ i, A t i ^ (r / 2 - 1) * (x i + t * h i) * h i
    set N := ∑ i, A t i ^ (r / 2)
    have hNp : 0 ≤ N ^ (2 / r - 1 - 1) := Real.rpow_nonneg (hNpos t).le _
    have t1 : 0 ≤ r * S * (2 / r - 1) * N ^ (2 / r - 1 - 1) * S := by
      have e : r * S * (2 / r - 1) * N ^ (2 / r - 1 - 1) * S =
          (r * (2 / r - 1) * N ^ (2 / r - 1 - 1)) * (S * S) := by ring
      rw [e]; exact mul_nonneg (mul_nonneg (mul_nonneg hr0.le h21) hNp) (mul_self_nonneg S)
    have t2 : (r - 1) * ∑ i, A t i ^ (r / 2 - 1) * h i ^ 2 ≤
        ∑ i, (2 * (x i + t * h i) * h i * (r / 2 - 1) * A t i ^ (r / 2 - 1 - 1) *
            (x i + t * h i) + A t i ^ (r / 2 - 1) * h i) * h i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => termwise hr2 hε (hAe t i))
    have t3 := holder_step hr1 hr2 (A t) h (hApos t)
    have hN1 : 0 ≤ N ^ (2 / r - 1) := Real.rpow_nonneg (hNpos t).le _
    have t4 := mul_le_mul_of_nonneg_left t2 hN1
    have t5 := mul_le_mul_of_nonneg_left t3 (by linarith : (0:ℝ) ≤ r - 1)
    nlinarith
  have := one_dim hg hD hc
  simp only [hAe, zero_mul, add_zero, one_mul] at this
  linarith

lemma sq_rpow (u s : ℝ) : (u ^ 2) ^ s = |u| ^ (2 * s) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u)]; norm_num

lemma nrm_sq_eq {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    nrm r v ^ 2 = (∑ i, |v i| ^ r) ^ (2 / r) := by
  unfold nrm powSum
  rw [← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1; field_simp; norm_num

lemma nrm_rpow_eq {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    nrm r v ^ (2 - r) = (∑ i, |v i| ^ r) ^ (2 / r - 1) := by
  unfold nrm powSum
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1; field_simp

lemma grad_term (r xi hi : ℝ) :
    (xi ^ 2) ^ (r / 2 - 1) * xi * hi = sgnR xi * |xi| ^ (r - 1) * hi := by
  by_cases hx : xi = 0
  · simp [hx, sgnR]
  have hax : 0 < |xi| := abs_pos.mpr hx
  rw [sq_rpow, show 2 * (r / 2 - 1) = r - 2 by ring, show r - 1 = (r - 2) + 1 by ring,
    Real.rpow_add_one hax.ne']
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h]; simp only [sgnR, h, if_true]; ring
  · rw [abs_of_pos h]; simp only [sgnR, h, not_lt.mpr h.le, if_true, if_false]; ring

end NSI.STRCVX

namespace NSI

open NSI.STRCVX

variable {d : ℕ}

theorem halfsq_strong {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (x y : Vec d) :
    nrm r x ^ 2 / 2 + dotV (gradHalfSq r x) (y - x) + (r - 1) / 2 * nrm r (y - x) ^ 2 ≤
      nrm r y ^ 2 / 2 := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  have h21 : 0 ≤ 2 / r - 1 := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (0 : ℝ) ^ r⁻¹ = 0 := Real.zero_rpow (by positivity)
    simp [nrm, powSum, dotV, h0]
  obtain ⟨h, hh⟩ : ∃ h : Vec d, h = y - x := ⟨_, rfl⟩
  rw [← hh]
  have hy : ∀ i, x i + h i = y i := fun i => by simp [hh]
  have hLR : ∀ ε ∈ Set.Ioi (0 : ℝ),
      (fun ε : ℝ => (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 +
        (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
          ∑ i, (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i +
        (r - 1) * (∑ i, |h i| ^ r) ^ (2 / r) / 2) ε ≤
      (fun ε : ℝ => (∑ i, (y i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2) ε := fun ε hε => by
    have := eps_ineq hr1 hr2 hε hd x h
    simp only [hy] at this
    exact this
  have hcp : ∀ v : Vec d, Continuous (fun ε : ℝ => ∑ i, (v i ^ 2 + ε) ^ (r / 2)) := fun v =>
    continuous_finsetSum _ (fun i _ =>
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by positivity)))
  have hR : ContinuousAt (fun ε : ℝ => (∑ i, (y i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2) 0 :=
    (((hcp y).rpow_const (fun _ => Or.inr (by positivity))).div_const 2).continuousAt
  have hT : ContinuousAt (fun ε : ℝ => ∑ i, (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i) 0 := by
    refine tendsto_finsetSum (f := fun i ε => (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i) _
      (fun i _ => ?_)
    show ContinuousAt (fun ε => (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i) 0
    by_cases hx : x i = 0
    · simp only [hx, mul_zero, zero_mul]; exact continuousAt_const
    · exact (((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by simp [hx]))).mul_const _).mul_const _
  have hL : ContinuousAt (fun ε : ℝ => (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r) / 2 +
        (∑ i, (x i ^ 2 + ε) ^ (r / 2)) ^ (2 / r - 1) *
          ∑ i, (x i ^ 2 + ε) ^ (r / 2 - 1) * x i * h i +
        (r - 1) * (∑ i, |h i| ^ r) ^ (2 / r) / 2) 0 :=
    ((((hcp x).rpow_const (fun _ => Or.inr (by positivity))).div_const 2).continuousAt.add
      (((hcp x).rpow_const (fun _ => Or.inr h21)).continuousAt.mul hT)).add continuousAt_const
  have key := le_of_tendsto_of_tendsto (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) hLR)
  simp only [add_zero] at key
  have e1 : ∀ v : Vec d, ∑ i, (v i ^ 2) ^ (r / 2) = ∑ i, |v i| ^ r := fun v =>
    Finset.sum_congr rfl fun i _ => by rw [sq_rpow]; congr 1; ring
  have e2 : ∑ i, (x i ^ 2) ^ (r / 2 - 1) * x i * h i = ∑ i, sgnR (x i) * |x i| ^ (r - 1) * h i :=
    Finset.sum_congr rfl fun i _ => grad_term r (x i) (h i)
  have e3 : dotV (gradHalfSq r x) h =
      nrm r x ^ (2 - r) * ∑ i, sgnR (x i) * |x i| ^ (r - 1) * h i := by
    unfold dotV gradHalfSq
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e1, e2] at key
  rw [e3, nrm_sq_eq hr0, nrm_sq_eq hr0, nrm_sq_eq hr0, nrm_rpow_eq hr0]
  linarith

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.XSTAR

open NSI

variable {d : ℕ}

theorem dotV_smul_right (x y : Vec d) (c : ℝ) : dotV x (c • y) = c * dotV x y := by
  unfold dotV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem dotV_add_right (x y z : Vec d) : dotV x (y + z) = dotV x y + dotV x z := by
  unfold dotV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem dotV_sub_left (x y z : Vec d) : dotV (x - y) z = dotV x z - dotV y z := by
  unfold dotV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem dotV_sub_right (x y z : Vec d) : dotV x (y - z) = dotV x y - dotV x z := by
  unfold dotV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem dotV_continuous (g : Vec d) : Continuous (fun u : Vec d => dotV g u) := by
  unfold dotV
  fun_prop

theorem half_mid {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (x y : Vec d) :
    nrm r ((1 / 2 : ℝ) • (x + y)) ^ 2 / 2 + (r - 1) / 8 * nrm r (x - y) ^ 2 ≤
      (nrm r x ^ 2 / 2 + nrm r y ^ 2 / 2) / 2 := by
  set m : Vec d := (1 / 2 : ℝ) • (x + y) with hm
  have h1 := halfsq_strong hr1 hr2 m x
  have h2 := halfsq_strong hr1 hr2 m y
  have e1 : x - m = (1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have e2 : y - m = (-1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e1, dotV_smul_right, nrm_smul (e := r) (by linarith) (1 / 2) (x - y)] at h1
  rw [e2, dotV_smul_right, nrm_smul (e := r) (by linarith) (-1 / 2) (x - y)] at h2
  have a1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have a2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [a1] at h1
  rw [a2] at h2
  nlinarith [h1, h2]

theorem liftK_mid (P : SP) (hb1 : 1 < P.b) (K : Set (Vec d)) (hKc : Convex ℝ K)
    {w w' : Vec d × Vec d} (hw : w ∈ liftK P K) (hw' : w' ∈ liftK P K) :
    ((1 / 2 : ℝ) • (w.1 + w'.1), (1 / 2 : ℝ) • (w.2 + w'.2)) ∈ liftK P K := by
  obtain ⟨hK, h1, hb⟩ := hw
  obtain ⟨hK', h1', hb'⟩ := hw'
  refine ⟨?_, ?_, ?_⟩
  · have := hKc hK hK' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    simp only [smul_add]
    abel
  · have := (nrm_convex (d := d) (le_refl (1 : ℝ))).2 (Set.mem_univ w.1) (Set.mem_univ w'.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm 1 ((1 / 2 : ℝ) • (w.1 + w'.1)) ≤ P.R1
    rw [smul_add]
    linarith
  · have := (nrm_convex (d := d) hb1.le).2 (Set.mem_univ w.2) (Set.mem_univ w'.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm P.b ((1 / 2 : ℝ) • (w.2 + w'.2)) ≤ P.Rb
    rw [smul_add]
    linarith

theorem liftK_compact (P : SP) (hb1 : 1 < P.b) (K : Set (Vec d)) (hK : IsCompact K) :
    IsCompact (liftK P K) := by
  let B : Set (Vec d) := Set.pi Set.univ (fun _ => Set.Icc (-P.R1) P.R1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  let f : Vec d × Vec d → Vec d × Vec d := fun p => (p.2, p.1 - p.2)
  have hf : Continuous f := by fun_prop
  have hC : IsCompact (f '' (K ×ˢ B)) := (hK.prod hB).image hf
  refine hC.of_isClosed_subset ?_ ?_
  · have c1 : IsClosed {w : Vec d × Vec d | w.1 + w.2 ∈ K} :=
      hK.isClosed.preimage (by fun_prop)
    have c2 : IsClosed {w : Vec d × Vec d | nrm 1 w.1 ≤ P.R1} :=
      isClosed_le ((nrm_continuous (by norm_num)).comp continuous_fst) continuous_const
    have c3 : IsClosed {w : Vec d × Vec d | nrm P.b w.2 ≤ P.Rb} :=
      isClosed_le ((nrm_continuous (by linarith)).comp continuous_snd) continuous_const
    exact c1.inter (c2.inter c3)
  · rintro w ⟨hK1, h1, _⟩
    refine ⟨(w.1 + w.2, w.1), ⟨hK1, ?_⟩, ?_⟩
    · intro i _
      have := abs_le_nrm (by norm_num : (0 : ℝ) < 1) w.1 i
      exact abs_le.1 (this.trans h1)
    · simp [f]

theorem Fobj_cont (P : SP) (hb1 : 1 < P.b) (hs1 : 1 < P.s) (g : Vec d) :
    Continuous (fun w : Vec d × Vec d => Fobj P g w.1 w.2) := by
  unfold Fobj
  have hb := (nrm_continuous (d := d) (by linarith : (0 : ℝ) < P.b))
  have hs := (nrm_continuous (d := d) (by linarith : (0 : ℝ) < P.s))
  have hd := dotV_continuous g
  have : Continuous (fun w : Vec d × Vec d => nrm P.b w.2) := hb.comp continuous_snd
  have : Continuous (fun w : Vec d × Vec d => nrm P.s w.1) := hs.comp continuous_fst
  have : Continuous (fun w : Vec d × Vec d => dotV g w.1) := hd.comp continuous_fst
  fun_prop

theorem exists_opt (P : SP) (hb1 : 1 < P.b) (hs1 : 1 < P.s) (K : Set (Vec d)) (hK : IsCompact K)
    (hne : (liftK P K).Nonempty) (g : Vec d) : ∃ w, IsOpt P K g w := by
  obtain ⟨w, hw, hmin⟩ := (liftK_compact P hb1 K hK).exists_isMinOn hne
    (Fobj_cont P hb1 hs1 g).continuousOn
  exact ⟨w, hw, fun w' hw' => hmin hw'⟩

theorem Fobj_mid (P : SP) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s) (hs2 : P.s ≤ 2)
    (hmu : 0 < P.mu) (g : Vec d) (w w' : Vec d × Vec d) :
    Fobj P g ((1 / 2 : ℝ) • (w.1 + w'.1)) ((1 / 2 : ℝ) • (w.2 + w'.2)) +
      ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2) / 8
      ≤ (Fobj P g w.1 w.2 + Fobj P g w'.1 w'.2) / 2 := by
  have hv := half_mid hb1 hb2 w.2 w'.2
  have hu := half_mid hs1 hs2 w.1 w'.1
  have hu' := mul_le_mul_of_nonneg_left hu hmu.le
  unfold Fobj
  rw [dotV_smul_right, dotV_add_right]
  nlinarith [hv, hu']

theorem opt_gap (P : SP) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s) (hs2 : P.s ≤ 2)
    (hmu : 0 < P.mu) (K : Set (Vec d)) (hKc : Convex ℝ K) (g : Vec d) {w w' : Vec d × Vec d}
    (hw : IsOpt P K g w) (hw' : w' ∈ liftK P K) :
    ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2) / 4
      ≤ Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2 := by
  have hm := hw.2 _ (liftK_mid P hb1 K hKc hw.1 hw')
  have := Fobj_mid P hb1 hb2 hs1 hs2 hmu g w w'
  simp only at hm
  linarith

theorem wstar_eq (P : SP) (K : Set (Vec d)) (g : Vec d) (h : ∃ w, IsOpt P K g w) :
    IsOpt P K g (wstar P K g) := by
  have : wstar P K g = Classical.choose h := by
    unfold wstar
    simp only [dif_pos h]
  rw [this]
  exact Classical.choose_spec h

theorem supAbs_le_dist (g g' : Vec d) : supAbs (g - g') ≤ dist g g' := by
  unfold supAbs
  refine Real.iSup_le (fun i => ?_) dist_nonneg
  have := dist_le_pi_dist g g' i
  rw [Real.dist_eq] at this
  simpa using this

theorem supAbs_zero_aux : supAbs (0 : Vec d) = 0 := by
  unfold supAbs
  simp

theorem lip_cont (f : Vec d → ℝ) (C : ℝ) (h : ∀ g g', |f g - f g'| ≤ C * dist g g') :
    Continuous f := by
  refine (LipschitzWith.of_dist_le' (K := C) fun x y => ?_).continuous
  rw [Real.dist_eq]
  exact h x y

theorem dotV_comm (x y : Vec d) : dotV x y = dotV y x := by
  unfold dotV
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem real_bound {A B t e m bb : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : 0 < m)
    (hbb : 0 < bb) (he : 0 ≤ e) (h : bb * B ^ 2 + m * A ^ 2 ≤ e * t * A) :
    A ≤ (e / m) * t ∧ B ≤ (1 + e * (e / m) / bb) * t := by
  have hA' : A ≤ (e / m) * t := by
    rcases hA.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h1 : (m * A) * A ≤ (e * t) * A := by nlinarith
      have h2 : m * A ≤ e * t := le_of_mul_le_mul_right h1 h0
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith
  refine ⟨hA', ?_⟩
  set q := e * (e / m) / bb with hq
  have hq0 : 0 ≤ q := by positivity
  have h3 : bb * B ^ 2 ≤ e * (e / m) * t ^ 2 := by
    have : e * t * A ≤ e * t * ((e / m) * t) := mul_le_mul_of_nonneg_left hA' (by positivity)
    nlinarith
  have h4 : B ^ 2 ≤ q * t ^ 2 := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hbb]
    linarith
  have h5 : B ^ 2 ≤ ((1 + q) * t) ^ 2 := by
    have : q * t ^ 2 ≤ ((1 + q) * t) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg q]
    linarith
  exact (pow_le_pow_iff_left₀ hB (by positivity) two_ne_zero).1 h5

theorem opt_stable (P : SP) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s) (hs2 : P.s ≤ 2)
    (hmu : 0 < P.mu) (K : Set (Vec d)) (hKc : Convex ℝ K) {g g' : Vec d}
    {w w' : Vec d × Vec d} (hw : IsOpt P K g w) (hw' : IsOpt P K g' w') :
    let e := 2 * |P.eta| * (d : ℝ) ^ (1 / 1 - 1 / P.s)
    nrm P.s (w.1 - w'.1) ≤ (e / (P.mu * (P.s - 1))) * supAbs (g - g') ∧
    nrm P.b (w.2 - w'.2) ≤ (1 + e * (e / (P.mu * (P.s - 1))) / (P.b - 1)) * supAbs (g - g') := by
  intro e
  have g1 := opt_gap P hb1 hb2 hs1 hs2 hmu K hKc g hw hw'.1
  have g2 := opt_gap P hb1 hb2 hs1 hs2 hmu K hKc g' hw' hw.1
  rw [← neg_sub w.2 w'.2, ← neg_sub w.1 w'.1, nrm_neg, nrm_neg] at g2
  have hsum : ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2)
      ≤ 2 * (P.eta * dotV (w.1 - w'.1) (g - g')) := by
    have : P.eta * dotV (w.1 - w'.1) (g - g') =
        (Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2) + (Fobj P g' w.1 w.2 - Fobj P g' w'.1 w'.2) := by
      unfold Fobj
      rw [dotV_comm, dotV_sub_left, dotV_sub_right, dotV_sub_right]
      ring
    rw [this]
    linarith
  have hc0 : 0 ≤ (d : ℝ) ^ (1 / 1 - 1 / P.s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcard := nrm_le_card (d := d) (le_refl (1 : ℝ)) hs1.le (w.1 - w'.1)
  have hhol := holder_one (w.1 - w'.1) (g - g')
  have ht := supAbs_nonneg (g - g')
  have hdot : P.eta * dotV (w.1 - w'.1) (g - g') ≤
      |P.eta| * ((d : ℝ) ^ (1 / 1 - 1 / P.s) * nrm P.s (w.1 - w'.1) * supAbs (g - g')) := by
    calc P.eta * dotV (w.1 - w'.1) (g - g') ≤ |P.eta * dotV (w.1 - w'.1) (g - g')| :=
          le_abs_self _
      _ = |P.eta| * |dotV (w.1 - w'.1) (g - g')| := abs_mul _ _
      _ ≤ |P.eta| * ((d : ℝ) ^ (1 / 1 - 1 / P.s) * nrm P.s (w.1 - w'.1) * supAbs (g - g')) := by
          refine mul_le_mul_of_nonneg_left (hhol.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right hcard ht
  have key : (P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2
      ≤ e * supAbs (g - g') * nrm P.s (w.1 - w'.1) := by
    have : e * supAbs (g - g') * nrm P.s (w.1 - w'.1) =
        2 * (|P.eta| * ((d : ℝ) ^ (1 / 1 - 1 / P.s) * nrm P.s (w.1 - w'.1) * supAbs (g - g'))) := by
      simp only [e]; ring
    rw [this]
    linarith
  exact real_bound (nrm_nonneg _ _) (nrm_nonneg _ _) ht (mul_pos hmu (by linarith))
    (by linarith) (by positivity) key

end NSI.XSTAR

namespace NSI

open NSI.XSTAR

variable {d : ℕ}

theorem wstar_spec (P : SP) (ha : 1 ≤ P.a) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s)
    (hs2 : P.s ≤ 2) (hmu : 0 < P.mu) (K : Set (Vec d)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : (liftK P K).Nonempty) :
    (∀ g, IsOpt P K g (wstar P K g)) ∧ (∀ g w, IsOpt P K g w → w = wstar P K g) ∧
      Continuous (wstar P K) := by
  have hopt : ∀ g, IsOpt P K g (wstar P K g) := fun g =>
    wstar_eq P K g (exists_opt P hb1 hs1 K hK hne g)
  refine ⟨hopt, ?_, ?_⟩
  · intro g w hw
    obtain ⟨h1, h2⟩ := opt_stable P hb1 hb2 hs1 hs2 hmu K hKc hw (hopt g)
    simp only [sub_self] at h1 h2
    rw [supAbs_zero_aux, mul_zero] at h1 h2
    have e1 := (nrm_eq_zero (by linarith) _).1 (le_antisymm h1 (nrm_nonneg _ _))
    have e2 := (nrm_eq_zero (by linarith) _).1 (le_antisymm h2 (nrm_nonneg _ _))
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)
  · have hcoord : ∀ (C : ℝ) (f : Vec d × Vec d → Vec d) (e : ℝ), 0 < e →
        (∀ g g', nrm e (f (wstar P K g) - f (wstar P K g')) ≤ C * supAbs (g - g')) → 0 ≤ C →
        Continuous (fun g => f (wstar P K g)) := by
      intro C f e he hb hC
      refine continuous_pi fun i => lip_cont _ C fun g g' => ?_
      have := abs_le_nrm he (f (wstar P K g) - f (wstar P K g')) i
      simp only [Pi.sub_apply] at this
      exact this.trans ((hb g g').trans (mul_le_mul_of_nonneg_left (supAbs_le_dist g g') hC))
    have c1 := hcoord _ Prod.fst P.s (by linarith)
      (fun g g' => (opt_stable P hb1 hb2 hs1 hs2 hmu K hKc (hopt g) (hopt g')).1)
      (by
        have : 0 < P.mu * (P.s - 1) := mul_pos hmu (by linarith)
        have : 0 ≤ (d : ℝ) ^ (1 / 1 - 1 / P.s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity)
    have c2 := hcoord _ Prod.snd P.b (by linarith)
      (fun g g' => (opt_stable P hb1 hb2 hs1 hs2 hmu K hKc (hopt g) (hopt g')).2)
      (by
        have : 0 < P.mu * (P.s - 1) := mul_pos hmu (by linarith)
        have : 0 < P.b - 1 := by linarith
        have : 0 ≤ (d : ℝ) ^ (1 / 1 - 1 / P.s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity)
    exact c1.prodMk c2

end NSI
end


