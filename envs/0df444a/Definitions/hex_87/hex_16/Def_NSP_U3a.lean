-- Prove2me | Definitions.hex_87.hex_16.Def_NSP_U3a
-- name    : NSP_U3a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:16:11.669108+00:00
-- url     : https://prove2.me/theorems/8716ef87-0aa3-5a45-9720-cd97f814e73a
-- title:
--   Multiplicative-weights certificate and safety of the abstract run
-- statement:
--   Support library (part 3a). Proves that the multiplicative-weights certificate gives a valid lower bound on the bundle model over the unit $\ell_a$ ball together with a near-minimizer (regret bound), that every point queried by the abstract algorithm lies in the feasible ball, and the conversion of the target accuracy into the error budget \,G R\,T^{-\rho}\log^2$.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_33.hex_77.Def_NSP_U2

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization
open Finset

namespace NSI.CERT

variable {d : ℕ}

lemma log_lb {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) : t - t ^ 2 ≤ Real.log (1 + t) := by
  rcases le_or_gt 0 t with ht | ht
  · have hpos : 0 < 1 + t := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring]
      rw [le_div_iff₀ hpos]; nlinarith [pow_nonneg ht 3]
    linarith
  · have hx0 : 0 < -t := by linarith
    have habs : |(-t)| = -t := abs_of_pos hx0
    have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [habs]; linarith) 4
    rw [habs] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    have h1x : 0 < 1 - -t := by linarith
    have hb : (-t) ^ (4 + 1) / (1 - -t) ≤ 2 * (-t) ^ 5 := by
      rw [div_le_iff₀ h1x]; norm_num; nlinarith [pow_pos hx0 5]
    have := (abs_le.mp h).1
    have ht' : 1 + t = 1 - -t := by ring
    rw [ht']
    have q1 : 0 ≤ t ^ 2 * (1 / 2 + t) := mul_nonneg (by positivity) (by linarith)
    have q2 : 0 ≤ t ^ 2 * (1 / 4 - t ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    have q3 : 0 ≤ t ^ 2 * (1 / 8 + t ^ 3) := mul_nonneg (by positivity) (by nlinarith)
    norm_num at this hb ⊢
    nlinarith

noncomputable def amf (c : Vec d) : ℕ × ℝ → ℕ → ℕ × ℝ :=
  fun p i => if p.2 < |vget c i| then (i, |vget c i|) else p

lemma argmax_inv (c : Vec d) (m : ℕ) :
    (∀ j < m, |vget c j| ≤ ((List.range m).foldl (amf c) (0, -1)).2) ∧
    ((((List.range m).foldl (amf c) (0, -1)).2 = -1 ∧ m = 0) ∨
      (((List.range m).foldl (amf c) (0, -1)).1 < m ∧
        ((List.range m).foldl (amf c) (0, -1)).2 =
          |vget c ((List.range m).foldl (amf c) (0, -1)).1|)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (amf c) (0, -1) = p at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    unfold amf
    split_ifs with hlt
    · refine ⟨fun j hj => ?_, Or.inr ⟨by simp, rfl⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (h1 j hj).trans hlt.le
      · exact le_rfl
    · push Not at hlt
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h1 j hj
        · exact hlt
      · rcases h2 with ⟨h2, _⟩ | ⟨h2, h3⟩
        · exfalso; have := abs_nonneg (vget c m); linarith
        · exact Or.inr ⟨by omega, h3⟩

lemma argmax_spec (hd : 0 < d) (c : Vec d) :
    argmaxAbs c < d ∧ ∀ j : Fin d, |c j| ≤ |vget c (argmaxAbs c)| := by
  have h := argmax_inv c d
  have e : argmaxAbs c = ((List.range d).foldl (amf c) (0, -1)).1 := rfl
  rw [e]
  rcases h with ⟨h1, ⟨_, h2⟩ | ⟨h2, h3⟩⟩
  · omega
  · refine ⟨h2, fun j => ?_⟩
    rw [← h3]
    have := h1 j j.2
    simpa [vget, j.2] using this

lemma dotV_comm (x y : Vec d) : dotV x y = dotV y x := by
  simp only [dotV]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma lmo_one (hd : 0 < d) (ex : ℝ) (c : Vec d) :
    lmo true ex c ∈ (Ba 1 : Set (Vec d)) ∧
      ∀ x ∈ (Ba 1 : Set (Vec d)), dotV c (lmo true ex c) ≤ dotV c x := by
  obtain ⟨hlt, hmax⟩ := argmax_spec hd c
  set i0 : Fin d := ⟨argmaxAbs c, hlt⟩ with hi0
  have hv : ∀ i : Fin d, lmo true ex c i = if i = i0 then (if c i < 0 then 1 else -1) else 0 := by
    intro i
    simp only [lmo, if_true, hi0, Fin.ext_iff]
  have hvg : vget c (argmaxAbs c) = c i0 := by simp [vget, hlt, hi0]
  constructor
  · show nrm 1 _ ≤ 1
    simp only [nrm, powSum, Real.rpow_one, div_one]
    rw [Finset.sum_eq_single i0]
    · rw [hv]; simp only [if_true]; split_ifs <;> simp
    · intro b _ hb; rw [hv, if_neg hb]; simp
    · simp
  · intro x hx
    have hdot : dotV c (lmo true ex c) = -|c i0| := by
      simp only [dotV]
      rw [Finset.sum_eq_single i0]
      · rw [hv]; simp only [if_true]
        split_ifs with hneg
        · rw [abs_of_neg hneg]; ring
        · push Not at hneg; rw [abs_of_nonneg hneg]; ring
      · intro b _ hb; rw [hv, if_neg hb]; simp
      · simp
    rw [hdot]
    have hh := holder_one x c
    rw [dotV_comm] at hh
    have hx1 : nrm 1 x ≤ 1 := hx
    have hs : supAbs c ≤ |c i0| := by
      have : Nonempty (Fin d) := ⟨i0⟩
      apply ciSup_le; intro j; rw [← hvg]; exact hmax j
    have hs0 := supAbs_nonneg c
    have hn0 := nrm_nonneg 1 x
    have : nrm 1 x * supAbs c ≤ |c i0| := by nlinarith
    have := (abs_le.mp hh).1
    linarith

lemma sgnR_mul (x : ℝ) : x * sgnR x = |x| := by
  unfold sgnR
  split_ifs with h1 h2
  · rw [abs_of_neg h1]; ring
  · rw [abs_of_pos h2]; ring
  · have : x = 0 := by linarith
    simp [this]

lemma abs_sgnR_rpow {ex : ℝ} (hex : 0 < ex) (x : ℝ) : |sgnR x| * |x| ^ ex = |x| ^ ex := by
  unfold sgnR
  split_ifs with h1 h2
  · simp
  · simp
  · have : x = 0 := by linarith
    simp [this, Real.zero_rpow hex.ne']

lemma lmo_gt {a : ℝ} (ha : 1 < a) (ex : ℝ) (hex : ex = 1 / (a - 1)) (c : Vec d) :
    lmo false ex c ∈ (Ba a : Set (Vec d)) ∧
      ∀ x ∈ (Ba a : Set (Vec d)), dotV c (lmo false ex c) ≤ dotV c x := by
  have hex0 : 0 < ex := by rw [hex]; apply div_pos one_pos; linarith
  have he1 : 1 < ex + 1 := by linarith
  have he0 : 0 < ex + 1 := by linarith
  have hne : a - 1 ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  have h1 : ex * (a - 1) = 1 := by rw [hex, one_div_mul_cancel hne]
  have hexa : ex * a = ex + 1 := by linear_combination h1
  have hconj : 1 / (ex + 1) + 1 / a = 1 := by
    rw [← hexa, div_add_div _ _ (mul_ne_zero hex0.ne' ha0) ha0,
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hex0.ne' ha0) ha0)]
    linear_combination (-a) * hexa
  set N := nrm (ex + 1) c with hN
  have hN0 : 0 ≤ N := nrm_nonneg _ _
  rcases hN0.eq_or_lt with hN0 | hNpos
  ·
    have hc : c = 0 := (nrm_eq_zero he0 c).mp hN0.symm
    have hl : lmo false ex c = 0 := by
      funext i; simp [lmo, hc, sgnR]
    rw [hl]
    refine ⟨?_, fun x _ => by simp [dotV, hc]⟩
    show nrm a 0 ≤ 1
    rw [nrm_zero (by linarith)]; norm_num
  · set P := powSum (ex + 1) c with hP
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    have hNP : N ^ (ex + 1) = P := by
      rw [hN, nrm, ← hP, ← Real.rpow_mul hP0]
      rw [show 1 / (ex + 1) * (ex + 1) = 1 by field_simp, Real.rpow_one]
    have hNex : 0 < N ^ ex := Real.rpow_pos_of_pos hNpos _
    have hlmo : ∀ i, lmo false ex c i = -(sgnR (c i)) * |c i| ^ ex / N ^ ex := fun i => rfl
    constructor
    · show nrm a _ ≤ 1
      have hsum : powSum a (lmo false ex c) = 1 := by
        simp only [powSum]
        have : ∀ i, |lmo false ex c i| ^ a = |c i| ^ (ex + 1) / N ^ (ex + 1) := by
          intro i
          rw [hlmo, abs_div, abs_mul, abs_neg, abs_of_pos hNex,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sgnR_rpow hex0,
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hNex.le,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hNpos.le, hexa]
        simp only [this]
        rw [← Finset.sum_div, hNP]
        have hPne : P ≠ 0 := by rw [← hNP]; exact (Real.rpow_pos_of_pos hNpos _).ne'
        exact div_self hPne
      simp only [nrm]; rw [hsum, Real.one_rpow]
    · intro x hx
      have hdot : dotV c (lmo false ex c) = -N := by
        simp only [dotV]
        have : ∀ i, c i * lmo false ex c i = -(|c i| ^ (ex + 1) / N ^ ex) := by
          intro i
          rw [hlmo, Real.rpow_add' (abs_nonneg _) he0.ne', Real.rpow_one, ← sgnR_mul (c i)]
          ring
        simp only [this, Finset.sum_neg_distrib]
        rw [← Finset.sum_div]
        change -(P / N ^ ex) = -N
        rw [← hNP, Real.rpow_add hNpos, Real.rpow_one]
        field_simp
      rw [hdot]
      have hh := holder he1 hconj c x
      have hx1 : nrm a x ≤ 1 := hx
      have hn0 := nrm_nonneg a x
      have : N * nrm a x ≤ N := by nlinarith
      have := (abs_le.mp hh).1
      linarith

lemma lmo_spec (hd : 0 < d) {a ex : ℝ} {a1 : Bool} (ha : 1 ≤ a) (ha1 : a1 = true ↔ a = 1)
    (hex : a1 = false → ex = 1 / (a - 1)) (c : Vec d) :
    lmo a1 ex c ∈ (Ba a : Set (Vec d)) ∧
      ∀ x ∈ (Ba a : Set (Vec d)), dotV c (lmo a1 ex c) ≤ dotV c x := by
  cases a1 with
  | true =>
    have : a = 1 := ha1.mp rfl
    subst this; exact lmo_one hd ex c
  | false =>
    have : a ≠ 1 := fun h => by simpa using ha1.mpr h
    exact lmo_gt (lt_of_le_of_ne ha (Ne.symm this)) ex (hex rfl) c

noncomputable def Wt (n : ℕ) (s : MWState d) : ℝ := ∑ i ∈ range n, s.w i

noncomputable def cvec (n : ℕ) (C : ℕ → Vec d × ℝ) (s : MWState d) : Vec d :=
  fun k => ∑ i ∈ range n, s.w i / Wt n s * (C i).1 k

noncomputable def xr (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex : ℝ) (s : MWState d) : Vec d :=
  lmo a1 ex (cvec n C s)

noncomputable def Dv (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex : ℝ) (s : MWState d) : ℝ :=
  ∑ i ∈ range n, s.w i / Wt n s * (C i).2 + dotV (cvec n C s) (xr n C a1 ex s)

section
variable (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ)

lemma round_w (s : MWState d) (i : ℕ) : (mwRound n C a1 ex U η s).w i =
    s.w i * (1 + η * ((cutVal C i (xr n C a1 ex s) - U) / 4)) := rfl

lemma round_xs (s : MWState d) : (mwRound n C a1 ex U η s).xs = s.xs + xr n C a1 ex s := rfl

lemma round_db (s : MWState d) :
    (mwRound n C a1 ex U η s).dbest = max s.dbest (Dv n C a1 ex s) := rfl

end

lemma dot_comb (n : ℕ) (C : ℕ → Vec d × ℝ) (lam : ℕ → ℝ) (x : Vec d) :
    ∑ i ∈ range n, lam i * (C i).2 + dotV (fun k => ∑ i ∈ range n, lam i * (C i).1 k) x =
      ∑ i ∈ range n, lam i * cutVal C i x := by
  simp only [dotV, cutVal, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma Dv_eq (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex : ℝ) (s : MWState d) :
    Dv n C a1 ex s = ∑ i ∈ range n, s.w i / Wt n s * cutVal C i (xr n C a1 ex s) :=
  dot_comb n C _ _

lemma foldl_max_le (g : ℕ → ℝ) (l : List ℕ) (init B : ℝ) :
    l.foldl (fun m i => max m (g i)) init ≤ B ↔ init ≤ B ∧ ∀ i ∈ l, g i ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma model_le_iff {n : ℕ} (hn : 1 ≤ n) (C : ℕ → Vec d × ℝ) (x : Vec d) (B : ℝ) :
    model n C x ≤ B ↔ ∀ i < n, cutVal C i x ≤ B := by
  unfold model
  rw [foldl_max_le]
  simp only [List.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h 0 (by omega), h⟩

lemma cut_le_model {n : ℕ} (C : ℕ → Vec d × ℝ) (x : Vec d) {i : ℕ} (hi : i < n) :
    cutVal C i x ≤ model n C x :=
  (model_le_iff (by omega) C x _).mp le_rfl i hi

lemma Wt_pos {n : ℕ} (hn : 1 ≤ n) {s : MWState d} (hpos : ∀ i < n, 0 < s.w i) : 0 < Wt n s :=
  Finset.sum_pos (fun i hi => hpos i (Finset.mem_range.mp hi)) ⟨0, by simp; omega⟩

lemma lam_sum {n : ℕ} {s : MWState d} (hW : 0 < Wt n s) :
    ∑ i ∈ range n, s.w i / Wt n s = 1 := by
  rw [← Finset.sum_div]; exact div_self hW.ne'

lemma dual_le {n : ℕ} (hn : 1 ≤ n) (C : ℕ → Vec d × ℝ) {a : ℝ} (a1 : Bool) (ex : ℝ)
    (hlmo : ∀ c : Vec d, ∀ x ∈ (Ba a : Set (Vec d)), dotV c (lmo a1 ex c) ≤ dotV c x)
    {s : MWState d} (hpos : ∀ i < n, 0 < s.w i) (x : Vec d) (hx : x ∈ (Ba a : Set (Vec d))) :
    Dv n C a1 ex s ≤ model n C x := by
  have hW := Wt_pos hn hpos
  calc Dv n C a1 ex s ≤ ∑ i ∈ range n, s.w i / Wt n s * (C i).2 + dotV (cvec n C s) x := by
        unfold Dv; exact (add_le_add_iff_left _).mpr (hlmo (cvec n C s) x hx)
    _ = ∑ i ∈ range n, s.w i / Wt n s * cutVal C i x := dot_comb n C _ x
    _ ≤ ∑ i ∈ range n, s.w i / Wt n s * model n C x := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (cut_le_model C x (Finset.mem_range.mp hi))
          (div_nonneg (hpos i (Finset.mem_range.mp hi)).le hW.le)
    _ = model n C x := by rw [← Finset.sum_mul, lam_sum hW, one_mul]

lemma Wt_succ (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ) (s : MWState d)
    (hW : Wt n s ≠ 0) :
    Wt n (mwRound n C a1 ex U η s) = Wt n s * (1 + η * ((Dv n C a1 ex s - U) / 4)) := by
  set x := xr n C a1 ex s
  have key : Wt n s * ∑ i ∈ range n, s.w i / Wt n s * cutVal C i x =
      ∑ i ∈ range n, s.w i * cutVal C i x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
  calc Wt n (mwRound n C a1 ex U η s)
        = ∑ i ∈ range n, (s.w i + η / 4 * (s.w i * cutVal C i x) - η / 4 * U * s.w i) := by
          simp only [Wt, round_w]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = Wt n s + η / 4 * ∑ i ∈ range n, s.w i * cutVal C i x - η / 4 * U * Wt n s := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Wt]
    _ = _ := by rw [Dv_eq, ← key]; ring

noncomputable def st (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η ell : ℝ) (r : ℕ) :
    MWState d :=
  (mwRound n C a1 ex U η)^[r] ⟨fun _ => 1, 0, ell⟩

section Iter
variable {n : ℕ} {C : ℕ → Vec d × ℝ} {a1 : Bool} {ex U η ell a : ℝ}

lemma st_succ (r : ℕ) : (st n C a1 ex U η ell (r + 1)) = mwRound n C a1 ex U η (st n C a1 ex U η ell r) :=
  Function.iterate_succ_apply' _ _ _

lemma pos_inv (hlmo : ∀ c : Vec d, lmo a1 ex c ∈ (Ba a : Set (Vec d)))
    (hcut : ∀ i < n, ∀ x ∈ (Ba a : Set (Vec d)), |cutVal C i x - U| ≤ 4)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (r : ℕ) : ∀ i < n, 0 < (st n C a1 ex U η ell r).w i := by
  induction r with
  | zero => intro i _; simp [st]
  | succ r ih =>
    intro i hi
    rw [st_succ, round_w]
    have hb := abs_le.mp (hcut i hi (xr n C a1 ex (st n C a1 ex U η ell r)) (hlmo (cvec n C (st n C a1 ex U η ell r))))
    apply mul_pos (ih i hi)
    nlinarith [mul_nonneg hη.le (by linarith [hb.1] : (0:ℝ) ≤ cutVal C i (xr n C a1 ex (st n C a1 ex U η ell r)) - U + 4)]

lemma Wt_zero : Wt n (st n C a1 ex U η ell 0) = n := by simp [Wt, st]

lemma logw_lb (hlmo : ∀ c : Vec d, lmo a1 ex c ∈ (Ba a : Set (Vec d)))
    (hcut : ∀ i < n, ∀ x ∈ (Ba a : Set (Vec d)), |cutVal C i x - U| ≤ 4)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (i : ℕ) (hi : i < n) (r : ℕ) :
    η * ∑ j ∈ range r, (cutVal C i (xr n C a1 ex (st n C a1 ex U η ell j)) - U) / 4 - η ^ 2 * r ≤
      Real.log ((st n C a1 ex U η ell r).w i) := by
  induction r with
  | zero => simp [st]
  | succ r ih =>
    rw [st_succ, round_w, Finset.sum_range_succ]
    have hb := abs_le.mp (hcut i hi (xr n C a1 ex (st n C a1 ex U η ell r)) (hlmo (cvec n C (st n C a1 ex U η ell r))))
    set m := (cutVal C i (xr n C a1 ex (st n C a1 ex U η ell r)) - U) / 4
    have hm1 : -1 ≤ m := by simp only [m]; linarith [hb.1]
    have hm2 : m ≤ 1 := by simp only [m]; linarith [hb.2]
    have hpos := pos_inv (ell := ell) hlmo hcut hη hη2 r i hi
    have ht1 : -(1 / 2) ≤ η * m := by nlinarith
    have ht2 : η * m ≤ 1 / 2 := by nlinarith
    have hl := log_lb ht1 ht2
    rw [Real.log_mul hpos.ne' (by linarith)]
    have hsq : (η * m) ^ 2 ≤ η ^ 2 := by
      have hm : m ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg η) hm
    push_cast
    nlinarith

lemma logW_ub (hn : 1 ≤ n) (hlmo : ∀ c : Vec d, lmo a1 ex c ∈ (Ba a : Set (Vec d)))
    (hcut : ∀ i < n, ∀ x ∈ (Ba a : Set (Vec d)), |cutVal C i x - U| ≤ 4)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (r : ℕ) :
    Real.log (Wt n (st n C a1 ex U η ell r)) ≤ Real.log n + η * ∑ j ∈ range r, (Dv n C a1 ex (st n C a1 ex U η ell j) - U) / 4 := by
  induction r with
  | zero => rw [Wt_zero]; simp
  | succ r ih =>
    have hW := Wt_pos hn (pos_inv (ell := ell) hlmo hcut hη hη2 r)
    have hW' := Wt_pos hn (pos_inv (ell := ell) hlmo hcut hη hη2 (r + 1))
    rw [st_succ] at hW' ⊢
    rw [Wt_succ _ _ _ _ _ _ _ hW.ne'] at hW' ⊢
    have hf : 0 < 1 + η * ((Dv n C a1 ex (st n C a1 ex U η ell r) - U) / 4) := by
      by_contra hc; push Not at hc; nlinarith
    rw [Real.log_mul hW.ne' hf.ne', Finset.sum_range_succ]
    have := Real.log_le_sub_one_of_pos hf
    nlinarith

lemma xs_eq (r : ℕ) : (st n C a1 ex U η ell r).xs = ∑ j ∈ range r, xr n C a1 ex (st n C a1 ex U η ell j) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [st_succ, round_xs, ih, Finset.sum_range_succ]

lemma db_ge (r : ℕ) : ∀ j < r, Dv n C a1 ex (st n C a1 ex U η ell j) ≤ (st n C a1 ex U η ell r).dbest := by
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    rw [st_succ, round_db]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (ih j hj).trans (le_max_left _ _)
    · exact le_max_right _ _

lemma db_le (B : ℝ) (hB : ell ≤ B) (r : ℕ) (h : ∀ j < r, Dv n C a1 ex (st n C a1 ex U η ell j) ≤ B) :
    (st n C a1 ex U η ell r).dbest ≤ B := by
  induction r with
  | zero => exact hB
  | succ r ih =>
    rw [st_succ, round_db]
    exact max_le (ih fun j hj => h j (by omega)) (h r (by omega))

end Iter

lemma nrm_sum_le {a : ℝ} (ha : 1 ≤ a) (v : ℕ → Vec d) (r : ℕ) :
    nrm a (∑ j ∈ range r, v j) ≤ ∑ j ∈ range r, nrm a (v j) := by
  induction r with
  | zero => simp [nrm_zero (by linarith : (0:ℝ) < a)]
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (nrm_add_le ha _ _).trans (by linarith)

lemma dotV_smul (g : Vec d) (c : ℝ) (v : Vec d) : dotV g (c • v) = c * dotV g v := by
  simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma dotV_sum (g : Vec d) (v : ℕ → Vec d) (r : ℕ) :
    dotV g (∑ j ∈ range r, v j) = ∑ j ∈ range r, dotV g (v j) := by
  simp only [dotV, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma cutVal_avg (C : ℕ → Vec d × ℝ) (i : ℕ) (v : ℕ → Vec d) {K : ℕ} (hK : 0 < K) :
    cutVal C i ((1 / (K : ℝ)) • ∑ j ∈ range K, v j) =
      (1 / (K : ℝ)) * ∑ j ∈ range K, cutVal C i (v j) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [cutVal, dotV_smul, dotV_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

lemma sum_aff (f : ℕ → ℝ) (U : ℝ) (K : ℕ) :
    ∑ j ∈ range K, (f j - U) / 4 = ((∑ j ∈ range K, f j) - K * U) / 4 := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

end NSI.CERT

namespace NSI

open Finset

variable {d : ℕ}

theorem cert_spec (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) (C : ℕ → Vec d × ℝ) (a ex : ℝ) (a1 : Bool)
    (ha : 1 ≤ a) (ha1 : a1 = true ↔ a = 1) (hex : a1 = false → ex = 1 / (a - 1))
    (U ell η : ℝ) (K : ℕ) (hK : 0 < K) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hcut : ∀ i < n, ∀ x ∈ (Ba a : Set (Vec d)), |cutVal C i x - U| ≤ 4) :
    (∀ x ∈ (Ba a : Set (Vec d)), (cert n C a1 ex U ell η K).1 ≤ max ell (model n C x)) ∧
    (cert n C a1 ex U ell η K).2.2 ∈ (Ba a : Set (Vec d)) ∧
    (cert n C a1 ex U ell η K).2.1 = model n C (cert n C a1 ex U ell η K).2.2 ∧
    model n C (cert n C a1 ex U ell η K).2.2 ≤
      (cert n C a1 ex U ell η K).1 + 4 * (Real.log n / (η * K) + η) := by
  have hlmo := fun c : Vec d => CERT.lmo_spec hd ha ha1 hex c
  have hBa : ∀ c : Vec d, lmo a1 ex c ∈ (Ba a : Set (Vec d)) := fun c => (hlmo c).1
  have hdual : ∀ c : Vec d, ∀ x ∈ (Ba a : Set (Vec d)), dotV c (lmo a1 ex c) ≤ dotV c x :=
    fun c => (hlmo c).2
  have hpos := fun j => CERT.pos_inv (ell := ell) hBa hcut hη hη2 j
  have hcert : cert n C a1 ex U ell η K =
      ((CERT.st n C a1 ex U η ell K).dbest,
        model n C ((1 / (K : ℝ)) • ∑ j ∈ range K, CERT.xr n C a1 ex (CERT.st n C a1 ex U η ell j)),
        (1 / (K : ℝ)) • ∑ j ∈ range K, CERT.xr n C a1 ex (CERT.st n C a1 ex U η ell j)) := by
    rw [← CERT.xs_eq]; rfl
  rw [hcert]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro x hx
    apply CERT.db_le _ (le_max_left _ _) K
    intro j _
    exact (CERT.dual_le hn C a1 ex hdual (hpos j) x hx).trans (le_max_right _ _)
  · show nrm a _ ≤ 1
    rw [nrm_smul (by linarith), abs_of_pos (by positivity)]
    have h1 := CERT.nrm_sum_le ha (fun j => CERT.xr n C a1 ex (CERT.st n C a1 ex U η ell j)) K
    have h2 : ∑ j ∈ range K, nrm a (CERT.xr n C a1 ex (CERT.st n C a1 ex U η ell j)) ≤ K := by
      calc _ ≤ ∑ j ∈ range K, (1 : ℝ) := Finset.sum_le_sum fun j _ => hBa _
        _ = K := by simp
    rw [one_div, inv_mul_le_iff₀ hK', mul_one]
    exact h1.trans h2
  · rw [CERT.model_le_iff hn]
    intro i hi
    rw [CERT.cutVal_avg C i _ hK]
    set Scv := ∑ j ∈ range K, cutVal C i (CERT.xr n C a1 ex (CERT.st n C a1 ex U η ell j))
    set SD := ∑ j ∈ range K, CERT.Dv n C a1 ex (CERT.st n C a1 ex U η ell j)
    set db := (CERT.st n C a1 ex U η ell K).dbest
    have hlb := CERT.logw_lb (ell := ell) hBa hcut hη hη2 i hi K
    have hub := CERT.logW_ub (ell := ell) hn hBa hcut hη hη2 K
    rw [CERT.sum_aff] at hlb hub
    have hwW : (CERT.st n C a1 ex U η ell K).w i ≤ CERT.Wt n (CERT.st n C a1 ex U η ell K) :=
      Finset.single_le_sum (f := fun j => (CERT.st n C a1 ex U η ell K).w j)
        (fun j hj => (hpos K j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hi)
    have hlog := Real.log_le_log (hpos K i hi) hwW
    have hSD : SD ≤ K * db := by
      calc SD ≤ ∑ j ∈ range K, db :=
            Finset.sum_le_sum fun j hj => CERT.db_ge K j (Finset.mem_range.mp hj)
        _ = K * db := by simp
    have key : η * Scv ≤ 4 * Real.log n + η * (K * db) + 4 * η ^ 2 * K := by
      nlinarith
    calc 1 / (K : ℝ) * Scv = (η * Scv) / (η * K) := by field_simp
      _ ≤ (4 * Real.log n + η * (K * db) + 4 * η ^ 2 * K) / (η * K) :=
          div_le_div_of_nonneg_right key (by positivity)
      _ = db + 4 * (Real.log n / (η * K) + η) := by field_simp; ring

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PARAM

variable {d : ℕ}

lemma L_ge_one (c : Consts) (d T : ℕ) (δ : ℝ) : 1 ≤ (mkNat c d T δ).L := by
  show 1 ≤ ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
  rw [Nat.one_le_ceil_iff]
  apply Real.log_pos
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

lemma L_le (c : Consts) (d T : ℕ) (δ : ℝ) :
    ((mkNat c d T δ).L : ℝ) ≤ Real.log (2 * (d : ℝ) + 2) + 1 := by
  show ((⌈Real.log (2 * (d : ℝ) + 2)⌉₊ : ℕ) : ℝ) ≤ _
  have h0 : 0 ≤ Real.log (2 * (d : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  exact (Nat.ceil_lt_add_one h0).le

lemma D0_ge (c : Consts) (hc : c.WF) : 2 ≤ c.D0 := by
  have h1 := hc.D0
  have h2 := hc.qr2
  have h3 : (0 : ℝ) ≤ c.D0 := Nat.cast_nonneg _
  have : (2 : ℝ) ≤ c.D0 := by nlinarith
  exact_mod_cast this

lemma D_eq (c : Consts) (d T : ℕ) (δ : ℝ) :
    (mkNat c d T δ).D = c.D0 * T * (mkNat c d T δ).L := rfl

lemma T_le_D (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) : T ≤ (mkNat c d T δ).D := by
  rw [D_eq]
  have h1 := D0_ge c hc
  have h2 := L_ge_one c d T δ
  calc T = 1 * T * 1 := by ring
    _ ≤ c.D0 * T * (mkNat c d T δ).L := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h2

lemma D_pos (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) (hT : 2 ≤ T) :
    (0 : ℝ) < (mkNat c d T δ).D := by
  have := T_le_D c hc d T δ
  exact_mod_cast (show 0 < (mkNat c d T δ).D by omega)

lemma a_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.a = ((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D := rfl

lemma b_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.b = ((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D := rfl

lemma a_ge_one (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    1 ≤ (mkAP c d T G R δ).sp.a := by
  rw [a_eq]
  have hD := D_pos c hc d T δ hT
  rw [le_div_iff₀ hD, one_mul]
  show ((mkNat c d T δ).D : ℝ) ≤ ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ)
  have : (mkNat c d T δ).D ≤ ⌊c.pr * (mkNat c d T δ).D⌋₊ := by
    apply Nat.le_floor
    have := hc.pr1
    nlinarith
  exact_mod_cast this

lemma a_le_pr (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).sp.a ≤ c.pr := by
  rw [a_eq]
  have hD := D_pos c hc d T δ hT
  rw [div_le_iff₀ hD]
  show ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) ≤ c.pr * (mkNat c d T δ).D
  apply Nat.floor_le
  have := hc.pr1
  positivity

lemma b_two (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) (h : c.q2 = true) :
    (mkAP c d T G R δ).sp.b = 2 := by
  rw [b_eq]
  have hD := D_pos c hc d T δ hT
  show (((if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊ : ℕ)) : ℝ) / _ = 2
  rw [if_pos h]; push_cast
  field_simp

lemma b_nb (c : Consts) (d T : ℕ) (δ : ℝ) (h : c.q2 = false) :
    (mkNat c d T δ).nb = ⌊c.qr * (mkNat c d T δ).D⌋₊ := by
  show (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊) = _
  rw [if_neg (by simp [h])]

lemma b_ge_one (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    1 ≤ (mkAP c d T G R δ).sp.b := by
  cases h : c.q2
  · rw [b_eq, b_nb c d T δ h]
    have hD := D_pos c hc d T δ hT
    rw [le_div_iff₀ hD, one_mul]
    have : (mkNat c d T δ).D ≤ ⌊c.qr * (mkNat c d T δ).D⌋₊ := by
      apply Nat.le_floor
      have := hc.qr1
      nlinarith
    exact_mod_cast this
  · rw [b_two c hc d T G R δ hT h]; norm_num

lemma b_le_qr (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) (h : c.q2 = false) :
    (mkAP c d T G R δ).sp.b ≤ c.qr := by
  rw [b_eq, b_nb c d T δ h]
  have hD := D_pos c hc d T δ hT
  rw [div_le_iff₀ hD]
  apply Nat.floor_le
  have := hc.qr1
  positivity

lemma qr_sub_b (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) (h : c.q2 = false) :
    c.qr - (mkAP c d T G R δ).sp.b ≤ 1 / (mkNat c d T δ).D := by
  rw [b_eq, b_nb c d T δ h]
  have hD := D_pos c hc d T δ hT
  have h1 := Nat.lt_floor_add_one (c.qr * (mkNat c d T δ).D)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]
  linarith

lemma inv_gap (b qr D : ℝ) (hb : 1 ≤ b) (hbq : b ≤ qr) (hD : 0 < D) (h : qr - b ≤ 1 / D) :
    1 / b - 1 / qr ≤ 1 / D := by
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < qr := by linarith
  rw [div_sub_div _ _ hb0.ne' hq0.ne', div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ 1 / D := by positivity
  have h2 : 1 ≤ b * qr := by nlinarith
  have h3 : 1 / D * 1 ≤ 1 / D * (b * qr) := mul_le_mul_of_nonneg_left h2 h0
  linarith

lemma T_rpow_inv_D (T D : ℕ) (hTD : T ≤ D) (hD : 0 < D) : (T : ℝ) ^ (1 / (D : ℝ)) ≤ 2 := by
  have h1 : T ≤ 2 ^ D := le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) hTD)
  have h2 : (T : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast h1
  calc (T : ℝ) ^ (1 / (D : ℝ)) ≤ ((2 : ℝ) ^ D) ^ (1 / (D : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by positivity)
    _ = 2 := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) hD.ne'

lemma E_bound (T a b D r : ℝ) (hT : 2 ≤ T) (hTD : T ^ (1 / D) ≤ 2)
    (hexp : -(1 / a) + 1 / b + -(1 / 2) ≤ -r + 1 / D) :
    T ^ (-(1 / a)) * T ^ (1 / b) * T ^ (-(1 / 2 : ℝ)) ≤ 2 * T ^ (-r) := by
  have hT0 : 0 < T := by linarith
  rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
  calc T ^ (-(1 / a) + 1 / b + -(1 / 2)) ≤ T ^ (-r + 1 / D) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    _ = T ^ (-r) * T ^ (1 / D) := Real.rpow_add hT0 _ _
    _ ≤ T ^ (-r) * 2 := by gcongr
    _ = 2 * T ^ (-r) := mul_comm _ _

lemma Psi_bound (L x l b : ℝ) (hL1 : 1 ≤ L) (hLl : L ≤ l) (hx1 : 1 ≤ x) (hxl : x ≤ l)
    (hb : 1 ≤ b) : 0 ≤ 1 + Real.sqrt L * x ^ (1 - 1 / b) ∧
      1 + Real.sqrt L * x ^ (1 - 1 / b) ≤ 2 * l ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hp : x ^ (1 - 1 / b) ≤ x := by
    calc x ^ (1 - 1 / b) ≤ x ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          have : 0 ≤ 1 / b := by positivity
          linarith
      _ = x := Real.rpow_one x
  have hs : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have h0 : 0 ≤ x ^ (1 - 1 / b) := Real.rpow_nonneg hx0 _
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  refine ⟨by positivity, ?_⟩
  have : Real.sqrt L * x ^ (1 - 1 / b) ≤ l * l :=
    mul_le_mul (hs.trans hLl) (hp.trans hxl) h0 (by linarith)
  nlinarith

lemma log_2T (T : ℝ) (hT : 2 ≤ T) : 1 ≤ Real.log (2 * T) ∧ Real.log (2 * T) ≤ 1 + Real.log (2 + T) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  · have h1 : Real.log (2 * T) ≤ Real.log (2 * (2 + T)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (x := 2) (y := 2 + T) (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith

lemma final_comb (cE E Ψ T r l : ℝ) (hcE : 1 ≤ cE) (hE : E ≤ 2 * T ^ (-r))
    (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ 2 * l ^ 2) (hl : 1 ≤ l) (hT : 2 ≤ T) (hr : r ≤ 1) :
    cE * E * Ψ + 2 / T ≤ (4 * cE + 2) * T ^ (-r) * l ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hTr : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT0.le _
  have h1 : cE * E * Ψ ≤ cE * (2 * T ^ (-r)) * (2 * l ^ 2) := by gcongr
  have h2 : 2 / T ≤ 2 * T ^ (-r) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    gcongr
    all_goals linarith
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have h3 : T ^ (-r) ≤ T ^ (-r) * l ^ 2 := le_mul_of_one_le_right hTr hl2
  nlinarith

lemma eps_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).eps = c.cE * ((T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a)) *
      (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
      (1 + Real.sqrt ((mkNat c d T δ).L : ℝ) *
        Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)) := rfl

lemma recip_p (p q : ℝ≥0∞) (c : Consts) (hf : c.Fits p q) : recip p = 1 / c.pr := by
  unfold recip; rw [ENNReal.toReal_inv, hf.1, one_div]

lemma recip_q (p q : ℝ≥0∞) (c : Consts) (hf : c.Fits p q) (h : c.q2 = false) :
    recip q = 1 / c.qr := by
  have h2 := hf.2.2
  rw [h] at h2
  have hq : q < 2 := not_le.1 (fun hh => by simpa using h2.2 hh)
  unfold recip
  rw [ENNReal.toReal_inv, hf.2.1, min_eq_left hq.le, one_div]

lemma rate_le (p q : ℝ≥0∞) (c : Consts) (hf : c.Fits p q) :
    rate p q ≤ 1 / c.pr ∧ rate p q ≤ 1 / c.pr - (recip q - 1 / 2) := by
  unfold rate
  rw [recip_p p q c hf]
  constructor
  · linarith [le_max_right (recip q - 1 / 2) 0]
  · linarith [le_max_left (recip q - 1 / 2) 0]

lemma exp_bound (p q : ℝ≥0∞) (c : Consts) (hc : c.WF) (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ)
    (hT : 2 ≤ T) :
    -(1 / (mkAP c d T G R δ).sp.a) + 1 / (mkAP c d T G R δ).sp.b + -(1 / 2) ≤
      -rate p q + 1 / ((mkNat c d T δ).D : ℝ) := by
  obtain ⟨hr2, hr1⟩ := rate_le p q c hf
  have ha1 := a_ge_one c hc d T G R δ hT
  have ha : 1 / c.pr ≤ 1 / (mkAP c d T G R δ).sp.a :=
    one_div_le_one_div_of_le (by linarith) (a_le_pr c hc d T G R δ hT)
  have hD := D_pos c hc d T δ hT
  have hD0 : 0 ≤ 1 / ((mkNat c d T δ).D : ℝ) := by positivity
  cases h : c.q2
  · have hg := inv_gap _ _ _ (b_ge_one c hc d T G R δ hT) (b_le_qr c hc d T G R δ hT h) hD
      (qr_sub_b c hc d T G R δ hT h)
    rw [recip_q p q c hf h] at hr1
    linarith
  · rw [b_two c hc d T G R δ hT h]
    linarith

lemma logFactor_ge (d T : ℕ) (hT : 2 ≤ T) :
    Real.log (2 * (d : ℝ) + 2) + 1 ≤ logFactor d T ∧ 1 + Real.log (2 + (T : ℝ)) ≤ logFactor d T ∧
      1 ≤ logFactor d T := by
  have h1 : 0 ≤ Real.log (2 * (d : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : 0 ≤ Real.log (2 + (T : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  unfold logFactor
  refine ⟨by linarith, by linarith, by linarith⟩

lemma nrm_clampA {a : ℝ} (ha : 0 < a) (z : Vec d) : nrm a (clampA a z) ≤ 1 := by
  unfold clampA
  split_ifs with h
  · exact h
  · push Not at h
    have hN : 0 < nrm a z := by linarith
    rw [nrm_smul ha, abs_of_pos (by positivity), one_div, inv_mul_cancel₀ hN.ne']

lemma startPhase_n (s : AState d) : (startPhase s).n = s.n := by
  unfold startPhase; split <;> rfl

lemma startPhase_hist (s : AState d) : (startPhase s).hist = s.hist := by
  unfold startPhase; split <;> rfl

lemma startPhase_best (s : AState d) : (startPhase s).best = s.best := by
  unfold startPhase; split <;> rfl

lemma step_cases (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) :
    ((astep P O ω s).n = s.n ∧ (astep P O ω s).hist = s.hist ∧ (astep P O ω s).best = s.best) ∨
    (¬ P.T ≤ s.n ∧ ∃ z0 : Vec d, ∃ ans : Answer d, (astep P O ω s).n = s.n + 1 ∧
      (astep P O ω s).hist = s.hist ++ [⟨P.R • clampA P.sp.a z0, ans⟩] ∧
      ((astep P O ω s).best = s.best ∨ (astep P O ω s).best = clampA P.sp.a z0)) := by
  unfold astep
  by_cases h1 : s.done
  · rw [if_pos h1]; exact Or.inl ⟨rfl, rfl, rfl⟩
  rw [if_neg h1]
  by_cases h2 : s.inPh = false ∧ s.upper - s.lower ≤ P.eps
  · rw [if_pos h2]; exact Or.inl ⟨rfl, rfl, rfl⟩
  rw [if_neg h2]
  generalize hs1 : startPhase s = s1
  have en : s1.n = s.n := hs1 ▸ startPhase_n s
  have eh : s1.hist = s.hist := hs1 ▸ startPhase_hist s
  have eb : s1.best = s.best := hs1 ▸ startPhase_best s
  extract_lets s1' cr
  split_ifs with h3 h4
  · exact Or.inl ⟨en, eh, eb⟩
  · exact Or.inl ⟨en, eh, eb⟩
  · split
    · exact Or.inl ⟨en, eh, eb⟩
    · rename_i z0 _
      extract_lets z ans fz gz
      change ¬P.T ≤ s1.n at h4
      refine Or.inr ⟨by rwa [en] at h4, z0, ans, ?_, ?_, ?_⟩
      · exact congrArg (· + 1) en
      · exact congrArg (· ++ [⟨P.R • clampA P.sp.a z0, ans⟩]) eh
      · show (if fz < s1.upper then z else s1.best) = _ ∨ _
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl eb

def Inv (P : AP) (s : AState d) : Prop :=
  s.hist.length = s.n ∧ 1 ≤ s.n ∧ s.n ≤ P.T ∧
    (∀ o ∈ s.hist, ∃ z : Vec d, nrm P.sp.a z ≤ 1 ∧ o.point = P.R • z) ∧ nrm P.sp.a s.best ≤ 1

lemma inv_init (P : AP) (O : Oracle d) (ha : 0 < P.sp.a) (hT : 1 ≤ P.T) : Inv P (aInit P O) := by
  refine ⟨rfl, le_rfl, hT, ?_, ?_⟩
  · intro o ho
    simp only [aInit, List.mem_singleton] at ho
    subst ho
    exact ⟨0, by rw [nrm_zero ha]; exact zero_le_one, by simp⟩
  · show nrm P.sp.a 0 ≤ 1
    rw [nrm_zero ha]; exact zero_le_one

lemma inv_step (P : AP) (O : Oracle d) (ω : Tape) (ha : 0 < P.sp.a) (s : AState d)
    (hs : Inv P s) : Inv P (astep P O ω s) := by
  obtain ⟨hl, h1, hT, hh, hb⟩ := hs
  rcases step_cases P O ω s with ⟨en, eh, eb⟩ | ⟨hnT, z0, ans, en, eh, eb⟩
  · unfold Inv; rw [en, eh, eb]; exact ⟨hl, h1, hT, hh, hb⟩
  · unfold Inv; rw [en, eh]
    refine ⟨by simp [hl], by omega, by omega, ?_, ?_⟩
    · intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · exact hh o ho
      · simp only [List.mem_singleton] at ho
        subst ho
        exact ⟨_, nrm_clampA ha z0, rfl⟩
    · rcases eb with eb | eb <;> rw [eb]
      · exact hb
      · exact nrm_clampA ha z0

lemma inv_run (P : AP) (O : Oracle d) (ω : Tape) (ha : 0 < P.sp.a) (hT : 1 ≤ P.T) (k : ℕ) :
    Inv P (aRun P O ω k) := by
  induction k with
  | zero => exact inv_init P O ha hT
  | succ k ih =>
    unfold aRun at ih ⊢
    rw [Function.iterate_succ_apply']
    exact inv_step P O ω ha _ ih

lemma ofReal_a_le (p q : ℝ≥0∞) (c : Consts) (hc : c.WF) (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ)
    (hT : 2 ≤ T) : ENNReal.ofReal (mkAP c d T G R δ).sp.a ≤ p := by
  apply ENNReal.ofReal_le_of_le_toReal
  rw [← hf.1]
  exact a_le_pr c hc d T G R δ hT

lemma mem_ball_of (p : ℝ≥0∞) {a : ℝ} (ha : 1 ≤ a) (hap : ENNReal.ofReal a ≤ p) {R : ℝ}
    (hR : 0 < R) (z : Vec d) (hz : nrm a z ≤ 1) : R • z ∈ ball p R := by
  show lpNorm p (R • z) ≤ R
  calc lpNorm p (R • z) ≤ nrm a (R • z) := lpNorm_le_nrm p ha hap _
    _ = |R| * nrm a z := nrm_smul (by linarith) R z
    _ ≤ R * 1 := by rw [abs_of_pos hR]; gcongr
    _ = R := mul_one R

end NSI.PARAM

namespace NSI

open NSI.PARAM in
theorem safe_spec (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF) (hf : c.Fits p q)
    (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) (hG : 0 < G) (hR : 0 < R) (hδ : 0 < δ)
    (hδ1 : δ < 1) (O : Oracle d) (ω : Tape) :
    (aFinal c d T G R δ O ω).hist.length ≤ T ∧
    (∀ o ∈ (aFinal c d T G R δ O ω).hist, o.point ∈ ball p R) ∧
    R • (aFinal c d T G R δ O ω).best ∈ ball p R := by
  have ha := a_ge_one c hc d T G R δ hT
  have hap := ofReal_a_le p q c hc hf d T G R δ hT
  obtain ⟨hl, -, hTn, hh, hb⟩ := inv_run (mkAP c d T G R δ) O ω (by linarith)
    (show 1 ≤ T by omega) (mkAP c d T G R δ).maxit
  refine ⟨?_, ?_, ?_⟩
  · unfold aFinal; rw [hl]; exact hTn
  · intro o ho
    obtain ⟨z, hz, hoz⟩ := hh o ho
    rw [hoz]
    exact mem_ball_of p ha hap hR z hz
  · exact mem_ball_of p ha hap hR _ hb

open NSI.PARAM in
theorem err_budget (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF) (hf : c.Fits p q) :
    ∃ B1 : ℝ, 0 < B1 ∧ ∀ d T : ℕ, 0 < d → 2 ≤ T → ∀ G R δ : ℝ, 0 < G → 0 < R → 0 < δ → δ < 1 →
      (mkAP c d T G R δ).eps + 2 / T ≤ B1 * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2 := by
  refine ⟨4 * c.cE + 2, by linarith [hc.cE], ?_⟩
  intro d T _ hT G R δ _ _ _ _
  rw [eps_eq]
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hl1, hl2, hl3⟩ := logFactor_ge d T hT
  obtain ⟨hx1, hx2⟩ := log_2T (T : ℝ) hT2
  have hLl := L_le c d T δ
  have hL1 : (1 : ℝ) ≤ (mkNat c d T δ).L := by exact_mod_cast L_ge_one c d T δ
  obtain ⟨hΨ0, hΨ⟩ := Psi_bound _ _ (logFactor d T) _ hL1 (by linarith) hx1 (by linarith)
    (b_ge_one c hc d T G R δ hT)
  have hE := E_bound (T : ℝ) _ _ _ (rate p q) hT2
    (T_rpow_inv_D T _ (T_le_D c hc d T δ) (by have := T_le_D c hc d T δ; omega))
    (exp_bound p q c hc hf d T G R δ hT)
  have hr : rate p q ≤ 1 := by
    have h1 := (rate_le p q c hf).1
    have h2 : 1 / c.pr ≤ 1 := by rw [div_le_one (by linarith [hc.pr1])]; exact hc.pr1
    linarith
  exact final_comb _ _ _ _ _ _ hc.cE hE hΨ0 hΨ hl3 hT2 hr

end NSI
end


