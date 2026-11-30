-- Prove2me | Definitions.hex_30.hex_05.Def_NSP_U5
-- name    : NSP_U5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:27:37.457601+00:00
-- url     : https://prove2.me/theorems/300554b7-f959-52d5-a1ff-8d2daeb577c8
-- title:
--   Deterministic bundle-phase analysis on the good event
-- statement:
--   Support library (part 5). Proves that on the good event the abstract bundle method with Monte Carlo Gaussian centers terminates with a point whose normalized objective value is within $\varepsilon + 2/T$ of the minimum over the feasible ball, by a phase-by-phase movement charging argument using Theorem 9.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_87.hex_16.Def_NSP_U3a
import Definitions.hex_58.hex_07.Def_NSP_U3b

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PHASE

variable {d : ℕ}

lemma foldl_max_le {g : ℕ → ℝ} {v m0 : ℝ} (n : ℕ) (hm : m0 ≤ v) (hg : ∀ i < n, g i ≤ v) :
    (List.range n).foldl (fun m i => max m (g i)) m0 ≤ v := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact max_le (ih fun i hi => hg i (by omega)) (hg n (by omega))

lemma le_foldl_max {g : ℕ → ℝ} {m0 : ℝ} (n : ℕ) :
    m0 ≤ (List.range n).foldl (fun m i => max m (g i)) m0 ∧
    ∀ i < n, g i ≤ (List.range n).foldl (fun m i => max m (g i)) m0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨le_trans ih.1 (le_max_left _ _), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_trans (ih.2 i h) (le_max_left _ _)
    · subst h; exact le_max_right _ _

lemma model_le {n : ℕ} (hn : 1 ≤ n) {C : ℕ → Vec d × ℝ} {x : Vec d} {v : ℝ}
    (h : ∀ i < n, cutVal C i x ≤ v) : model n C x ≤ v :=
  foldl_max_le n (h 0 hn) h

lemma le_model {n : ℕ} {C : ℕ → Vec d × ℝ} {x : Vec d} {i : ℕ} (hi : i < n) :
    cutVal C i x ≤ model n C x :=
  (le_foldl_max (g := fun i => cutVal C i x) (m0 := cutVal C 0 x) n).2 i hi

lemma dotV_sub (g x y : Vec d) : dotV g (x - y) = dotV g x - dotV g y := by
  unfold dotV; rw [← Finset.sum_sub_distrib]; congr 1; ext i; simp [mul_sub]

lemma dotV_add (g x y : Vec d) : dotV g (x + y) = dotV g x + dotV g y := by
  unfold dotV; rw [← Finset.sum_add_distrib]; congr 1; ext i; simp [mul_add]

lemma dotV_smul (g x : Vec d) (c : ℝ) : dotV g (c • x) = c * dotV g x := by
  unfold dotV; rw [Finset.mul_sum]; congr 1; ext i; simp; ring

lemma dotV_zero (g : Vec d) : dotV g 0 = 0 := by
  unfold dotV; simp

lemma cutVal_sub (C : ℕ → Vec d × ℝ) (i : ℕ) (x y : Vec d) :
    cutVal C i x - cutVal C i y = dotV (C i).1 (x - y) := by
  unfold cutVal; rw [dotV_sub]; ring

lemma levelK_anti (P : SP) (C : ℕ → Vec d × ℝ) (h : ℝ) {j j' : ℕ} (hj : j ≤ j') :
    levelK P j' C h ⊆ levelK P j C h :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i (by omega)⟩

lemma levelK_congr (P : SP) {C C' : ℕ → Vec d × ℝ} (h : ℝ) {j : ℕ}
    (hC : ∀ i < j, C i = C' i) : levelK P j C h = levelK P j C' h := by
  ext x; simp only [levelK, Set.mem_ofPred_eq, cutVal]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [← hC i hi]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [hC i hi]; exact h2 i hi⟩

lemma levelK_sub_Ba (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    levelK P n C h ⊆ (Ba P.a : Set (Vec d)) := fun _ hx => hx.1

def QryH (P : AP) (O : Oracle d) (F : Vec d → ℝ) : Prop :=
  ∀ z ∈ (Ba P.sp.a : Set (Vec d)), ∀ hh : History d,
    (O hh (P.R • z)).val / (P.G * P.R) = F z ∧
    (∀ k, |((1 / P.G) • (O hh (P.R • z)).grad) k| ≤ 1) ∧
    (∀ w, |dotV ((1 / P.G) • (O hh (P.R • z)).grad) w| ≤ nrm P.sp.b w) ∧
    ∀ x ∈ (Ba P.sp.a : Set (Vec d)),
      F z + dotV ((1 / P.G) • (O hh (P.R • z)).grad) (x - z) ≤ F x

def CertH (P : AP) : Prop :=
  ∀ (n : ℕ) (C : ℕ → Vec d × ℝ) (U ell : ℝ), 1 ≤ n →
    (∀ i < n, ∀ x ∈ (Ba P.sp.a : Set (Vec d)), |cutVal C i x - U| ≤ 4) →
    (∀ x ∈ (Ba P.sp.a : Set (Vec d)),
      (cert n C P.a1 P.exA U ell P.etaMW P.K1).1 ≤ max ell (model n C x)) ∧
    (cert n C P.a1 P.exA U ell P.etaMW P.K1).2.2 ∈ (Ba P.sp.a : Set (Vec d)) ∧
    (n ≤ P.T → model n C (cert n C P.a1 P.exA U ell P.etaMW P.K1).2.2 ≤
      (cert n C P.a1 P.exA U ell P.etaMW P.K1).1 + 1 / (64 * (P.T : ℝ)))

def CenterH (P : AP) : Prop :=
  ∀ (n : ℕ) (C : ℕ → Vec d × ℝ) (l0 Γ : ℝ) (y : Vec d) (blk : ℕ → Vec d),
    1 ≤ n → n ≤ P.T → (∀ i < n, ∀ k, |(C i).1 k| ≤ 1) →
    (∀ i < n, ∀ w, |dotV (C i).1 w| ≤ nrm P.sp.b w) →
    y ∈ (Ba P.sp.a : Set (Vec d)) → (∀ i < n, cutVal C i y ≤ l0 + 9 * Γ / 64) →
    P.eps < Γ → Γ ≤ 1 → GoodCenter P ⟨n, C, l0 + Γ / 4, Γ, y⟩ blk →
    ∃ z, centerA P.sp n C (l0 + Γ / 4) Γ y P.Ns P.theta blk = some z ∧
      clampA P.sp.a z = z ∧ z ∈ levelK P.sp n C (l0 + Γ / 4) ∧
      nrm P.sp.b (z - cK P.sp (levelK P.sp n C (l0 + Γ / 4))) ≤ P.eps / 32

def MovH (P : AP) (Bmov : ℝ) : Prop :=
  ∀ (C : ℕ → Vec d × ℝ) (h : ℝ) (j : ℕ → ℕ), Monotone j →
    (∀ t ≤ P.T, (levelK P.sp (j t) C h).Nonempty) →
    ∑ t ∈ Finset.range P.T, nrm P.sp.b (cK P.sp (levelK P.sp (j (t + 1)) C h) -
      cK P.sp (levelK P.sp (j t) C h)) ≤ Bmov

structure Hyp (P : AP) (O : Oracle d) (F : Vec d → ℝ) (Bmov : ℝ) : Prop where
  ha : 1 ≤ P.sp.a
  hab : P.sp.a ≤ P.sp.b
  T2 : 2 ≤ P.T
  eps_pos : 0 < P.eps
  Bmov_nn : 0 ≤ Bmov
  Bmov_le : Bmov ≤ P.eps * P.T / 256
  ph_le : ∀ k : ℕ, P.eps * (8 / 7 : ℝ) ^ k < 1 → (k : ℝ) ≤ 8 * Real.log P.T
  eps_T : 1 / (P.T : ℝ) ≤ P.eps
  arith : 2 + 8 * Real.log P.T < 13 * (P.T : ℝ) / 14
  maxit : (P.T : ℝ) + 8 * Real.log P.T < P.maxit
  lip : ∀ x y, |F x - F y| ≤ nrm P.sp.b (x - y)
  qry : QryH P O F
  cert : CertH (d := d) P
  center : CenterH (d := d) P
  mov : MovH (d := d) P Bmov

end NSI.PHASE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PHASE

variable {d : ℕ}

def CutsOK (P : AP) (F : Vec d → ℝ) (n : ℕ) (C : ℕ → Vec d × ℝ) (Z : ℕ → Vec d) : Prop :=
  ∀ i < n, Z i ∈ (Ba P.sp.a : Set (Vec d)) ∧ (∀ k, |(C i).1 k| ≤ 1) ∧
    (∀ w, |dotV (C i).1 w| ≤ nrm P.sp.b w) ∧ cutVal C i (Z i) = F (Z i) ∧
    ∀ x ∈ (Ba P.sp.a : Set (Vec d)), cutVal C i x ≤ F x

structure Base (P : AP) (F : Vec d → ℝ) (s : AState d) (Z : ℕ → Vec d) : Prop where
  n1 : 1 ≤ s.n
  nT : s.n ≤ P.T
  cuts : CutsOK P F s.n s.C Z
  low : ∀ x ∈ (Ba P.sp.a : Set (Vec d)), s.lower ≤ F x
  best : s.best ∈ (Ba P.sp.a : Set (Vec d))
  up : s.upper = F s.best

structure InPh (P : AP) (F : Vec d → ℝ) (M : ℝ) (s : AState d) (Z : ℕ → Vec d)
    (ph n0 : ℕ) : Prop where
  lo : s.lower = s.l0
  up : s.upper ≤ s.l0 + s.gap
  eps : P.eps < s.gap
  pw : s.gap * (8 / 7 : ℝ) ^ (ph - 1) ≤ 1
  ph1 : 1 ≤ ph
  n0n : n0 ≤ s.n
  cnt1 : ((s.n : ℝ) - n0 - 1) * s.gap ≤ M
  cnt2 : ((n0 : ℝ) - ph) * s.gap ≤ 7 * M
  ctr : ∀ j, n0 ≤ j → j < s.n → Z j ∈ levelK P.sp j s.C (s.l0 + s.gap / 4) ∧
    nrm P.sp.b (Z j - cK P.sp (levelK P.sp j s.C (s.l0 + s.gap / 4))) ≤ P.eps / 32 ∧
    s.l0 + 3 * s.gap / 4 < F (Z j)

structure OutPh (P : AP) (M : ℝ) (s : AState d) (ph : ℕ) : Prop where
  pw : (s.upper - s.lower) * (8 / 7 : ℝ) ^ ph ≤ 1
  ph0 : ph = 0 ∨ P.eps * (8 / 7 : ℝ) ^ (ph - 1) < 1
  cnt : ((s.n : ℝ) - 1 - ph) * (s.upper - s.lower) ≤ 7 * M

def Inv (P : AP) (F : Vec d → ℝ) (M : ℝ) (k : ℕ) (s : AState d) : Prop :=
  ∃ Z : ℕ → Vec d, ∃ ph : ℕ, Base P F s Z ∧ (s.done = true → s.upper - s.lower ≤ P.eps) ∧
    (s.done = false → s.inPh = true → ∃ n0, InPh P F M s Z ph n0 ∧ k + 2 ≤ s.n + ph) ∧
    (s.done = false → s.inPh = false → OutPh P M s ph ∧ k + 1 ≤ s.n + ph)

section
variable {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ}

lemma hb1 (H : Hyp P O F Bmov) : 1 ≤ P.sp.b := le_trans H.ha H.hab

lemma nb_le (H : Hyp P O F Bmov) {x : Vec d} (hx : x ∈ (Ba P.sp.a : Set (Vec d))) :
    nrm P.sp.b x ≤ 1 :=
  le_trans (nrm_anti H.ha H.hab x) hx

lemma nrm_sub_comm' (e : ℝ) (x y : Vec d) : nrm e (x - y) = nrm e (y - x) := by
  rw [← neg_sub, nrm_neg]

lemma nb_sub_le (H : Hyp P O F Bmov) {x y : Vec d} (hx : x ∈ (Ba P.sp.a : Set (Vec d)))
    (hy : y ∈ (Ba P.sp.a : Set (Vec d))) : nrm P.sp.b (x - y) ≤ 2 := by
  have h := nrm_add_le (hb1 H) x (-y)
  rw [← sub_eq_add_neg, nrm_neg] at h
  linarith [nb_le H hx, nb_le H hy]

lemma nrm_tri3 (H : Hyp P O F Bmov) (u v w1 w2 : Vec d) :
    nrm P.sp.b (u - v) ≤ nrm P.sp.b (u - w1) + nrm P.sp.b (w1 - w2) + nrm P.sp.b (w2 - v) := by
  have e : u - v = (u - w1) + ((w1 - w2) + (w2 - v)) := by abel
  rw [e]
  have h1 := nrm_add_le (hb1 H) (u - w1) ((w1 - w2) + (w2 - v))
  have h2 := nrm_add_le (hb1 H) (w1 - w2) (w2 - v)
  linarith

lemma zero_mem_Ba (H : Hyp P O F Bmov) : (0 : Vec d) ∈ (Ba P.sp.a : Set (Vec d)) := by
  show nrm P.sp.a 0 ≤ 1
  rw [nrm_zero (by linarith [H.ha])]; norm_num

lemma hcut_of (H : Hyp P O F Bmov) {s : AState d} {Z : ℕ → Vec d} (hB : Base P F s Z) :
    ∀ i < s.n, ∀ x ∈ (Ba P.sp.a : Set (Vec d)), |cutVal s.C i x - s.upper| ≤ 4 := by
  intro i hi x hx
  obtain ⟨hZ, -, hdot, hval, -⟩ := hB.cuts i hi
  have e1 : cutVal s.C i x - s.upper = dotV (s.C i).1 (x - Z i) + (F (Z i) - F s.best) := by
    rw [← cutVal_sub, hval, hB.up]; ring
  rw [e1]
  have h1 := hdot (x - Z i)
  have h2 := H.lip (Z i) s.best
  have h3 := nb_sub_le H hx hZ
  have h4 := nb_sub_le H hZ hB.best
  calc _ ≤ |dotV (s.C i).1 (x - Z i)| + |F (Z i) - F s.best| := abs_add_le _ _
    _ ≤ 4 := by linarith

lemma cert_low (H : Hyp P O F Bmov) {s : AState d} {Z : ℕ → Vec d} (hB : Base P F s Z) :
    ∀ x ∈ (Ba P.sp.a : Set (Vec d)),
      (cert s.n s.C P.a1 P.exA s.upper s.lower P.etaMW P.K1).1 ≤ F x := by
  intro x hx
  have := (H.cert s.n s.C s.upper s.lower hB.n1 (hcut_of H hB)).1 x hx
  exact le_trans this (max_le (hB.low x hx)
    (model_le hB.n1 fun i hi => (hB.cuts i hi).2.2.2.2 x hx))

end

lemma end_arith {Γ g M N : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 7 * Γ / 8) (hN : N * Γ ≤ 8 * M)
    (hM : 0 ≤ M) : N * g ≤ 7 * M := by
  rcases le_or_gt 0 N with h | h
  · nlinarith
  · nlinarith

lemma outph_end {P : AP} {F : Vec d → ℝ} {M : ℝ} {s1 s' : AState d} {Z : ℕ → Vec d}
    {ph n0 : ℕ} (hI : InPh P F M s1 Z ph n0) (hM : 0 ≤ M)
    (hg0 : 0 ≤ s'.upper - s'.lower) (hg : s'.upper - s'.lower ≤ 7 * s1.gap / 8)
    (hN : ((s'.n : ℝ) - 1 - ph) * s1.gap ≤ 8 * M) : OutPh P M s' ph := by
  obtain ⟨m, rfl⟩ : ∃ m, ph = m + 1 := ⟨ph - 1, by have := hI.ph1; omega⟩
  have hpw := hI.pw
  simp only [Nat.add_sub_cancel] at hpw ⊢
  have hX : (0 : ℝ) < (8 / 7 : ℝ) ^ m := by positivity
  refine ⟨?_, Or.inr ?_, end_arith hg0 hg hN hM⟩
  · rw [pow_succ]
    calc (s'.upper - s'.lower) * ((8 / 7) ^ m * (8 / 7))
        ≤ (7 * s1.gap / 8) * ((8 / 7) ^ m * (8 / 7)) := by gcongr
      _ = s1.gap * (8 / 7 : ℝ) ^ m := by ring
      _ ≤ 1 := hpw
  · calc P.eps * (8 / 7 : ℝ) ^ m < s1.gap * (8 / 7 : ℝ) ^ m := by
          exact mul_lt_mul_of_pos_right hI.eps hX
      _ ≤ 1 := hpw

lemma init_inv {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov M : ℝ} (H : Hyp P O F Bmov)
    (hM : 0 ≤ M) : Inv P F M 0 (aInit P O) := by
  have h0 := zero_mem_Ba H
  have hq := H.qry 0 h0 []
  rw [smul_zero] at hq
  obtain ⟨hv, hk, hdot, hsub⟩ := hq
  have hC0 : (aInit P O).C 0 = ((1 / P.G) • (O [] 0).grad, (O [] 0).val / (P.G * P.R)) := by
    show Function.update (fun _ => ((0 : Vec d), (0 : ℝ))) 0 _ 0 = _
    exact Function.update_self _ _ _
  have hcv : ∀ x, cutVal (aInit P O).C 0 x =
      F 0 + dotV ((1 / P.G) • (O [] 0).grad) x := by
    intro x; unfold cutVal; rw [hC0, hv]
  refine ⟨fun _ => 0, 0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show 1 ≤ 1; exact le_rfl
  · show 1 ≤ P.T; have := H.T2; omega
  · intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · rw [hC0]; exact hk
    · rw [hC0]; exact hdot
    · rw [hcv, dotV_zero, add_zero]
    · intro x hx
      have := hsub x hx
      rw [sub_zero] at this
      rw [hcv]; exact this
  · intro x hx
    show (O [] 0).val / (P.G * P.R) - 1 ≤ F x
    have h1 := H.lip x 0
    rw [sub_zero] at h1
    have h2 := nb_le H hx
    rw [hv]
    have := (abs_le.mp h1).1
    linarith
  · exact h0
  · show (O [] 0).val / (P.G * P.R) = F 0
    exact hv
  · intro h; exact absurd h (by simp [aInit])
  · intro _ h; exact absurd h (by simp [aInit])
  · intro _ _
    refine ⟨⟨?_, Or.inl rfl, ?_⟩, ?_⟩
    · show ((O [] 0).val / (P.G * P.R) - ((O [] 0).val / (P.G * P.R) - 1)) *
        (8 / 7 : ℝ) ^ 0 ≤ 1
      norm_num
    · show ((1 : ℕ) - 1 - ((0 : ℕ) : ℝ)) *
        ((O [] 0).val / (P.G * P.R) - ((O [] 0).val / (P.G * P.R) - 1)) ≤ 7 * M
      norm_num; linarith
    · show 0 + 1 ≤ 1 + 0; exact le_rfl

lemma start_inv {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov M : ℝ} (H : Hyp P O F Bmov)
    (hM : 0 ≤ M) {k : ℕ} {s : AState d} (hinv : Inv P F M k s) (h1 : s.done = false)
    (h2 : ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps)) :
    ∃ Z ph n0, Base P F (startPhase s) Z ∧ InPh P F M (startPhase s) Z ph n0 ∧
      k + 2 ≤ (startPhase s).n + ph ∧ (startPhase s).done = false := by
  obtain ⟨Z, ph, hB, -, hin, hout⟩ := hinv
  cases hph : s.inPh
  · obtain ⟨hO, hk⟩ := hout h1 hph
    have hs : startPhase s = {s with inPh := true, l0 := s.lower, gap := s.upper - s.lower} := by
      unfold startPhase; rw [if_neg (by simp [hph])]
    have heps : P.eps < s.upper - s.lower := by
      by_contra hc; exact h2 ⟨hph, not_lt.mp hc⟩
    rw [hs]
    refine ⟨Z, ph + 1, s.n, ⟨hB.n1, hB.nT, hB.cuts, hB.low, hB.best, hB.up⟩,
      ⟨rfl, ?_, heps, ?_, by omega, le_rfl, ?_, ?_, ?_⟩, by simp; omega, h1⟩
    · show s.upper ≤ s.lower + (s.upper - s.lower); linarith
    · simpa using hO.pw
    · show ((s.n : ℝ) - s.n - 1) * (s.upper - s.lower) ≤ M
      have := H.eps_pos; nlinarith
    · show ((s.n : ℝ) - ((ph + 1 : ℕ) : ℝ)) * (s.upper - s.lower) ≤ 7 * M
      have := hO.cnt; push_cast; linarith
    · intro j hj1 hj2; exact absurd hj2 (by simp; omega)
  · obtain ⟨n0, hI, hk⟩ := hin h1 hph
    have hs : startPhase s = s := by unfold startPhase; rw [if_pos hph]
    rw [hs]
    exact ⟨Z, ph, n0, hB, hI, hk, h1⟩

noncomputable def pstep (P : AP) (O : Oracle d) (ω : Tape) (s1 : AState d) : AState d :=
  let cr := cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1
  if s1.l0 + s1.gap / 8 ≤ cr.1 then {s1 with lower := max s1.lower cr.1, inPh := false} else
  if P.T ≤ s1.n then {s1 with done := true} else
  match centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
      (blockOf P.Ns (s1.n - 1) ω) with
  | none => {s1 with done := true}
  | some z0 =>
    let z := clampA P.sp.a z0
    let ans := O s1.hist (P.R • z)
    let fz := ans.val / (P.G * P.R)
    let gz : Vec d := (1 / P.G) • ans.grad
    {s1 with n := s1.n + 1,
             C := Function.update s1.C s1.n (gz, fz - dotV gz z),
             hist := s1.hist ++ [⟨P.R • z, ans⟩],
             upper := if fz < s1.upper then fz else s1.upper,
             best := if fz < s1.upper then z else s1.best,
             inPh := decide (s1.l0 + 3 * s1.gap / 4 < fz)}

lemma astep_eq (P : AP) (O : Oracle d) (ω : Tape) {s : AState d} (h1 : s.done = false)
    (h2 : ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps)) :
    astep P O ω s = pstep P O ω (startPhase s) := by
  unfold astep; rw [if_neg (by simp [h1]), if_neg h2]; rfl

lemma cd_eq (P : AP) {s : AState d} (h1 : s.done = false)
    (h2 : ¬ (s.inPh = false ∧ s.upper - s.lower ≤ P.eps))
    (c1 : ¬ (startPhase s).l0 + (startPhase s).gap / 8 ≤
      (cert (startPhase s).n (startPhase s).C P.a1 P.exA (startPhase s).upper
        (startPhase s).lower P.etaMW P.K1).1)
    (c2 : ¬ P.T ≤ (startPhase s).n) :
    centerData P s = some ⟨(startPhase s).n, (startPhase s).C,
      (startPhase s).l0 + (startPhase s).gap / 4, (startPhase s).gap,
      (cert (startPhase s).n (startPhase s).C P.a1 P.exA (startPhase s).upper
        (startPhase s).lower P.etaMW P.K1).2.2⟩ := by
  unfold centerData; rw [if_neg (by simp [h1]), if_neg h2]
  dsimp only
  rw [if_neg c1, if_neg c2]

lemma cutVal_upd_ne (C : ℕ → Vec d × ℝ) (n i : ℕ) (v : Vec d × ℝ) (x : Vec d) (h : i ≠ n) :
    cutVal (Function.update C n v) i x = cutVal C i x := by
  unfold cutVal; rw [Function.update_of_ne h]

lemma cutVal_upd_self (C : ℕ → Vec d × ℝ) (n : ℕ) (v : Vec d × ℝ) (x : Vec d) :
    cutVal (Function.update C n v) n x = v.2 + dotV v.1 x := by
  unfold cutVal; rw [Function.update_self]

lemma move_count {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ} (H : Hyp P O F Bmov)
    {s1 : AState d} {Z : ℕ → Vec d} {ph n0 : ℕ} (hB : Base P F s1 Z)
    (hI : InPh P F (16 / 7 * Bmov) s1 Z ph n0) {z : Vec d}
    (hz : z ∈ levelK P.sp s1.n s1.C (s1.l0 + s1.gap / 4))
    (hzc : nrm P.sp.b (z - cK P.sp (levelK P.sp s1.n s1.C (s1.l0 + s1.gap / 4))) ≤ P.eps / 32) :
    ((s1.n : ℝ) - n0) * s1.gap ≤ 16 / 7 * Bmov := by
  set h := s1.l0 + s1.gap / 4 with hh
  set Z' := Function.update Z s1.n z with hZ'
  have hZ'mem : ∀ j, n0 ≤ j → j ≤ s1.n → Z' j ∈ levelK P.sp j s1.C h ∧
      nrm P.sp.b (Z' j - cK P.sp (levelK P.sp j s1.C h)) ≤ P.eps / 32 := by
    intro j hj1 hj2
    rcases lt_or_eq_of_le hj2 with hlt | heq
    · rw [hZ', Function.update_of_ne hlt.ne]
      exact ⟨(hI.ctr j hj1 hlt).1, (hI.ctr j hj1 hlt).2.1⟩
    · subst heq; rw [hZ', Function.update_self]; exact ⟨hz, hzc⟩
  have hterm : ∀ i, n0 ≤ i → i < s1.n → 7 * s1.gap / 16 ≤
      nrm P.sp.b (cK P.sp (levelK P.sp (i + 1) s1.C h) - cK P.sp (levelK P.sp i s1.C h)) := by
    intro i hi1 hi2
    obtain ⟨-, hu2, hu3⟩ := hI.ctr i hi1 hi2
    obtain ⟨hv, hv2⟩ := hZ'mem (i + 1) (by omega) hi2
    have hcv : cutVal s1.C i (Z' (i + 1)) ≤ h := hv.2 i (by omega)
    have hcu : cutVal s1.C i (Z i) = F (Z i) := (hB.cuts i (by omega)).2.2.2.1
    have hd := (hB.cuts i (by omega)).2.2.1 (Z i - Z' (i + 1))
    rw [← cutVal_sub] at hd
    have htri := nrm_tri3 H (Z i) (Z' (i + 1)) (cK P.sp (levelK P.sp i s1.C h))
      (cK P.sp (levelK P.sp (i + 1) s1.C h))
    have e1 := nrm_sub_comm' P.sp.b (cK P.sp (levelK P.sp i s1.C h))
      (cK P.sp (levelK P.sp (i + 1) s1.C h))
    have e2 := nrm_sub_comm' P.sp.b (cK P.sp (levelK P.sp (i + 1) s1.C h)) (Z' (i + 1))
    have := (abs_le.mp hd).2
    have he := H.eps_pos
    have hΓ := hI.eps
    linarith
  have hmono : Monotone (fun t => min (n0 + t) s1.n) := fun a b hab => min_le_min_right _ (by omega)
  have hne : ∀ t ≤ P.T, (levelK P.sp ((fun t => min (n0 + t) s1.n) t) s1.C h).Nonempty :=
    fun t _ => ⟨Z' (min (n0 + t) s1.n),
      (hZ'mem _ (by have := hI.n0n; omega) (min_le_right _ _)).1⟩
  have hmov := H.mov s1.C h (fun t => min (n0 + t) s1.n) hmono hne
  have hnT : s1.n - n0 ≤ P.T := by have := hB.nT; omega
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnT)
    (f := fun t => nrm P.sp.b (cK P.sp (levelK P.sp (min (n0 + (t + 1)) s1.n) s1.C h) -
      cK P.sp (levelK P.sp (min (n0 + t) s1.n) s1.C h))) (fun _ _ _ => nrm_nonneg _ _)
  have hlow : ∑ t ∈ Finset.range (s1.n - n0), (7 * s1.gap / 16) ≤
      ∑ t ∈ Finset.range (s1.n - n0), nrm P.sp.b (cK P.sp (levelK P.sp (min (n0 + (t + 1)) s1.n)
        s1.C h) - cK P.sp (levelK P.sp (min (n0 + t) s1.n) s1.C h)) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_range] at ht
    have e1 : min (n0 + (t + 1)) s1.n = n0 + t + 1 := by omega
    have e2 : min (n0 + t) s1.n = n0 + t := by omega
    rw [e1, e2]
    exact hterm (n0 + t) (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hI.n0n] at hlow
  have : ((s1.n : ℝ) - n0) * (7 * s1.gap / 16) ≤ Bmov := le_trans hlow (le_trans hsub hmov)
  linarith

lemma no_trunc {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ} (H : Hyp P O F Bmov)
    {s1 : AState d} {Z : ℕ → Vec d} {ph n0 : ℕ} (hB : Base P F s1 Z)
    (hI : InPh P F (16 / 7 * Bmov) s1 Z ph n0) (hT : P.T ≤ s1.n) : False := by
  have hn : s1.n = P.T := le_antisymm hB.nT hT
  have hX : (0 : ℝ) < (8 / 7 : ℝ) ^ (ph - 1) := by positivity
  have hph := H.ph_le (ph - 1) (lt_of_lt_of_le (mul_lt_mul_of_pos_right hI.eps hX) hI.pw)
  rw [Nat.cast_sub hI.ph1] at hph
  have h1 := hI.cnt1
  have h2 := hI.cnt2
  rw [hn] at h1
  have hsum : ((P.T : ℝ) - 1 - ph) * s1.gap ≤ 8 * (16 / 7 * Bmov) := by linarith
  have hB2 := H.Bmov_le
  have har := H.arith
  have heps := H.eps_pos
  have hΓ := hI.eps
  have hN : (P.T : ℝ) / 14 < (P.T : ℝ) - 1 - ph := by push_cast at hph; linarith
  have hT0 : (0 : ℝ) < P.T := by have := H.T2; positivity
  have : (P.T : ℝ) / 14 * P.eps < ((P.T : ℝ) - 1 - ph) * s1.gap := by
    calc (P.T : ℝ) / 14 * P.eps < ((P.T : ℝ) - 1 - ph) * P.eps :=
          mul_lt_mul_of_pos_right hN heps
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left hΓ.le; linarith
  nlinarith

lemma gap_le_one {P : AP} {F : Vec d → ℝ} {M : ℝ} {s1 : AState d} {Z : ℕ → Vec d}
    {ph n0 : ℕ} (hI : InPh P F M s1 Z ph n0) (he : 0 < P.eps) : s1.gap ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (8 / 7 : ℝ) ^ (ph - 1) := one_le_pow₀ (by norm_num)
  have h2 := hI.pw
  have h3 := hI.eps
  nlinarith

lemma phase_step {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ} (H : Hyp P O F Bmov)
    (ω : Tape) {k : ℕ} {s1 : AState d} {Z : ℕ → Vec d} {ph n0 : ℕ} (hB : Base P F s1 Z)
    (hI : InPh P F (16 / 7 * Bmov) s1 Z ph n0) (hk : k + 2 ≤ s1.n + ph) (hd : s1.done = false)
    (hg : ¬ s1.l0 + s1.gap / 8 ≤
        (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).1 →
      ¬ P.T ≤ s1.n → GoodCenter P ⟨s1.n, s1.C, s1.l0 + s1.gap / 4, s1.gap,
        (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).2.2⟩
        (blockOf P.Ns (s1.n - 1) ω)) :
    Inv P F (16 / 7 * Bmov) (k + 1) (pstep P O ω s1) := by
  have hM : 0 ≤ 16 / 7 * Bmov := by have := H.Bmov_nn; positivity
  obtain ⟨-, hcy, hcm⟩ := H.cert s1.n s1.C s1.upper s1.lower hB.n1 (hcut_of H hB)
  have hlow := cert_low H hB
  by_cases c1 : s1.l0 + s1.gap / 8 ≤
      (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).1
  · have he : pstep P O ω s1 = {s1 with lower := max s1.lower (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).1, inPh := false} := by
      unfold pstep; dsimp only; rw [if_pos c1]
    rw [he]
    have hB' : Base P F {s1 with lower := max s1.lower (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).1, inPh := false} Z :=
      ⟨hB.n1, hB.nT, hB.cuts, fun x hx => max_le (hB.low x hx) (hlow x hx), hB.best, hB.up⟩
    refine ⟨Z, ph, hB', fun h => absurd h (by simp [hd]), fun _ h => absurd h (by simp),
      fun _ _ => ⟨?_, ?_⟩⟩
    · apply outph_end hI hM
      · have := hB'.low _ hB.best
        have hu := hB.up
        show 0 ≤ s1.upper - _
        simp only at this
        linarith
      · show s1.upper - max s1.lower _ ≤ 7 * s1.gap / 8
        have := hI.up
        have := le_max_right s1.lower
          (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).1
        linarith
      · show ((s1.n : ℝ) - 1 - ph) * s1.gap ≤ 8 * (16 / 7 * Bmov)
        have := hI.cnt1; have := hI.cnt2; linarith
    · show k + 1 + 1 ≤ s1.n + ph; omega
  by_cases c2 : P.T ≤ s1.n
  · exact (no_trunc H hB hI c2).elim
  have hcuts : ∀ i < s1.n, cutVal s1.C i
      (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).2.2 ≤
        s1.l0 + 9 * s1.gap / 64 := by
    intro i hi
    have h1 := le_model (C := s1.C)
      (x := (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).2.2) hi
    have h2 := hcm hB.nT
    have h3 := H.eps_T
    have h4 := hI.eps
    have e : 1 / (64 * (P.T : ℝ)) = 1 / (P.T : ℝ) / 64 := by ring
    rw [e] at h2
    push Not at c1
    linarith
  obtain ⟨z, hcen, hclamp, hzK, hzc⟩ := H.center s1.n s1.C s1.l0 s1.gap
    (cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1).2.2 (blockOf P.Ns (s1.n - 1) ω)
    hB.n1 hB.nT (fun i hi => (hB.cuts i hi).2.1) (fun i hi => (hB.cuts i hi).2.2.1) hcy hcuts
    hI.eps (gap_le_one hI H.eps_pos) (hg c1 c2)
  have hmc := move_count H hB hI hzK hzc
  have hzB : z ∈ (Ba P.sp.a : Set (Vec d)) := hzK.1
  obtain ⟨hv, hk1, hdot, hsub⟩ := H.qry z hzB s1.hist
  have he : pstep P O ω s1 =
      { s1 with
        n := s1.n + 1
        C := Function.update s1.C s1.n ((1 / P.G) • (O s1.hist (P.R • z)).grad,
          F z - dotV ((1 / P.G) • (O s1.hist (P.R • z)).grad) z)
        hist := s1.hist ++ [⟨P.R • z, O s1.hist (P.R • z)⟩]
        upper := if F z < s1.upper then F z else s1.upper
        best := if F z < s1.upper then z else s1.best
        inPh := decide (s1.l0 + 3 * s1.gap / 4 < F z) } := by
    unfold pstep; dsimp only; rw [if_neg c1, if_neg c2, hcen]; dsimp only; rw [hclamp, hv]
  rw [he]
  set gz : Vec d := (1 / P.G) • (O s1.hist (P.R • z)).grad with hgz
  set Z' := Function.update Z s1.n z with hZ'
  have hCeq : ∀ j ≤ s1.n, ∀ i < j, s1.C i = Function.update s1.C s1.n (gz, F z - dotV gz z) i :=
    fun j hj i hi => (Function.update_of_ne (by omega) _ _).symm
  have hB' : Base P F
      { s1 with
        n := s1.n + 1
        C := Function.update s1.C s1.n (gz, F z - dotV gz z)
        hist := s1.hist ++ [⟨P.R • z, O s1.hist (P.R • z)⟩]
        upper := if F z < s1.upper then F z else s1.upper
        best := if F z < s1.upper then z else s1.best
        inPh := decide (s1.l0 + 3 * s1.gap / 4 < F z) } Z' := by
    refine ⟨by show 1 ≤ s1.n + 1; omega, by show s1.n + 1 ≤ P.T; omega, ?_, hB.low, ?_, ?_⟩
    · intro i hi
      change i < s1.n + 1 at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ s1.n := hlt.ne
        obtain ⟨a1, a2, a3, a4, a5⟩ := hB.cuts i hlt
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · show Z' i ∈ _; rw [hZ', Function.update_of_ne hne]; exact a1
        · show ∀ k, |(Function.update s1.C s1.n _ i).1 k| ≤ 1
          rw [Function.update_of_ne hne]; exact a2
        · show ∀ w, |dotV (Function.update s1.C s1.n _ i).1 w| ≤ _
          rw [Function.update_of_ne hne]; exact a3
        · show cutVal (Function.update s1.C s1.n _) i (Z' i) = F (Z' i)
          rw [cutVal_upd_ne _ _ _ _ _ hne, hZ', Function.update_of_ne hne]; exact a4
        · intro x hx
          show cutVal (Function.update s1.C s1.n _) i x ≤ F x
          rw [cutVal_upd_ne _ _ _ _ _ hne]; exact a5 x hx
      · subst heq
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · show Z' s1.n ∈ _; rw [hZ', Function.update_self]; exact hzB
        · show ∀ k, |(Function.update s1.C s1.n _ s1.n).1 k| ≤ 1
          rw [Function.update_self]; exact hk1
        · show ∀ w, |dotV (Function.update s1.C s1.n _ s1.n).1 w| ≤ _
          rw [Function.update_self]; exact hdot
        · show cutVal (Function.update s1.C s1.n _) s1.n (Z' s1.n) = F (Z' s1.n)
          rw [cutVal_upd_self, hZ', Function.update_self]; simp only; ring
        · intro x hx
          show cutVal (Function.update s1.C s1.n _) s1.n x ≤ F x
          rw [cutVal_upd_self]; simp only
          have := hsub x hx
          rw [dotV_sub] at this
          linarith
    · show (if F z < s1.upper then z else s1.best) ∈ _
      split_ifs
      · exact hzB
      · exact hB.best
    · show (if F z < s1.upper then F z else s1.upper) = F (if F z < s1.upper then z else s1.best)
      split_ifs
      · rfl
      · exact hB.up
  have hup_le : (if F z < s1.upper then F z else s1.upper) ≤ s1.upper := by
    split_ifs with h
    · exact h.le
    · exact le_rfl
  have hup_fz : (if F z < s1.upper then F z else s1.upper) ≤ F z := by
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  by_cases hc : s1.l0 + 3 * s1.gap / 4 < F z
  · refine ⟨Z', ph, hB', fun h => absurd h (by simp [hd]), fun _ _ => ⟨n0, ?_, ?_⟩,
      fun _ h => absurd h (by simp [hc])⟩
    · refine ⟨hI.lo, ?_, hI.eps, hI.pw, hI.ph1, ?_, ?_, hI.cnt2, ?_⟩
      · show (if F z < s1.upper then F z else s1.upper) ≤ s1.l0 + s1.gap
        exact le_trans hup_le hI.up
      · show n0 ≤ s1.n + 1; have := hI.n0n; omega
      · show (((s1.n + 1 : ℕ) : ℝ) - n0 - 1) * s1.gap ≤ 16 / 7 * Bmov
        push_cast; linarith
      · intro j hj1 hj2
        change j < s1.n + 1 at hj2
        show Z' j ∈ levelK P.sp j (Function.update s1.C s1.n _) _ ∧ _
        rw [← levelK_congr P.sp _ (hCeq j (by omega))]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | heq
        · rw [hZ', Function.update_of_ne hlt.ne]; exact hI.ctr j hj1 hlt
        · subst heq; rw [hZ', Function.update_self]; exact ⟨hzK, hzc, hc⟩
    · show k + 1 + 2 ≤ s1.n + 1 + ph; omega
  · refine ⟨Z', ph, hB', fun h => absurd h (by simp [hd]), fun _ h => absurd h (by simp [hc]),
      fun _ _ => ⟨?_, ?_⟩⟩
    · apply outph_end hI (by have := H.Bmov_nn; positivity)
      · have := hB'.low _ hB'.best
        have hu := hB'.up
        simp only at this hu ⊢
        linarith
      · show (if F z < s1.upper then F z else s1.upper) - s1.lower ≤ 7 * s1.gap / 8
        have := hI.lo; have := hI.eps; have := H.eps_pos
        push Not at hc
        linarith
      · show (((s1.n + 1 : ℕ) : ℝ) - 1 - ph) * s1.gap ≤ 8 * (16 / 7 * Bmov)
        push_cast; have := hI.cnt2; linarith
    · show k + 1 + 1 ≤ s1.n + 1 + ph; omega

lemma step_inv {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ} (H : Hyp P O F Bmov)
    (ω : Tape) {k : ℕ} {s : AState d} (hinv : Inv P F (16 / 7 * Bmov) k s)
    (hg : ∀ D, centerData P s = some D → GoodCenter P D (blockOf P.Ns (D.n - 1) ω)) :
    Inv P F (16 / 7 * Bmov) (k + 1) (astep P O ω s) := by
  have hM : 0 ≤ 16 / 7 * Bmov := by have := H.Bmov_nn; positivity
  cases h1 : s.done
  · by_cases h2 : s.inPh = false ∧ s.upper - s.lower ≤ P.eps
    · have he : astep P O ω s = {s with done := true} := by
        unfold astep; rw [if_neg (by simp [h1]), if_pos h2]
      rw [he]
      obtain ⟨Z, ph, hB, -, -, -⟩ := hinv
      exact ⟨Z, ph, ⟨hB.n1, hB.nT, hB.cuts, hB.low, hB.best, hB.up⟩, fun _ => h2.2,
        fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
    · rw [astep_eq P O ω h1 h2]
      obtain ⟨Z, ph, n0, hB, hI, hk, hd⟩ := start_inv H hM hinv h1 h2
      exact phase_step H ω hB hI hk hd (fun c1 c2 => hg _ (cd_eq P h1 h2 c1 c2))
  · have he : astep P O ω s = s := by
      unfold astep; rw [if_pos (by simp [h1])]
    rw [he]
    obtain ⟨Z, ph, hB, hdn, -, -⟩ := hinv
    exact ⟨Z, ph, hB, hdn, fun h => absurd h (by simp [h1]), fun h => absurd h (by simp [h1])⟩

theorem trace_main {P : AP} {O : Oracle d} {F : Vec d → ℝ} {Bmov : ℝ} (H : Hyp P O F Bmov)
    (ω : Tape) (hgood : GoodRun P O ω) :
    (aRun P O ω P.maxit).best ∈ (Ba P.sp.a : Set (Vec d)) ∧
    ∀ x ∈ (Ba P.sp.a : Set (Vec d)), F (aRun P O ω P.maxit).best ≤ F x + P.eps := by
  have hM : 0 ≤ 16 / 7 * Bmov := by have := H.Bmov_nn; positivity
  have key : ∀ k ≤ P.maxit, Inv P F (16 / 7 * Bmov) k (aRun P O ω k) := by
    intro k
    induction k with
    | zero => intro _; exact init_inv H hM
    | succ k ih =>
      intro hk
      have := ih (by omega)
      unfold aRun at this ⊢
      rw [Function.iterate_succ_apply']
      exact step_inv H ω this (fun D hD => hgood k (by omega) D hD)
  obtain ⟨Z, ph, hB, hdn, hin, hout⟩ := key P.maxit le_rfl
  have hlog : 0 ≤ Real.log P.T :=
    Real.log_nonneg (by have := H.T2; exact_mod_cast (by omega : 1 ≤ P.T))
  have hmx := H.maxit
  have hnT : ((aRun P O ω P.maxit).n : ℝ) ≤ P.T := by exact_mod_cast hB.nT
  have hdone : (aRun P O ω P.maxit).done = true := by
    by_contra hc
    have hc' : (aRun P O ω P.maxit).done = false := by simpa using hc
    cases hph : (aRun P O ω P.maxit).inPh
    · obtain ⟨hO, hk⟩ := hout hc' hph
      have hk' : (P.maxit : ℝ) + 1 ≤ (aRun P O ω P.maxit).n + ph := by exact_mod_cast hk
      rcases Nat.eq_zero_or_pos ph with h0 | h0
      · subst h0; push_cast at hk'; linarith
      · rcases hO.ph0 with h0' | h0'
        · omega
        · have := H.ph_le (ph - 1) h0'
          rw [Nat.cast_sub h0] at this
          push_cast at this
          linarith
    · obtain ⟨n0, hI, hk⟩ := hin hc' hph
      have hk' : (P.maxit : ℝ) + 2 ≤ (aRun P O ω P.maxit).n + ph := by exact_mod_cast hk
      have hX : (0 : ℝ) < (8 / 7 : ℝ) ^ (ph - 1) := by positivity
      have := H.ph_le (ph - 1) (lt_of_lt_of_le (mul_lt_mul_of_pos_right hI.eps hX) hI.pw)
      rw [Nat.cast_sub hI.ph1] at this
      push_cast at this
      linarith
  have hgap := hdn hdone
  refine ⟨hB.best, fun x hx => ?_⟩
  rw [← hB.up]
  have := hB.low x hx
  linarith

end NSI.PHASE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PHASE

variable {d : ℕ}

lemma P_L_ge_one (c : Consts) (d T : ℕ) (δ : ℝ) : 1 ≤ (mkNat c d T δ).L := by
  show 1 ≤ ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
  rw [Nat.one_le_ceil_iff]
  apply Real.log_pos
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

lemma P_D0_ge (c : Consts) (hc : c.WF) : 2 ≤ c.D0 := by
  have h1 := hc.D0
  have h2 := hc.qr2
  have h3 : (0 : ℝ) ≤ c.D0 := Nat.cast_nonneg _
  have : (2 : ℝ) ≤ c.D0 := by nlinarith
  exact_mod_cast this

lemma P_D_eq (c : Consts) (d T : ℕ) (δ : ℝ) :
    (mkNat c d T δ).D = c.D0 * T * (mkNat c d T δ).L := rfl

lemma P_T_le_D (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) : T ≤ (mkNat c d T δ).D := by
  rw [P_D_eq]
  have h1 := P_D0_ge c hc
  have h2 := P_L_ge_one c d T δ
  calc T = 1 * T * 1 := by ring
    _ ≤ c.D0 * T * (mkNat c d T δ).L := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h2

lemma P_D0_le_D (c : Consts) (d T : ℕ) (δ : ℝ) (hT : 1 ≤ T) : c.D0 ≤ (mkNat c d T δ).D := by
  rw [P_D_eq]
  have h2 := P_L_ge_one c d T δ
  calc c.D0 = c.D0 * 1 * 1 := by ring
    _ ≤ c.D0 * T * (mkNat c d T δ).L := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hT) h2

lemma P_D_pos (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) (hT : 2 ≤ T) :
    (0 : ℝ) < (mkNat c d T δ).D := by
  have := P_T_le_D c hc d T δ
  exact_mod_cast (show 0 < (mkNat c d T δ).D by omega)

lemma P_a_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.a = ((mkNat c d T δ).na : ℝ) / (mkNat c d T δ).D := rfl

lemma P_b_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).sp.b = ((mkNat c d T δ).nb : ℝ) / (mkNat c d T δ).D := rfl

lemma P_a_ge_one (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    1 ≤ (mkAP c d T G R δ).sp.a := by
  rw [P_a_eq]
  have hD := P_D_pos c hc d T δ hT
  rw [le_div_iff₀ hD, one_mul]
  show ((mkNat c d T δ).D : ℝ) ≤ ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ)
  have : (mkNat c d T δ).D ≤ ⌊c.pr * (mkNat c d T δ).D⌋₊ := by
    apply Nat.le_floor
    have := hc.pr1
    nlinarith
  exact_mod_cast this

lemma P_a_le_pr (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).sp.a ≤ c.pr := by
  rw [P_a_eq]
  have hD := P_D_pos c hc d T δ hT
  rw [div_le_iff₀ hD]
  show ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) ≤ c.pr * (mkNat c d T δ).D
  apply Nat.floor_le
  have := hc.pr1
  positivity

lemma P_pr_sub_a (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    c.pr - (mkAP c d T G R δ).sp.a ≤ 1 / (mkNat c d T δ).D := by
  rw [P_a_eq]
  have hD := P_D_pos c hc d T δ hT
  have h1 := Nat.lt_floor_add_one (c.pr * (mkNat c d T δ).D)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]
  change c.pr * ↑(mkNat c d T δ).D < ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) + 1 at h1
  show c.pr * ↑(mkNat c d T δ).D ≤ 1 + ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ)
  linarith

lemma P_b_two (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) (h : c.q2 = true) :
    (mkAP c d T G R δ).sp.b = 2 := by
  rw [P_b_eq]
  have hD := P_D_pos c hc d T δ hT
  show (((if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊ : ℕ)) : ℝ) / _ = 2
  rw [if_pos h]; push_cast
  field_simp

lemma P_b_nb (c : Consts) (d T : ℕ) (δ : ℝ) (h : c.q2 = false) :
    (mkNat c d T δ).nb = ⌊c.qr * (mkNat c d T δ).D⌋₊ := by
  show (if c.q2 then 2 * (mkNat c d T δ).D else ⌊c.qr * (mkNat c d T δ).D⌋₊) = _
  rw [if_neg (by simp [h])]

lemma P_b_le_qr (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).sp.b ≤ c.qr := by
  cases h : c.q2
  · rw [P_b_eq, P_b_nb c d T δ h]
    have hD := P_D_pos c hc d T δ hT
    rw [div_le_iff₀ hD]
    apply Nat.floor_le
    have := hc.qr1
    positivity
  · rw [P_b_two c hc d T G R δ hT h, hc.q2 h]

lemma P_qr_sub_b (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    c.qr - (mkAP c d T G R δ).sp.b ≤ 1 / (mkNat c d T δ).D := by
  have hD := P_D_pos c hc d T δ hT
  cases h : c.q2
  · rw [P_b_eq, P_b_nb c d T δ h]
    have h1 := Nat.lt_floor_add_one (c.qr * (mkNat c d T δ).D)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]
    linarith
  · rw [P_b_two c hc d T G R δ hT h, hc.q2 h]
    simp only [sub_self]; positivity

lemma P_qr_D (c : Consts) (hc : c.WF) (d T : ℕ) (δ : ℝ) (hT : 2 ≤ T) :
    2 ≤ (c.qr - 1) * (mkNat c d T δ).D := by
  have h1 := hc.D0
  have h2 : (c.D0 : ℝ) ≤ (mkNat c d T δ).D := by
    exact_mod_cast P_D0_le_D c d T δ (by omega)
  have h3 : 0 ≤ c.qr - 1 := by linarith [hc.qr1]
  nlinarith

lemma P_a_le_b (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).sp.a ≤ (mkAP c d T G R δ).sp.b := by
  cases h : c.q2
  · rw [P_a_eq, P_b_eq, P_b_nb c d T δ h]
    have hD := P_D_pos c hc d T δ hT
    apply div_le_div_of_nonneg_right _ hD.le
    show ((⌊c.pr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ) ≤ ((⌊c.qr * (mkNat c d T δ).D⌋₊ : ℕ) : ℝ)
    exact_mod_cast Nat.floor_le_floor (mul_le_mul_of_nonneg_right hc.prq hD.le)
  · rw [P_b_two c hc d T G R δ hT h]
    have := P_a_le_pr c hc d T G R δ hT
    have := hc.prq; have := hc.qr2
    linarith

lemma P_b_ge (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    1 + (c.qr - 1) / 2 ≤ (mkAP c d T G R δ).sp.b ∧ 1 < (mkAP c d T G R δ).sp.b := by
  have h1 := P_qr_sub_b c hc d T G R δ hT
  have h2 := P_qr_D c hc d T δ hT
  have hD := P_D_pos c hc d T δ hT
  have h3 : 1 / ((mkNat c d T δ).D : ℝ) ≤ (c.qr - 1) / 2 := by
    rw [div_le_div_iff₀ hD (by norm_num)]; linarith
  have h4 := hc.qr1
  constructor <;> linarith

lemma P_ofReal_a_le (p q : ℝ≥0∞) (c : Consts) (hc : c.WF) (hf : c.Fits p q) (d T : ℕ)
    (G R δ : ℝ) (hT : 2 ≤ T) : ENNReal.ofReal (mkAP c d T G R δ).sp.a ≤ p := by
  apply ENNReal.ofReal_le_of_le_toReal
  rw [← hf.1]
  exact P_a_le_pr c hc d T G R δ hT

lemma P_ofReal_qr (p q : ℝ≥0∞) (c : Consts) (hf : c.Fits p q) :
    ENNReal.ofReal c.qr ≤ q := by
  rw [hf.2.1, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right _ _))]
  exact min_le_left _ _

lemma P_ofReal_b_le (p q : ℝ≥0∞) (c : Consts) (hc : c.WF) (hf : c.Fits p q) (d T : ℕ)
    (G R δ : ℝ) (hT : 2 ≤ T) : ENNReal.ofReal (mkAP c d T G R δ).sp.b ≤ q :=
  le_trans (ENNReal.ofReal_le_ofReal (P_b_le_qr c hc d T G R δ hT)) (P_ofReal_qr p q c hf)

lemma P_ofReal_pr (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hf : c.Fits p q) :
    ENNReal.ofReal c.pr = p := by
  rw [hf.1, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hpq.2.2.1)]

lemma P_eps_eq (c : Consts) (d T : ℕ) (G R δ : ℝ) :
    (mkAP c d T G R δ).eps = c.cE * ((T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a)) *
      (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
      (1 + Real.sqrt (L d) *
        Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)) := rfl

lemma P_Psi_ge (d T : ℕ) (hT : 1 ≤ T) (e : ℝ) :
    1 ≤ 1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ e := by
  have : 0 ≤ Real.log (2 * (T : ℝ)) := by
    apply Real.log_nonneg; have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have := Real.rpow_nonneg this e
  have := Real.sqrt_nonneg (L d)
  nlinarith

lemma P_Tpow (T : ℕ) (hT : 1 ≤ T) (a b : ℝ) :
    (T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ)) =
      (T : ℝ) ^ (-(1 / a) + 1 / b + -(1 / 2)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.rpow_add hT0, Real.rpow_add hT0]

theorem params_basic (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF)
    (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    1 ≤ (mkAP c d T G R δ).sp.a ∧ (mkAP c d T G R δ).sp.a ≤ (mkAP c d T G R δ).sp.b ∧
    (mkAP c d T G R δ).sp.b ≤ 2 ∧ 1 < (mkAP c d T G R δ).sp.b ∧
    1 + (c.qr - 1) / 2 ≤ (mkAP c d T G R δ).sp.b ∧
    ENNReal.ofReal (mkAP c d T G R δ).sp.a ≤ p ∧ ENNReal.ofReal (mkAP c d T G R δ).sp.b ≤ q ∧
    LiftOK (mkAP c d T G R δ).sp d T ∧ 0 < (mkAP c d T G R δ).eps ∧
    1 / (T : ℝ) ≤ (mkAP c d T G R δ).eps ∧ 0 < (mkAP c d T G R δ).sp.Rb ∧
    (mkAP c d T G R δ).sp.Rb ≤ 1 ∧ (mkAP c d T G R δ).sp.Rb ≤ (mkAP c d T G R δ).sp.R1 ∧
    (mkAP c d T G R δ).sp.sig = (mkAP c d T G R δ).eps * (mkAP c d T G R δ).sp.Rb / 64 ∧
    0 < (mkAP c d T G R δ).Ns ∧ (mkAP c d T G R δ).T = T := by
  have ha := P_a_ge_one c hc d T G R δ hT
  have hab := P_a_le_b c hc d T G R δ hT
  have hbq := P_b_le_qr c hc d T G R δ hT
  have hb := P_b_ge c hc d T G R δ hT
  have hq2 := hc.qr2
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hT0 : (0 : ℝ) < T := by linarith
  have hb0 : 0 < (mkAP c d T G R δ).sp.b := by linarith
  have hia : 1 / (mkAP c d T G R δ).sp.b ≤ 1 / (mkAP c d T G R δ).sp.a :=
    one_div_le_one_div_of_le (by linarith) hab
  have hib : 1 / 2 ≤ 1 / (mkAP c d T G R δ).sp.b :=
    one_div_le_one_div_of_le hb0 (by linarith)
  have hia1 : 1 / (mkAP c d T G R δ).sp.a ≤ 1 := by
    rw [div_le_one (by linarith)]; exact ha
  have hib1 : 1 / (mkAP c d T G R δ).sp.b ≤ 1 := by
    rw [div_le_one hb0]; linarith
  have hPsi := P_Psi_ge d T (by omega) (1 - 1 / (mkAP c d T G R δ).sp.b)
  have hEpos : 0 < (T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a)) *
      (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hcE := hc.cE
  refine ⟨ha, hab, by linarith, hb.2, hb.1, P_ofReal_a_le p q c hc hf d T G R δ hT,
    P_ofReal_b_le p q c hc hf d T G R δ hT, ⟨ha, hab, by linarith, hb.2, rfl, rfl, rfl, rfl, rfl,
    rfl⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · rw [P_eps_eq]; positivity
  · rw [P_eps_eq, P_Tpow T (by omega)]
    have h1 : (T : ℝ) ^ (-1 : ℝ) ≤ (T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a) +
        1 / (mkAP c d T G R δ).sp.b + -(1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    rw [Real.rpow_neg_one, ← one_div] at h1
    have h2 : 0 ≤ (T : ℝ) ^ (-(1 / (mkAP c d T G R δ).sp.a) +
        1 / (mkAP c d T G R δ).sp.b + -(1 / 2)) := by positivity
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right hcE h2) hPsi (by norm_num) (by positivity)
    linarith
  · show 0 < (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a)
    positivity
  · show (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
  · show (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a) ≤
      (T : ℝ) ^ (1 - 1 / (mkAP c d T G R δ).sp.a)
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  · show 0 < 2 ^ 20 * d * T ^ 2 * (T + (mkNat c d T δ).LD + 2)
    have : 0 < T := by omega
    positivity

lemma P_log_half (T : ℝ) (hT : 0 < T) : Real.log T ≤ T / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < T / 2 by positivity)
  rw [Real.log_div hT.ne' (by norm_num)] at h1
  have := Real.log_two_lt_d9
  linarith

lemma P_log_64 (T : ℝ) (hT : 0 < T) : Real.log T ≤ T / 64 + 4 - 1 + 1 / 4 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < T / 64 by positivity)
  rw [Real.log_div hT.ne' (by norm_num)] at h1
  have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

theorem params_arith (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF)
    (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 64 ≤ T) :
    (∀ k : ℕ, (mkAP c d T G R δ).eps * (8 / 7 : ℝ) ^ k < 1 → (k : ℝ) ≤ 8 * Real.log T) ∧
    2 + 8 * Real.log T < 13 * (T : ℝ) / 14 ∧
    (T : ℝ) + 8 * Real.log T < (mkAP c d T G R δ).maxit := by
  have hT' : (64 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have heps := (params_basic p q hpq c hc hf d T G R δ hd (by omega)).2.2.2.2.2.2.2.2.2.1
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have h1 : (8 / 7 : ℝ) ^ k < T := by
      have h2 : (1 / (T : ℝ)) * (8 / 7 : ℝ) ^ k < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right heps (by positivity)) hk
      rw [one_div, inv_mul_lt_iff₀ hT0, mul_one] at h2
      exact h2
    have h3 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h3
    have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h5 : (k : ℝ) * (1 - (8 / 7 : ℝ)⁻¹) ≤ k * Real.log (8 / 7) :=
      mul_le_mul_of_nonneg_left h4 hk0
    norm_num at h5
    linarith
  · have := P_log_64 T hT0
    linarith
  · have hm : ((mkAP c d T G R δ).maxit : ℝ) =
        (T : ℝ) + 8 * (⌈Real.log (2 * (T : ℝ))⌉₊ : ℕ) + 10 := by
      show ((T + 8 * ⌈Real.log (2 * (T : ℝ))⌉₊ + 10 : ℕ) : ℝ) = _
      push_cast; ring
    rw [hm]
    have h1 : Real.log T ≤ Real.log (2 * (T : ℝ)) := Real.log_le_log hT0 (by linarith)
    have h2 := Nat.le_ceil (Real.log (2 * (T : ℝ)))
    linarith

theorem bmov_bound (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF)
    (hf : c.Fits p q) (Cm : ℝ) (hCm : 0 < Cm) (hκ : 256 * (Cm + 1) ≤ c.cE)
    (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    0 ≤ Cm * (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a + 1 / 2) *
        (1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)) ∧
    Cm * (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a + 1 / 2) *
        (1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)) ≤
      (mkAP c d T G R δ).eps * T / 256 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hPsi := P_Psi_ge d T (by omega) (1 - 1 / (mkAP c d T G R δ).sp.b)
  set Ψ := 1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b)
  set a := (mkAP c d T G R δ).sp.a
  set b := (mkAP c d T G R δ).sp.b
  have hE : (T : ℝ) ^ (1 / b - 1 / a + 1 / 2) =
      (T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ)) * T := by
    rw [P_Tpow T (by omega), ← Real.rpow_add_one hT0.ne']
    congr 1; ring
  have heps : (mkAP c d T G R δ).eps =
      c.cE * ((T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ))) * Ψ := rfl
  have hX : 0 ≤ (T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    positivity
  rw [hE, heps]
  constructor
  · positivity
  · set X := (T : ℝ) ^ (-(1 / a)) * (T : ℝ) ^ (1 / b) * (T : ℝ) ^ (-(1 / 2 : ℝ))
    have h1 : Cm ≤ c.cE / 256 := by linarith
    have h2 : 0 ≤ X * T * Ψ := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2
    calc Cm * (X * T) * Ψ = Cm * (X * T * Ψ) := by ring
      _ ≤ c.cE / 256 * (X * T * Ψ) := this
      _ = c.cE * X * Ψ * T / 256 := by ring

lemma P_one_le_dual (q : ℝ≥0∞) : 1 ≤ dual q := by
  unfold dual
  rw [ENNReal.one_le_inv]
  exact tsub_le_self

lemma P_dot_eq (g w : Vec d) : dotProduct g w = dotV g w := rfl

lemma P_dotV_smul_left (g w : Vec d) (c : ℝ) : dotV (c • g) w = c * dotV g w := by
  unfold dotV; rw [Finset.mul_sum]; congr 1; ext i; simp; ring

lemma P_mem_ball_of (p : ℝ≥0∞) {a : ℝ} (ha : 1 ≤ a) (hap : ENNReal.ofReal a ≤ p) {R : ℝ}
    (hR : 0 < R) (z : Vec d) (hz : nrm a z ≤ 1) : R • z ∈ ball p R := by
  show lpNorm p (R • z) ≤ R
  calc lpNorm p (R • z) ≤ nrm a (R • z) := lpNorm_le_nrm p ha hap _
    _ = |R| * nrm a z := nrm_smul (by linarith) R z
    _ ≤ R * 1 := by rw [abs_of_pos hR]; gcongr
    _ = R := mul_one R

theorem qry_lip (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF)
    (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) (hG : 0 < G) (hR : 0 < R)
    (f : Vec d → ℝ) (hobj : Objective q G f) (O : Oracle d) (hO : ValidOracle p q G R f O) :
    QryH (mkAP c d T G R δ) O (fun x => f (R • x) / (G * R)) ∧
    ∀ x y, |(fun x => f (R • x) / (G * R)) x - (fun x => f (R • x) / (G * R)) y| ≤
      nrm (mkAP c d T G R δ).sp.b (x - y) := by
  obtain ⟨ha, hab, hb2, hb1, -, hap, hbq, -⟩ := params_basic p q hpq c hc hf d T G R δ hd hT
  set a := (mkAP c d T G R δ).sp.a
  set b := (mkAP c d T G R δ).sp.b
  have hGR : 0 < G * R := mul_pos hG hR
  constructor
  · intro z hz hh
    have hzb : R • z ∈ ball p R := P_mem_ball_of p ha hap hR z hz
    obtain ⟨hv, hg, hcut⟩ := hO hh (R • z) hzb
    have hPR : (mkAP c d T G R δ).R = R := rfl
    have hPG : (mkAP c d T G R δ).G = G := rfl
    rw [hPR, hPG]
    refine ⟨by rw [hv], fun k => ?_, fun w => ?_, fun x hx => ?_⟩
    · have h1 := abs_le_lpNorm (dual q) (P_one_le_dual q) (O hh (R • z)).grad k
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / G), div_mul_eq_mul_div, one_mul,
        div_le_one hG]
      linarith
    · rw [P_dotV_smul_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / G)]
      have h1 := dot_le_dual q hpq.2.2.2 hb1 hbq (O hh (R • z)).grad w
      have h2 : |dotV (O hh (R • z)).grad w| ≤ G * nrm b w :=
        le_trans h1 (mul_le_mul_of_nonneg_right hg (nrm_nonneg _ _))
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hG]
      linarith
    · have hxb : R • x ∈ ball p R := P_mem_ball_of p ha hap hR x hx
      have h1 := hcut (R • x) hxb
      rw [P_dot_eq, ← smul_sub, dotV_smul] at h1
      rw [P_dotV_smul_left]
      show f (R • z) / (G * R) + 1 / G * dotV (O hh (R • z)).grad (x - z) ≤ f (R • x) / (G * R)
      have : f (R • z) / (G * R) + 1 / G * dotV (O hh (R • z)).grad (x - z) =
          (f (R • z) + R * dotV (O hh (R • z)).grad (x - z)) / (G * R) := by
        field_simp
      rw [this]; exact div_le_div_of_nonneg_right h1 hGR.le
  · intro x y
    simp only
    rw [← sub_div, abs_div, abs_of_pos hGR, div_le_iff₀ hGR]
    calc |f (R • x) - f (R • y)| ≤ G * lpNorm q (R • x - R • y) := hobj.2 _ _
      _ ≤ G * nrm b (R • x - R • y) := by
          gcongr; exact lpNorm_le_nrm q (by linarith) hbq _
      _ = nrm b (x - y) * (G * R) := by
          rw [← smul_sub, nrm_smul (by linarith), abs_of_pos hR]; ring

lemma P_a1_iff (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).a1 = true ↔ (mkAP c d T G R δ).sp.a = 1 := by
  have hD := P_D_pos c hc d T δ hT
  rw [P_a_eq]
  show ((mkNat c d T δ).na == (mkNat c d T δ).D) = true ↔ _
  rw [beq_iff_eq, div_eq_one_iff_eq hD.ne', Nat.cast_inj]

lemma P_exA (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hT : 2 ≤ T) :
    (mkAP c d T G R δ).a1 = false →
      (mkAP c d T G R δ).exA = 1 / ((mkAP c d T G R δ).sp.a - 1) := by
  intro h
  have hD := P_D_pos c hc d T δ hT
  have hne : (mkNat c d T δ).na ≠ (mkNat c d T δ).D := by
    intro he
    have : (mkAP c d T G R δ).a1 = true := by
      show ((mkNat c d T δ).na == (mkNat c d T δ).D) = true
      rw [he]; exact beq_self_eq_true _
    rw [h] at this; exact Bool.false_ne_true this
  rw [P_a_eq]
  show ((mkNat c d T δ).D : ℝ) / (((mkNat c d T δ).na : ℝ) - (mkNat c d T δ).D) = _
  rw [div_sub_one hD.ne', one_div_div]

lemma P_reg (T n : ℕ) (hT : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    4 * (Real.log n / (1 / (128 * ((T : ℝ) + 2) * T) *
      (((128 * (T + 2) * T) ^ 2 : ℕ) : ℝ)) + 1 / (128 * ((T : ℝ) + 2) * T)) ≤
      1 / (64 * (T : ℝ)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hlog : Real.log n ≤ T / 2 := le_trans (Real.log_le_log hn0 hnT') (P_log_half T hT0)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set A : ℝ := 128 * ((T : ℝ) + 2) * T with hA
  have hApos : 0 < A := by positivity
  have hK : (((128 * (T + 2) * T) ^ 2 : ℕ) : ℝ) = A ^ 2 := by rw [hA]; push_cast; ring
  rw [hK, show 1 / A * A ^ 2 = A by field_simp, ← add_div, mul_div_assoc',
    div_le_div_iff₀ hApos (by positivity)]
  rw [hA]; nlinarith

theorem cert_inst (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) :
    CertH (d := d) (mkAP c d T G R δ) := by
  intro n C U ell hn hcut
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hA : (0 : ℝ) < 128 * ((T : ℝ) + 2) * T := by positivity
  have hη : (mkAP c d T G R δ).etaMW = 1 / (128 * ((T : ℝ) + 2) * T) := rfl
  have hK : (mkAP c d T G R δ).K1 = (128 * (T + 2) * T) ^ 2 := rfl
  have hK0 : 0 < (mkAP c d T G R δ).K1 := by
    rw [hK]; exact pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) 2
  have hη0 : 0 < (mkAP c d T G R δ).etaMW := by rw [hη]; positivity
  have hη2 : (mkAP c d T G R δ).etaMW ≤ 1 / 2 := by
    rw [hη]; apply one_div_le_one_div_of_le (by norm_num)
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  obtain ⟨h1, h2, -, h4⟩ := cert_spec hd n hn C (mkAP c d T G R δ).sp.a (mkAP c d T G R δ).exA
    (mkAP c d T G R δ).a1 (P_a_ge_one c hc d T G R δ hT) (P_a1_iff c hc d T G R δ hT)
    (P_exA c hc d T G R δ hT) U ell (mkAP c d T G R δ).etaMW (mkAP c d T G R δ).K1 hK0 hη0 hη2
    hcut
  refine ⟨h1, h2, fun hnT => le_trans h4 ?_⟩
  have hPT : (mkAP c d T G R δ).T = T := rfl
  rw [hPT] at hnT
  have := P_reg T n hT hn hnT
  rw [hη, hK]
  change _ ≤ _ + 1 / (64 * (T : ℝ))
  linarith

theorem final_step (p q : ℝ≥0∞) (hpq : admissible p q) (c : Consts) (hc : c.WF)
    (hf : c.Fits p q) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T) (hG : 0 < G) (hR : 0 < R)
    (f : Vec d → ℝ) (hobj : Objective q G f) (best : Vec d)
    (hb : best ∈ (Ba (mkAP c d T G R δ).sp.a : Set (Vec d)))
    (hopt : ∀ x ∈ (Ba (mkAP c d T G R δ).sp.a : Set (Vec d)),
      f (R • best) / (G * R) ≤ f (R • x) / (G * R) + (mkAP c d T G R δ).eps) :
    ∀ y ∈ ball p R, f (R • best) ≤ f y + G * R * ((mkAP c d T G R δ).eps + 2 / T) := by
  intro y hy
  have ha := P_a_ge_one c hc d T G R δ hT
  have hapr := P_a_le_pr c hc d T G R δ hT
  have hprA := P_pr_sub_a c hc d T G R δ hT
  have hD := P_D_pos c hc d T δ hT
  set a := (mkAP c d T G R δ).sp.a
  set pr := c.pr
  set eps := (mkAP c d T G R δ).eps
  have hpr1 : 1 ≤ pr := hc.pr1
  have hGR : 0 < G * R := mul_pos hG hR
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set e := 1 / a - 1 / pr with he
  have he0 : 0 ≤ e := by rw [he]; linarith [one_div_le_one_div_of_le (by linarith) hapr]
  set lam := (d : ℝ) ^ (-e) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)

  have hnp : nrm pr y ≤ R := by
    rw [nrm_eq_lpNorm hpr1, P_ofReal_pr p q hpq c hf]; exact hy
  set x0 := (1 / R) • y with hx0
  have hnx0 : nrm pr x0 ≤ 1 := by
    rw [hx0, nrm_smul (by linarith), abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hR,
      mul_one]
    exact hnp
  set y' := lam • x0 with hy'
  have hy'B : y' ∈ (Ba a : Set (Vec d)) := by
    show nrm a y' ≤ 1
    have h1 := nrm_le_card ha hapr x0
    have h2 : lam * (d : ℝ) ^ (1 / a - 1 / pr) = 1 := by
      rw [hlam, Real.rpow_neg hd0.le, ← he, inv_mul_cancel₀ (by positivity)]
    rw [hy', nrm_smul (by linarith), abs_of_pos hlam0]
    calc lam * nrm a x0 ≤ lam * ((d : ℝ) ^ (1 / a - 1 / pr) * nrm pr x0) := by gcongr
      _ = nrm pr x0 := by rw [← mul_assoc, h2, one_mul]
      _ ≤ 1 := hnx0
  have hopt' := hopt y' hy'B

  have hRy' : R • y' = lam • y := by
    rw [hy', hx0, smul_smul, smul_smul]; congr 1; field_simp
  have hlip : f (R • y') ≤ f y + G * R * (1 - lam) := by
    rw [hRy']
    have h1 := hobj.2 (lam • y) y
    have hprq : ENNReal.ofReal pr ≤ q := by rw [P_ofReal_pr p q hpq c hf]; exact hpq.2.1
    have h2 := lpNorm_le_nrm q hpr1 hprq (lam • y - y)
    have h3 : lam • y - y = (lam - 1) • y := by rw [sub_smul, one_smul]
    rw [h3] at h1 h2
    rw [nrm_smul (by linarith), abs_of_nonpos (by linarith)] at h2
    have h4 : -(lam - 1) * nrm pr y ≤ (1 - lam) * R := by
      rw [neg_sub]; exact mul_le_mul_of_nonneg_left hnp (by linarith)
    have h5 := (abs_le.mp h1).2
    have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) hG.le
    linarith

  have hlamT : 1 - lam ≤ 1 / T := by
    have h1 : lam = Real.exp (Real.log d * (-e)) := by rw [hlam, Real.rpow_def_of_pos hd0]
    have h2 := Real.add_one_le_exp (Real.log d * (-e))
    have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hlogL : Real.log d ≤ (mkNat c d T δ).L := by
      have : Real.log d ≤ Real.log (2 * (d : ℝ) + 2) := Real.log_le_log hd0 (by linarith)
      exact le_trans this (Nat.le_ceil _)
    have he1 : e ≤ 1 / (mkNat c d T δ).D := by
      have : e ≤ pr - a := by
        rw [he, div_sub_div _ _ (by linarith) (by linarith), one_mul, mul_one]
        exact div_le_self (by linarith) (by nlinarith)
      linarith
    have hLD : ((mkNat c d T δ).L : ℝ) / (mkNat c d T δ).D ≤ 1 / T := by
      have hDe : ((mkNat c d T δ).D : ℝ) = c.D0 * T * (mkNat c d T δ).L := by
        rw [P_D_eq]; push_cast; ring
      have hD0 : (1 : ℝ) ≤ c.D0 := by exact_mod_cast (show 1 ≤ c.D0 by have := P_D0_ge c hc; omega)
      have hL : (0 : ℝ) < (mkNat c d T δ).L := by exact_mod_cast P_L_ge_one c d T δ
      rw [div_le_div_iff₀ hD hT0, hDe]
      have : (0 : ℝ) ≤ T * (mkNat c d T δ).L := by positivity
      nlinarith
    have h3 : e * Real.log d ≤ 1 / (mkNat c d T δ).D * (mkNat c d T δ).L :=
      mul_le_mul he1 hlogL hlogd0 (by positivity)
    rw [one_div_mul_eq_div] at h3
    rw [h1]; nlinarith
  have hb1 : f (R • best) ≤ f (R • y') + G * R * eps := by
    have := mul_le_mul_of_nonneg_left hopt' hGR.le
    rw [mul_add, mul_div_cancel₀ _ hGR.ne', mul_div_cancel₀ _ hGR.ne'] at this
    exact this
  have h2T : 1 / (T : ℝ) ≤ 2 / T := by gcongr; norm_num
  have : G * R * (1 - lam) ≤ G * R * (2 / T) :=
    mul_le_mul_of_nonneg_left (le_trans hlamT h2T) hGR.le
  nlinarith

end NSI.PHASE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.PHASE

variable {d : ℕ}

lemma C_dotV_cont (g : Vec d) : Continuous (fun x : Vec d => dotV g x) := by
  unfold dotV; fun_prop

lemma C_cutVal_cont (C : ℕ → Vec d × ℝ) (i : ℕ) : Continuous (fun x : Vec d => cutVal C i x) := by
  unfold cutVal; exact continuous_const.add (C_dotV_cont _)

lemma C_levelK_closed (P : SP) (ha : 0 < P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    IsClosed (levelK P n C h) := by
  have : levelK P n C h = {x | nrm P.a x ≤ 1} ∩ ⋂ i ∈ Finset.range n, {x | cutVal C i x ≤ h} := by
    ext x; simp [levelK]
  rw [this]
  refine IsClosed.inter (isClosed_le (nrm_continuous ha) continuous_const) ?_
  exact isClosed_biInter fun i _ => isClosed_le (C_cutVal_cont C i) continuous_const

lemma C_levelK_bdd (P : SP) (ha : 0 < P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Bornology.IsBounded (levelK P n C h) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact le_trans (abs_le_nrm ha x i) hx.1

lemma C_levelK_compact (P : SP) (ha : 0 < P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    IsCompact (levelK P n C h) :=
  Metric.isCompact_of_isClosed_isBounded (C_levelK_closed P ha n C h) (C_levelK_bdd P ha n C h)

lemma C_cutVal_comb (C : ℕ → Vec d × ℝ) (i : ℕ) (x y : Vec d) (u v : ℝ) (huv : u + v = 1) :
    cutVal C i (u • x + v • y) = u * cutVal C i x + v * cutVal C i y := by
  unfold cutVal
  rw [dotV_add, dotV_smul, dotV_smul]
  have : (C i).2 = u * (C i).2 + v * (C i).2 := by rw [← add_mul, huv, one_mul]
  linarith [this]

lemma C_levelK_convex (P : SP) (ha : 1 ≤ P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Convex ℝ (levelK P n C h) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_, fun i hi => ?_⟩
  · have := (nrm_convex (d := d) ha).2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
    simp only [smul_eq_mul] at this
    have h1 := hx.1
    have h2 := hy.1
    calc nrm P.a (u • x + v • y) ≤ u * nrm P.a x + v * nrm P.a y := this
      _ ≤ u * 1 + v * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, huv]
  · rw [C_cutVal_comb C i x y u v huv]
    have h1 := hx.2 i hi
    have h2 := hy.2 i hi
    calc u * cutVal C i x + v * cutVal C i y ≤ u * h + v * h := by gcongr
      _ = h := by rw [← add_mul, huv, one_mul]

theorem mov_inst (c : Consts) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 1 ≤ T) (Cm : ℝ)
    (hmov : MovBound ((c.qr - 1) / 2) Cm) (hLift : LiftOK (mkAP c d T G R δ).sp d T)
    (hβ : 1 + (c.qr - 1) / 2 ≤ (mkAP c d T G R δ).sp.b) (ha : 1 ≤ (mkAP c d T G R δ).sp.a)
    (hPT : (mkAP c d T G R δ).T = T) :
    MovH (d := d) (mkAP c d T G R δ)
      (Cm * (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a + 1 / 2) *
        (1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b))) := by
  intro C h j hj hne
  rw [hPT] at hne ⊢
  have ha0 : 0 < (mkAP c d T G R δ).sp.a := by linarith
  refine hmov d T hd hT _ hLift hβ (fun t => levelK (mkAP c d T G R δ).sp (j t) C h) ?_ ?_
  · intro t ht
    exact ⟨hne t ht, C_levelK_compact _ ha0 _ _ _, C_levelK_convex _ ha _ _ _,
      levelK_sub_Ba _ _ _ _⟩
  · intro t _
    exact levelK_anti _ C h (hj (Nat.le_succ t))

lemma C_slater (c : Consts) (d T : ℕ) (G R δ : ℝ) (hT : 1 ≤ T)
    (ha : 1 ≤ (mkAP c d T G R δ).sp.a) (hab : (mkAP c d T G R δ).sp.a ≤ (mkAP c d T G R δ).sp.b)
    (hLift : LiftOK (mkAP c d T G R δ).sp d T) (heps : 0 < (mkAP c d T G R δ).eps)
    (hRb : 0 < (mkAP c d T G R δ).sp.Rb) (hRb1 : (mkAP c d T G R δ).sp.Rb ≤ 1)
    (hRbR1 : (mkAP c d T G R δ).sp.Rb ≤ (mkAP c d T G R δ).sp.R1)
    (hsig : (mkAP c d T G R δ).sp.sig = (mkAP c d T G R δ).eps * (mkAP c d T G R δ).sp.Rb / 64)
    (n : ℕ) (C : ℕ → Vec d × ℝ) (l0 Γ : ℝ) (y : Vec d)
    (hCd : ∀ i < n, ∀ w, |dotV (C i).1 w| ≤ nrm (mkAP c d T G R δ).sp.b w)
    (hy : y ∈ (Ba (mkAP c d T G R δ).sp.a : Set (Vec d)))
    (hcut : ∀ i < n, cutVal C i y ≤ l0 + 9 * Γ / 64)
    (heΓ : (mkAP c d T G R δ).eps < Γ) (hΓ1 : Γ ≤ 1) :
    SlaterOK (mkAP c d T G R δ).sp n C (l0 + Γ / 4) Γ y := by
  set sp := (mkAP c d T G R δ).sp with hsp
  set eps := (mkAP c d T G R δ).eps with heps_def
  obtain ⟨h1, h2⟩ := head_tail_lift sp d T hT hLift y hy
  set u : Vec d := fun i => if sp.thr < |y i| then y i else 0 with hu
  have hΓ0 : 0 < Γ := lt_trans heps heΓ
  have hα0 : 0 ≤ 1 - Γ / 64 := by linarith
  have hab1 : |1 - Γ / 64| = 1 - Γ / 64 := abs_of_nonneg hα0
  have hsigα : sp.sig ≤ Γ / 64 * sp.Rb := by
    rw [hsig]; have := mul_le_mul_of_nonneg_right heΓ.le hRb.le; linarith
  have hsig1 : sp.sig ≤ Γ / 64 := by
    have : eps * sp.Rb ≤ eps := by nlinarith
    rw [hsig]; linarith
  have hb1 : 1 ≤ sp.b := le_trans ha hab
  have hslift : slaterLift sp Γ y = ((1 - Γ / 64) • u, (1 - Γ / 64) • (y - u)) := rfl
  have hsum : (1 - Γ / 64) • u + (1 - Γ / 64) • (y - u) = (1 - Γ / 64) • y := by
    rw [← smul_add, add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hslift]; dsimp only
    rw [nrm_smul (by norm_num), hab1]
    have : Γ / 64 * sp.Rb ≤ Γ / 64 * sp.R1 := by gcongr
    nlinarith
  · rw [hslift]; dsimp only
    rw [nrm_smul (by linarith), hab1]
    nlinarith
  · rw [hslift]; dsimp only
    rw [hsum, nrm_smul (by linarith), hab1]
    have : nrm sp.a y ≤ 1 := hy
    nlinarith
  · intro i hi
    rw [hslift]; dsimp only
    rw [hsum]
    have hcv : cutVal C i ((1 - Γ / 64) • y) = cutVal C i y - Γ / 64 * dotV (C i).1 y := by
      unfold cutVal; rw [dotV_smul]; ring
    rw [hcv]
    have hny : nrm sp.b y ≤ 1 := le_trans (nrm_anti ha hab y) hy
    have hd := hCd i hi y
    have hdy : -dotV (C i).1 y ≤ 1 := by
      have := neg_le_abs (dotV (C i).1 y); linarith
    have := hcut i hi
    nlinarith

theorem center_inst (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hG : 0 < G) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ha : 1 ≤ (mkAP c d T G R δ).sp.a) (hab : (mkAP c d T G R δ).sp.a ≤ (mkAP c d T G R δ).sp.b)
    (hLift : LiftOK (mkAP c d T G R δ).sp d T) (heps : 0 < (mkAP c d T G R δ).eps)
    (hRb : 0 < (mkAP c d T G R δ).sp.Rb) (hRb1 : (mkAP c d T G R δ).sp.Rb ≤ 1)
    (hRbR1 : (mkAP c d T G R δ).sp.Rb ≤ (mkAP c d T G R δ).sp.R1)
    (hsig : (mkAP c d T G R δ).sp.sig = (mkAP c d T G R δ).eps * (mkAP c d T G R δ).sp.Rb / 64)
    (hNs : 0 < (mkAP c d T G R δ).Ns) (hPT : (mkAP c d T G R δ).T = T) :
    CenterH (d := d) (mkAP c d T G R δ) := by
  intro n C l0 Γ y blk hn hnT hC1 hCd hy hcut heΓ hΓ1 hgood
  rw [hPT] at hnT
  have hS := C_slater c d T G R δ (by omega) ha hab hLift heps hRb hRb1 hRbR1 hsig n C l0 Γ y
    hCd hy hcut heΓ hΓ1
  set P := mkAP c d T G R δ with hP
  set h := l0 + Γ / 4 with hh
  have hb1 : 1 ≤ P.sp.b := le_trans ha hab
  have hsig0 : 0 < P.sp.sig := by rw [hsig]; positivity
  set z : Vec d := (1 / (P.Ns : ℝ)) • ∑ j ∈ Finset.range P.Ns, solveSample P.sp n C h Γ y (blk j)
    with hz
  have hcA : centerA P.sp n C h Γ y P.Ns P.theta blk = some z := by
    unfold centerA
    rw [if_neg]
    push Not
    intro j hj
    exact hgood.1 j hj
  have hzK : z ∈ levelK P.sp n C h := by
    rw [hz, Finset.smul_sum]
    apply (C_levelK_convex P.sp ha n C h).sum_mem
    · intro i _; positivity
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (P.Ns : ℝ) ≠ 0 := by exact_mod_cast hNs.ne'
      field_simp
    · intro j _
      exact (solve_feasible P.sp ha hb1 hsig0 n C h Γ y (blk j) hS).1
  refine ⟨z, hcA, ?_, hzK, ?_⟩
  · unfold clampA; rw [if_pos hzK.1]
  · have h1 : nrm P.sp.b (z - chat P.sp n C h Γ y) ≤ P.eps / 64 := hgood.2 hS
    have h2 := (chat_close c hc d T G R δ hd hT hG hR hδ hδ1 n C h Γ y hn hnT hC1 hS).2
    have : z - cK P.sp (levelK P.sp n C h) =
        (z - chat P.sp n C h Γ y) + (chat P.sp n C h Γ y - cK P.sp (levelK P.sp n C h)) := by
      abel
    rw [this]
    calc _ ≤ _ := nrm_add_le hb1 _ _
      _ ≤ P.eps / 64 + P.eps / 64 := add_le_add h1 h2
      _ = P.eps / 32 := by ring

end NSI.PHASE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI

theorem phase_spec (p q : ℝ≥0∞) (hpq : admissible p q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Cm : ℝ, 0 < Cm → ∀ c : Consts, c.WF → c.Fits p q →
      MovBound ((c.qr - 1) / 2) Cm → κ * (Cm + 1) ≤ c.cE →
      ∃ T0 : ℕ, ∀ d T : ℕ, 0 < d → T0 ≤ T → 2 ≤ T → ∀ G R δ : ℝ, 0 < G → 0 < R → 0 < δ → δ < 1 →
      ∀ f : Vec d → ℝ, Objective q G f → ∀ O : Oracle d, ValidOracle p q G R f O →
      ∀ ω : Tape, GoodRun (mkAP c d T G R δ) O ω →
      ∀ y ∈ ball p R, f (R • (aFinal c d T G R δ O ω).best) ≤
        f y + G * R * ((mkAP c d T G R δ).eps + 2 / T) := by
  refine ⟨256, by norm_num, fun Cm hCm c hc hf hmov hκ => ⟨64, fun d T hd hT0 hT G R δ hG hR hδ
    hδ1 f hobj O hO ω hgood => ?_⟩⟩
  obtain ⟨ha, hab, -, -, hβ, -, -, hLift, heps, hepsT, hRb, hRb1, hRbR1, hsig, hNs, hPT⟩ :=
    PHASE.params_basic p q hpq c hc hf d T G R δ hd hT
  obtain ⟨hph, har, hmx⟩ := PHASE.params_arith p q hpq c hc hf d T G R δ hd hT0
  obtain ⟨hB0, hB1⟩ := PHASE.bmov_bound p q hpq c hc hf Cm hCm hκ d T G R δ hd hT
  obtain ⟨hq, hl⟩ := PHASE.qry_lip p q hpq c hc hf d T G R δ hd hT hG hR f hobj O hO
  have H : PHASE.Hyp (mkAP c d T G R δ) O (fun x => f (R • x) / (G * R))
      (Cm * (T : ℝ) ^ (1 / (mkAP c d T G R δ).sp.b - 1 / (mkAP c d T G R δ).sp.a + 1 / 2) *
        (1 + Real.sqrt (L d) * Real.log (2 * (T : ℝ)) ^ (1 - 1 / (mkAP c d T G R δ).sp.b))) :=
    { ha := ha
      hab := hab
      T2 := by rw [hPT]; exact hT
      eps_pos := heps
      Bmov_nn := hB0
      Bmov_le := by rw [hPT]; exact hB1
      ph_le := by rw [hPT]; exact hph
      eps_T := by rw [hPT]; exact hepsT
      arith := by rw [hPT]; exact har
      maxit := by rw [hPT]; exact hmx
      lip := hl
      qry := hq
      cert := PHASE.cert_inst c hc d T G R δ hd hT
      center := PHASE.center_inst c hc d T G R δ hd hT hG hR hδ hδ1 ha hab hLift heps hRb hRb1
        hRbR1 hsig hNs hPT
      mov := PHASE.mov_inst c d T G R δ hd (by omega) Cm hmov hLift hβ ha hPT }
  obtain ⟨hbest, hopt⟩ := PHASE.trace_main H ω hgood
  exact PHASE.final_step p q hpq c hc hf d T G R δ hd hT hG hR f hobj _ hbest hopt

end NSI
end


