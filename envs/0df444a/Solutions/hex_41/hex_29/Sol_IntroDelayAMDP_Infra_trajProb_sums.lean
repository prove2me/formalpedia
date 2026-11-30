-- Prove2me | solution 1 for IntroDelayAMDP.Infra.trajProb_sums
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:37:05.427053+00:00
-- url     : https://prove2.me/submissions/9eb81ce0-dfe1-4f64-89ff-d7b19e573ff5

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Definitions.hex_c8.hex_81.Def_IntroDelayAMDP_qFun

open IntroDelayAMDP

namespace DetAuxTP

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}

lemma sum_snoc {X : Type} [Fintype X] {m : ℕ} (F : (Fin (m + 2) → X) → ℝ) :
    ∑ t, F t = ∑ t : Fin (m + 1) → X, ∑ x : X, F (Fin.snoc t x) := by
  rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma trajProb_snoc (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ) {m : ℕ}
    (t : Fin (m + 1) → St × A) (x : St × A) :
    trajProb L P π (Fin.snoc t x : Fin (m + 2) → St × A) =
      trajProb L P π t * P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2 := by
  unfold trajProb
  rw [Fin.prod_univ_castSucc (n := m), Fin.prod_univ_castSucc (n := m + 1)]
  have h0 : (Fin.snoc t x : Fin (m + 2) → St × A) 0 = t 0 := by
    rw [show (0 : Fin (m + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  simp only [h0, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last]
  ring

omit [DecidableEq St] in
lemma swap4 (f : St → A → St → A → ℝ) :
    ∑ s, ∑ a, ∑ s', ∑ a', f s a s' a' = ∑ s', ∑ a', ∑ s, ∑ a, f s a s' a' := by
  calc _ = ∑ p : St × A, ∑ q : St × A, f p.1 p.2 q.1 q.2 := by
          rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
    _ = ∑ q : St × A, ∑ p : St × A, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]

lemma marg (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ) :
    ∀ (h : ℕ) (g : St × A → ℝ),
    ∑ t : Fin (h + 1) → St × A, trajProb L P π t * g (t (Fin.last h)) =
      ∑ s, ∑ a, occIter P π L.s0 h s * π s a * g (s, a)
  | 0, g => by
    rw [← (Equiv.funUnique (Fin 1) (St × A)).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a _
    simp [trajProb, occIter, Equiv.funUnique]
  | h + 1, g => by
    rw [sum_snoc]
    simp only [trajProb_snoc, Fin.snoc_last]
    have hin : ∀ t : Fin (h + 1) → St × A,
        (∑ x : St × A, trajProb L P π t * P (t (Fin.last h)).1 (t (Fin.last h)).2 x.1 * π x.1 x.2 * g x) =
        trajProb L P π t * (fun y : St × A => ∑ x : St × A, P y.1 y.2 x.1 * π x.1 x.2 * g x)
          (t (Fin.last h)) := by
      intro t; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    simp only [hin]
    have hm := marg L P π h (fun y => ∑ x : St × A, P y.1 y.2 x.1 * π x.1 x.2 * g x)
    simp only at hm
    rw [hm]
    simp only [occIter, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [swap4]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro s' _
    apply Finset.sum_congr rfl; intro a' _
    ring

lemma occIter_support (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) : ∀ n s, occIter P π L.s0 n s ≠ 0 → L.layer s = n
  | 0, s, h => by
    simp only [occIter] at h
    split_ifs at h with hs
    · rw [hs, L.layer_s0]
    · exact absurd rfl h
  | n + 1, s', h => by
    simp only [occIter] at h
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 : occIter P π L.s0 n s ≠ 0 := by
      intro h0; apply ha; rw [h0]; ring
    have h2 : P s a s' ≠ 0 := by
      intro h0; apply ha; rw [h0]; ring
    rw [hP.2.1 s a s' h2, occIter_support L P hP π n s h1]

lemma occIter_sum (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) : ∀ n, n < H → ∑ s, occIter P π L.s0 n s = 1
  | 0, _ => by simp [occIter]
  | n + 1, hn => by
    simp only [occIter]
    rw [Finset.sum_comm]
    rw [← occIter_sum L P hP π hπ n (by omega)]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
    by_cases h0 : occIter P π L.s0 n s = 0
    · simp [h0]
    · have hl := occIter_support L P hP π n s h0
      have : ∀ a, ∑ s', occIter P π L.s0 n s * π s a * P s a s' = occIter P π L.s0 n s * π s a := by
        intro a; rw [← Finset.mul_sum, hP.2.2 s a (by omega), mul_one]
      simp only [this, ← Finset.mul_sum, (hπ s).2, mul_one]

lemma trajProb_support (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) : ∀ (m : ℕ) (t : Fin (m + 1) → St × A), trajProb L P π t ≠ 0 →
      L.layer (t (Fin.last m)).1 = m
  | 0, t, h => by
    have : (t 0).1 = L.s0 := by
      by_contra hc; apply h; simp [trajProb, hc]
    simpa [this] using L.layer_s0
  | m + 1, t, h => by
    rw [← Fin.snoc_init_self t, trajProb_snoc] at h
    have h1 : trajProb L P π (Fin.init t) ≠ 0 := by intro h0; apply h; rw [h0]; ring
    have h2 : P (Fin.init t (Fin.last m)).1 (Fin.init t (Fin.last m)).2 (t (Fin.last (m + 1))).1 ≠ 0 := by
      intro h0; apply h; simp only [h0, mul_zero, zero_mul]
    rw [hP.2.1 _ _ _ h2, trajProb_support L P hP π m _ h1]

/-- Terminal-function iteration: `Ψ 0 g = c + g`, `Ψ (n+1) g = c + T (Ψ n g)`. -/
noncomputable def Top (P : St → A → St → ℝ) (π : St → A → ℝ) (g : St × A → ℝ) : St × A → ℝ :=
  fun y => ∑ x : St × A, P y.1 y.2 x.1 * π x.1 x.2 * g x

noncomputable def Psi (P : St → A → St → ℝ) (π : St → A → ℝ) (c : St → A → ℝ) :
    ℕ → (St × A → ℝ) → St × A → ℝ
  | 0, g => fun y => c y.1 y.2 + g y
  | n + 1, g => fun y => c y.1 y.2 + Top P π (Psi P π c n g) y

lemma Psi_succ (P : St → A → St → ℝ) (π : St → A → ℝ) (c : St → A → ℝ) :
    ∀ n g, Psi P π c (n + 1) g = Psi P π c n (Top P π (fun y => c y.1 y.2 + g y))
  | 0, g => rfl
  | n + 1, g => by
    show (fun y => c y.1 y.2 + Top P π (Psi P π c (n + 1) g) y) = _
    rw [Psi_succ P π c n g]; rfl

lemma Psi_zero (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ) (c : St → A → ℝ) :
    ∀ n y, Psi P π c n (fun _ => 0) y = c y.1 y.2 + ∑ s', P y.1 y.2 s' * valueIter P c π n s'
  | 0, y => by simp [Psi, valueIter]
  | n + 1, y => by
    simp only [Psi, Top, valueIter]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro s' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a' _
    rw [Psi_zero L P π c n (s', a')]; ring

open Classical in
/-- Main loss-to-go lemma, with a general terminal function. -/
lemma lossToGo_gen (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (c : St → A → ℝ) (s : St) (a : A) :
    ∀ (m : ℕ), m < H → ∀ (j : ℕ) (hj : j ≤ m) (g : St × A → ℝ),
      ∑ t : Fin (m + 1) → St × A, trajProb L P π t *
          (if t ⟨j, Nat.lt_succ_of_le hj⟩ = (s, a) then
            (∑ i : Fin (m + 1), (if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0)) + g (t (Fin.last m))
            else 0) =
        occIter P π L.s0 j s * π s a * Psi P π c (m - j) g (s, a)
  | 0, _, j, hj, g => by
    have hj0 : j = 0 := by omega
    subst hj0
    have := marg L P π 0 (fun y => if y = (s, a) then c y.1 y.2 + g y else 0)
    simp only at this
    rw [show (Fin.last 0 : Fin 1) = ⟨0, Nat.lt_succ_of_le hj⟩ from rfl] at this
    convert this using 1
    · apply Finset.sum_congr rfl; intro t _
      congr 1
      split_ifs with h1
      · simp
      · rfl
    · rw [Finset.sum_eq_single s, Finset.sum_eq_single a]
      · simp [Psi]
      · intro b _ hb; simp [hb]
      · simp
      · intro s'' _ hs; simp [hs]
      · simp
  | m + 1, hm, j, hj, g => by
    rw [sum_snoc]
    simp only [trajProb_snoc, Fin.snoc_last]
    rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
    · -- j ≤ m: the indicator only looks at the prefix
      have key : ∀ (t : Fin (m + 1) → St × A) (x : St × A),
          ((Fin.snoc t x : Fin (m + 2) → St × A) ⟨j, Nat.lt_succ_of_le hj⟩) =
            t ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt_succ hjm)⟩ := by
        intro t x
        rw [show (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 2)) =
          Fin.castSucc ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt_succ hjm)⟩ from rfl, Fin.snoc_castSucc]
      have hsum : ∀ (t : Fin (m + 1) → St × A) (x : St × A),
          (∑ i : Fin (m + 2), if j ≤ (i : ℕ) then
              c ((Fin.snoc t x : Fin (m + 2) → St × A) i).1 ((Fin.snoc t x : Fin (m + 2) → St × A) i).2
              else 0) =
            (∑ i : Fin (m + 1), if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) + c x.1 x.2 := by
        intro t x
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        rw [if_pos (by omega)]
      simp only [key, hsum]
      have hin : ∀ t : Fin (m + 1) → St × A,
          (∑ x : St × A, trajProb L P π t * P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2 *
            (if t ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt_succ hjm)⟩ = (s, a) then
              (∑ i : Fin (m + 1), if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) + c x.1 x.2 + g x
              else 0)) =
          trajProb L P π t *
            (if t ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt_succ hjm)⟩ = (s, a) then
              (∑ i : Fin (m + 1), if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) +
                Top P π (fun y => c y.1 y.2 + g y) (t (Fin.last m)) else 0) := by
        intro t
        by_cases ht : trajProb L P π t = 0
        · simp [ht]
        have hl := trajProb_support L P hP π m t ht
        have hrow : ∑ x : St × A, P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2 = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.mul_sum, (hπ _).2, mul_one]
          exact hP.2.2 _ _ (by omega)
        split_ifs with h1
        · simp only [Top]
          have : ∀ x : St × A, trajProb L P π t * P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 *
              π x.1 x.2 * ((∑ i : Fin (m + 1), if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) +
                c x.1 x.2 + g x) =
              trajProb L P π t * ((∑ i : Fin (m + 1), if j ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) *
                (P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2) +
                P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2 * (c x.1 x.2 + g x)) := by
            intro x; ring
          simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, hrow, mul_one]
        · simp
      simp only [hin]
      rw [lossToGo_gen L P hP π hπ c s a m (by omega) j (Nat.le_of_lt_succ hjm)]
      rw [show m + 1 - j = (m - j) + 1 by omega, Psi_succ]
    · -- j = m + 1
      have hjm' : j = m + 1 := by omega
      subst hjm'
      have hlast : (⟨m + 1, Nat.lt_succ_of_le hj⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      simp only [hlast, Fin.snoc_last]
      have hsum : ∀ (t : Fin (m + 1) → St × A) (x : St × A),
          (∑ i : Fin (m + 2), if m + 1 ≤ (i : ℕ) then
              c ((Fin.snoc t x : Fin (m + 2) → St × A) i).1 ((Fin.snoc t x : Fin (m + 2) → St × A) i).2
              else 0) = c x.1 x.2 := by
        intro t x
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.val_castSucc, Fin.val_last, le_refl, if_true]
        rw [Finset.sum_eq_zero]; · ring
        intro i _; rw [if_neg (by have := i.2; omega)]
      simp only [hsum]
      have hin : ∀ t : Fin (m + 1) → St × A,
          (∑ x : St × A, trajProb L P π t * P (t (Fin.last m)).1 (t (Fin.last m)).2 x.1 * π x.1 x.2 *
            (if x = (s, a) then c x.1 x.2 + g x else 0)) =
          trajProb L P π t * (fun y : St × A => P y.1 y.2 s * π s a * (c s a + g (s, a)))
            (t (Fin.last m)) := by
        intro t
        rw [Finset.sum_eq_single (s, a)]
        · simp only [if_true, if_pos rfl]; ring
        · intro b _ hb; simp [hb]
        · simp
      simp only [hin]
      have hm := marg L P π m (fun y : St × A => P y.1 y.2 s * π s a * (c s a + g (s, a)))
      simp only at hm
      rw [hm]
      simp only [Nat.sub_self, Psi, occIter]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro s' _
      apply Finset.sum_congr rfl; intro a' _
      ring

theorem main (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) :
    (∀ h, h < H → ∑ t : Fin (h + 1) → St × A, trajProb L P π t = 1) ∧
    (∀ h (hh : h < H) (s : St) (a : A), L.layer s = h →
      ∑ t : Fin (h + 1) → St × A, trajProb L P π t *
        (open Classical in if t (Fin.last h) = (s, a) then 1 else 0) = occ L P π s a) ∧
    (∀ m (hm : m + 1 = H) (c : St → A → ℝ) (s : St) (a : A) (hs : L.layer s ≤ m),
      ∑ t : Fin (m + 1) → St × A, trajProb L P π t *
          (open Classical in if t ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
            ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) else 0) =
        occ L P π s a * qFun L P c π s a) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    have := marg L P π h (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ← occIter_sum L P hP π hπ h hh]
    apply Finset.sum_congr rfl; intro s _
    rw [← Finset.mul_sum, (hπ s).2, mul_one]
  · intro h hh s a hs
    have := marg L P π h (fun y => if y = (s, a) then 1 else 0)
    rw [this]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single a]
    · simp [occ, occS, hs]
    · intro b _ hb; simp [hb]
    · simp
    · intro s'' _ hs'; simp [hs']
    · simp
  · intro m hm c s a hs
    have := lossToGo_gen L P hP π hπ c s a m (by omega) (L.layer s) hs (fun _ => 0)
    simp only [add_zero] at this
    rw [this, Psi_zero L P π c]
    simp only [occ, occS, qFun]
    congr 1
    congr 1
    apply Finset.sum_congr rfl; intro s' _
    by_cases h0 : P s a s' = 0
    · simp [h0]
    · have := hP.2.1 s a s' h0
      unfold vFun
      rw [show H - L.layer s' = m - L.layer s by omega]

end DetAuxTP

open Classical in
theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) :
    (∀ h, h < H → ∑ t : Fin (h + 1) → St × A, trajProb L P π t = 1) ∧
    (∀ h (hh : h < H) (s : St) (a : A), L.layer s = h →
      ∑ t : Fin (h + 1) → St × A, trajProb L P π t * (if t (Fin.last h) = (s, a) then 1 else 0) =
        occ L P π s a) ∧
    (∀ m (hm : m + 1 = H) (c : St → A → ℝ) (s : St) (a : A) (hs : L.layer s ≤ m),
      ∑ t : Fin (m + 1) → St × A, trajProb L P π t *
          (if t ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
            ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) else 0) =
        occ L P π s a * qFun L P c π s a) :=
  DetAuxTP.main L P hP π hπ
