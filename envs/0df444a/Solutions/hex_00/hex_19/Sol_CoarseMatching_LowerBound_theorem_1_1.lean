-- Prove2me | solution 1 for CoarseMatching.LowerBound.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:45:49.890157+00:00
-- url     : https://prove2.me/submissions/ef9ecb10-d34d-47d6-bde8-0be1bf24e882
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_88.hex_d7.Thm_CoarseMatching_LowerBound_lemma_4_2
import Theorems.hex_b5.hex_82.Thm_CoarseMatching_LowerBound_lemma_4_3
import Theorems.hex_23.hex_7c.Thm_CoarseMatching_LowerBound_lemma_4_4

section
open Filter

namespace CoarseMatching.Dev

/-- the natural number a_N = ⌈24 N^(2ε/100)⌉ -/
noncomputable def aN (ε : ℝ) (N : ℕ) : ℕ := ⌈24 * (N : ℝ) ^ (2 * ε / 100)⌉₊

/-- the size parameter m_N, a multiple of a_N * 2^(t-1) -/
noncomputable def mN (ε : ℝ) (t : ℕ) (C : ℝ) (N : ℕ) : ℕ :=
  aN ε N * 2 ^ (t - 1) * (N / (⌈C⌉₊ * (aN ε N) ^ 3 * 2 ^ (t - 1)))

theorem aN_ge (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    24 * (N : ℝ) ^ (2 * ε / 100) ≤ (aN ε N : ℝ) := Nat.le_ceil _

namespace ArithAux

theorem ev_rpow {s : ℝ} (hs : 0 < s) (B : ℝ) : ∀ᶠ N : ℕ in atTop, B ≤ (N : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

theorem a_le (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N) :
    (aN ε N : ℝ) ≤ 25 * (N : ℝ) ^ (ε / 50) := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 50) := Real.one_le_rpow hx (by positivity)
  have h2 : (aN ε N : ℝ) < 24 * (N : ℝ) ^ (2 * ε / 100) + 1 := by
    unfold aN
    exact Nat.ceil_lt_add_one (by positivity)
  have h3 : 2 * ε / 100 = ε / 50 := by ring
  rw [h3] at h2
  linarith

theorem core (N a c K : ℕ) (hc : 0 < c) (ha : 0 < a) (hK : 0 < K) :
    ((a * K * (N / (c * a ^ 3 * K)) : ℕ) : ℝ) * ((c : ℝ) * (a : ℝ) ^ 2) ≤ N ∧
    (N : ℝ) < (((a * K * (N / (c * a ^ 3 * K)) : ℕ) : ℝ) + (a : ℝ) * (K : ℝ)) *
      ((c : ℝ) * (a : ℝ) ^ 2) := by
  have hD : 0 < c * a ^ 3 * K := by positivity
  have h1 : a * K * (N / (c * a ^ 3 * K)) * (c * a ^ 2) ≤ N := by
    calc _ = N / (c * a ^ 3 * K) * (c * a ^ 3 * K) := by ring
      _ ≤ N := Nat.div_mul_le_self _ _
  have h2 : N < (a * K * (N / (c * a ^ 3 * K)) + a * K) * (c * a ^ 2) := by
    calc N < (c * a ^ 3 * K) * (N / (c * a ^ 3 * K) + 1) := Nat.lt_mul_div_succ N hD
      _ = _ := by ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem lower (x w L M A c K : ℝ) (hc : 0 < c) (hw : 0 < w) (hA0 : 0 ≤ A) (hA : A ≤ 25 * w)
    (hK : 0 ≤ K) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hLw : L * w ^ 5 = x) (h1 : 1250 * c ≤ w ^ 3)
    (h2 : 31250 * c * K * w ^ 3 ≤ x) (h3 : x < (M + A * K) * (c * A ^ 2)) : L ≤ M := by
  by_contra h
  push_neg at h
  have hA2 : A ^ 2 ≤ 625 * w ^ 2 := by nlinarith
  have hAK : A * K ≤ 25 * w * K := mul_le_mul_of_nonneg_right hA hK
  have h4 : (M + A * K) * (c * A ^ 2) ≤ (L + 25 * w * K) * (c * (625 * w ^ 2)) := by
    apply mul_le_mul (by linarith) (by gcongr) (by positivity)
    exact add_nonneg hL0 (mul_nonneg (mul_nonneg (by norm_num) hw.le) hK)
  have h5 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg w) hL0)
  nlinarith [h3, h4, h5, hLw, h2]

end ArithAux

open ArithAux in
theorem arith (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℕ) (ht : 2 ≤ t) (C : ℝ) (hC : 0 < C)
    (m₀ : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      2 ≤ aN ε N ∧ 24 ≤ (aN ε N : ℝ) ∧ m₀ ≤ mN ε t C N ∧ 1 ≤ mN ε t C N ∧
      C * (aN ε N : ℝ) ^ 2 * (mN ε t C N : ℝ) ≤ N ∧
      (N : ℝ) ^ (ε / 100) * (N : ℝ) ^ (1 - ε) ≤ (mN ε t C N : ℝ) ^ (1 - ε / 4) ∧
      (mN ε t C N : ℝ) ^ (-4 : ℝ) < (2 : ℝ) ^ (1 - (t : ℝ)) * (1 / (4 * (N : ℝ))) := by
  have hc1 : 0 < ⌈C⌉₊ := Nat.ceil_pos.mpr hC
  have hK1 : 2 ≤ 2 ^ (t - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 := ev_rpow (s := ε / 50) (by positivity) (1250 * (⌈C⌉₊ : ℝ) + 25)
  have e2 := ev_rpow (s := 1 - 3 * ε / 50) (by linarith)
    (31250 * (⌈C⌉₊ : ℝ) * ((2 ^ (t - 1) : ℕ) : ℝ))
  have e3 := ev_rpow (s := 1 - ε / 10) (by linarith) ((m₀ : ℝ) + 1)
  have e4 := ev_rpow (s := 3 - 2 * ε / 5) (by linarith) ((2 : ℝ) ^ (t + 1) + 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (eventually_ge_atTop 1)))))
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast h5
  have hx0 : (0 : ℝ) < N := by linarith
  have haR : (24 : ℝ) ≤ aN ε N := by
    have := aN_ge ε hε0 N
    have h1' : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ε / 100) := Real.one_le_rpow hx1 (by positivity)
    linarith
  have haN : 2 ≤ aN ε N := by
    have : (2 : ℝ) ≤ aN ε N := by linarith
    exact_mod_cast this
  have hale := a_le ε hε0 N h5
  obtain ⟨hup, hlo⟩ := core N (aN ε N) ⌈C⌉₊ (2 ^ (t - 1)) hc1 (by omega) (by omega)
  have hmdef : mN ε t C N =
      aN ε N * 2 ^ (t - 1) * (N / (⌈C⌉₊ * (aN ε N) ^ 3 * 2 ^ (t - 1))) := rfl
  rw [← hmdef] at hup hlo
  have hw1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 50) := Real.one_le_rpow hx1 (by positivity)
  have hcR : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hcpos : (0 : ℝ) < ⌈C⌉₊ := by exact_mod_cast hc1
  have hKR : (2 : ℝ) ≤ ((2 ^ (t - 1) : ℕ) : ℝ) := by exact_mod_cast hK1
  have hKe : ((2 ^ (t - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (t - 1) := by push_cast; ring
  have hF1 : 1250 * (⌈C⌉₊ : ℝ) ≤ ((N : ℝ) ^ (ε / 50)) ^ 3 := by
    have := le_self_pow₀ hw1 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hw3 : ((N : ℝ) ^ (ε / 50)) ^ 3 = (N : ℝ) ^ (3 * ε / 50) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hxe : (N : ℝ) ^ (1 - 3 * ε / 50) * (N : ℝ) ^ (3 * ε / 50) = N := by
    rw [← Real.rpow_add hx0]
    have : 1 - 3 * ε / 50 + 3 * ε / 50 = 1 := by ring
    rw [this, Real.rpow_one]
  have hF2 : 31250 * (⌈C⌉₊ : ℝ) * ((2 ^ (t - 1) : ℕ) : ℝ) * ((N : ℝ) ^ (ε / 50)) ^ 3 ≤ N := by
    rw [hw3]
    calc _ ≤ (N : ℝ) ^ (1 - 3 * ε / 50) * (N : ℝ) ^ (3 * ε / 50) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = N := hxe
  have hF3 : (N : ℝ) ^ (1 - ε / 10) * ((N : ℝ) ^ (ε / 50)) ^ 5 = N := by
    have : ((N : ℝ) ^ (ε / 50)) ^ 5 = (N : ℝ) ^ (ε / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [this, ← Real.rpow_add hx0]
    have : 1 - ε / 10 + ε / 10 = 1 := by ring
    rw [this, Real.rpow_one]
  have hL0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - ε / 10) := by positivity
  have hM0 : (0 : ℝ) ≤ (mN ε t C N : ℝ) := Nat.cast_nonneg _
  have hML : (N : ℝ) ^ (1 - ε / 10) ≤ (mN ε t C N : ℝ) :=
    lower N _ _ _ (aN ε N : ℝ) (⌈C⌉₊ : ℝ) ((2 ^ (t - 1) : ℕ) : ℝ) hcpos (by linarith)
      (Nat.cast_nonneg _) hale (Nat.cast_nonneg _) hL0 hM0 hF3 hF1 hF2 hlo
  have hM1 : (m₀ : ℝ) + 1 ≤ (mN ε t C N : ℝ) := by linarith
  refine ⟨haN, haR, ?_, ?_, ?_, ?_, ?_⟩
  · have : (m₀ : ℝ) ≤ (mN ε t C N : ℝ) := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ (mN ε t C N : ℝ) := by
      have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  · calc C * (aN ε N : ℝ) ^ 2 * (mN ε t C N : ℝ)
        ≤ (⌈C⌉₊ : ℝ) * (aN ε N : ℝ) ^ 2 * (mN ε t C N : ℝ) := by gcongr
      _ = (mN ε t C N : ℝ) * ((⌈C⌉₊ : ℝ) * (aN ε N : ℝ) ^ 2) := by ring
      _ ≤ N := hup
  · calc (N : ℝ) ^ (ε / 100) * (N : ℝ) ^ (1 - ε)
        = (N : ℝ) ^ (ε / 100 + (1 - ε)) := (Real.rpow_add hx0 _ _).symm
      _ ≤ (N : ℝ) ^ ((1 - ε / 10) * (1 - ε / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith [mul_pos hε0 hε0])
      _ = ((N : ℝ) ^ (1 - ε / 10)) ^ (1 - ε / 4) := Real.rpow_mul hx0.le _ _
      _ ≤ (mN ε t C N : ℝ) ^ (1 - ε / 4) := Real.rpow_le_rpow hL0 hML (by linarith)
  · have hL4 : ((N : ℝ) ^ (1 - ε / 10)) ^ 4 = (N : ℝ) ^ (3 - 2 * ε / 5) * N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      have : (1 - ε / 10) * ((4 : ℕ) : ℝ) = (3 - 2 * ε / 5) + 1 := by push_cast; ring
      rw [this, Real.rpow_add hx0, Real.rpow_one]
    have hM4' : ((N : ℝ) ^ (1 - ε / 10)) ^ 4 ≤ (mN ε t C N : ℝ) ^ 4 :=
      pow_le_pow_left₀ hL0 hML 4
    have h22 : (2 : ℝ) ^ (t + 1) = 4 * (2 : ℝ) ^ (t - 1) := by
      have : t + 1 = (t - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    have hM4 : 4 * (N : ℝ) * (2 : ℝ) ^ (t - 1) < (mN ε t C N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right h4 hx0.le
      nlinarith
    have e : (2 : ℝ) ^ (1 - (t : ℝ)) = ((2 : ℝ) ^ (t - 1))⁻¹ := by
      rw [show (1 - (t : ℝ)) = -((t - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have e2 : (mN ε t C N : ℝ) ^ (-4 : ℝ) = ((mN ε t C N : ℝ) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hM0]
      have : (mN ε t C N : ℝ) ^ (4 : ℝ) = (mN ε t C N : ℝ) ^ 4 := by
        exact_mod_cast Real.rpow_natCast (mN ε t C N : ℝ) 4
      rw [this]
    rw [e, e2]
    have : ((2 : ℝ) ^ (t - 1))⁻¹ * (1 / (4 * (N : ℝ))) = (4 * (N : ℝ) * 2 ^ (t - 1))⁻¹ := by
      field_simp
    rw [this]
    exact inv_strictAnti₀ (by positivity) hM4

theorem a_div (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun N : ℕ => (aN ε N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h0 : Tendsto (fun N : ℕ => 25 * (N : ℝ) ^ (-(1 - ε / 50))) atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 - ε / 50) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa using this.const_mul 25
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hx]
  have := ArithAux.a_le ε hε0 N hN
  have e : (N : ℝ) ^ (-(1 - ε / 50)) * N = (N : ℝ) ^ (ε / 50) := by
    rw [show -(1 - ε / 50) = ε / 50 - 1 by ring, Real.rpow_sub_one hx.ne',
      div_mul_cancel₀ _ hx.ne']
  calc _ ≤ 25 * (N : ℝ) ^ (ε / 50) := this
    _ = _ := by rw [← e]; ring

end CoarseMatching.Dev
end

section
open Filter

namespace CoarseMatching.Dev
open CoarseMatching.LowerBound

namespace PadAux

variable {M S : ℕ}

def extColor (color : Fin M → Bool) : Fin (M + 1) → Bool :=
  fun x => if h : x.val < M then color ⟨x.val, h⟩ else false

theorem extColor_cs (color : Fin M → Bool) (a : Fin M) :
    extColor color (Fin.castSucc a) = color a := by
  simp [extColor]

def mapU : Update M → Update (M + 1)
  | Sum.inl (x, y) => Sum.inl (Fin.castSucc x, Fin.castSucc y)
  | Sum.inr (v, ns) => Sum.inr (Fin.castSucc v, ns.image Fin.castSucc)

def per (z : Fin M) : Update M → List (Update (M + 1))
  | Sum.inl (x, y) => [mapU (Sum.inl (x, y))]
  | Sum.inr (v, ns) =>
      if v = z then [Sum.inr (Fin.last M, ∅), mapU (Sum.inr (v, ns))]
      else [mapU (Sum.inr (v, ns))]

def tr (z : Fin M) (s : List (Update M)) : List (Update (M + 1)) := s.flatMap (per z)

noncomputable def mk (z : Fin M) (A : Estimator (M + 1) S) : Estimator M S where
  initial c := A.initial (extColor c)
  step c k st u :=
    (per z u).foldl (fun q v => q.bind (fun st' => A.step (extColor c) k st' v)) (PMF.pure st)
  output c st := A.output (extColor c) st

theorem foldl_bind_eq {α β : Type} (g : α → β → PMF α) (L : List β) (q : PMF α) :
    L.foldl (fun q v => q.bind (fun a => g a v)) q =
      q.bind (fun a => L.foldl (fun q v => q.bind (fun a => g a v)) (PMF.pure a)) := by
  induction L generalizing q with
  | nil => simp
  | cons u L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [PMF.pure_bind, PMF.bind_bind]
    congr 1
    funext a
    rw [ih (g a u)]

theorem states_mk (z : Fin M) (A : Estimator (M + 1) S) (p : ℕ) (color : Fin M → Bool)
    (s : List (Update M)) :
    (mk z A).states p color s = A.states p (extColor color) (tr z s) := by
  have key : ∀ (k : ℕ) (q : PMF (Memory S)),
      s.foldl (fun q u => q.bind (fun st => (mk z A).step color k st u)) q =
        (tr z s).foldl (fun q u => q.bind (fun st => A.step (extColor color) k st u)) q := by
    intro k q
    induction s generalizing q with
    | nil => simp [tr]
    | cons u s ih =>
      simp only [List.foldl_cons]
      have : q.bind (fun st => (mk z A).step color k st u) =
          (per z u).foldl (fun q v => q.bind (fun st' => A.step (extColor color) k st' v)) q := by
        rw [foldl_bind_eq (fun st' v => A.step (extColor color) k st' v)]
        rfl
      rw [this, ih]
      simp [tr, List.foldl_append]
  unfold StreamingMachine.states
  simp only [key]
  rfl

theorem mm_le_of_inj {n m : ℕ} {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin m)}
    (φ : G.edgeSet → G'.edgeSet) (hφ : Function.Injective φ)
    (hi : ∀ e f : G.edgeSet, (∃ v, v ∈ (φ e : Sym2 (Fin m)) ∧ v ∈ (φ f : Sym2 (Fin m))) →
      ∃ w, w ∈ (e : Sym2 (Fin n)) ∧ w ∈ (f : Sym2 (Fin n))) :
    mm G ≤ mm G' := by
  classical
  unfold mm CatalyticMatching.General.matchingNumber
  apply Finset.sup_le
  intro M hM
  have hM' : CatalyticMatching.General.IsMatching M := (Finset.mem_filter.1 hM).2
  have hc : (M.map ⟨φ, hφ⟩).card = M.card := Finset.card_map _
  rw [← hc]
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro v e' he' f' hf' hv hw
  rw [Finset.mem_map] at he' hf'
  obtain ⟨e, he, rfl⟩ := he'
  obtain ⟨f, hf, rfl⟩ := hf'
  obtain ⟨w, hw1, hw2⟩ := hi e f ⟨v, hv, hw⟩
  have := hM' w e he f hf hw1 hw2
  subst this
  rfl

theorem mm_eq_of_adj {M : ℕ} (G : SimpleGraph (Fin M)) (G' : SimpleGraph (Fin (M + 1)))
    (z : Fin M)
    (hadj : ∀ x y, G'.Adj x y ↔ ∃ a b, G.Adj a b ∧ x = Fin.castSucc a ∧ y = Fin.castSucc b) :
    mm G' = mm G := by
  classical
  apply le_antisymm
  · -- retraction
    let r : Fin (M + 1) → Fin M := fun x => if h : x.val < M then ⟨x.val, h⟩ else z
    have hr : ∀ a : Fin M, r (Fin.castSucc a) = a := by
      intro a; simp [r]
    have hex : ∀ e' : G'.edgeSet, ∃ e0 : G.edgeSet,
        (e' : Sym2 (Fin (M + 1))) = Sym2.map Fin.castSucc (e0 : Sym2 (Fin M)) := by
      rintro ⟨e', he'⟩
      induction e' using Sym2.ind with
      | h x y =>
        obtain ⟨a, b, hab, rfl, rfl⟩ := (hadj x y).1 he'
        exact ⟨⟨s(a, b), hab⟩, rfl⟩
    choose g hg using hex
    have hgi : ∀ e0 : G.edgeSet, ∀ e' : G'.edgeSet,
        (e' : Sym2 (Fin (M + 1))) = Sym2.map Fin.castSucc (e0 : Sym2 (Fin M)) → g e' = e0 := by
      intro e0 e' h
      have h2 := hg e'
      rw [h] at h2
      apply Subtype.ext
      exact (Sym2.map.injective (Fin.castSucc_injective M) h2).symm
    refine mm_le_of_inj g ?_ ?_
    · intro e f h
      apply Subtype.ext
      rw [hg e, hg f, h]
    · intro e f ⟨v, hv1, hv2⟩
      refine ⟨Fin.castSucc v, ?_, ?_⟩
      · rw [hg e]; exact Sym2.mem_map.2 ⟨v, hv1, rfl⟩
      · rw [hg f]; exact Sym2.mem_map.2 ⟨v, hv2, rfl⟩
  · have hmem : ∀ e : G.edgeSet,
        Sym2.map Fin.castSucc (e : Sym2 (Fin M)) ∈ G'.edgeSet := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b => exact (hadj _ _).2 ⟨a, b, he, rfl, rfl⟩
    refine mm_le_of_inj (fun e => ⟨_, hmem e⟩) ?_ ?_
    · intro e f h
      apply Subtype.ext
      exact Sym2.map.injective (Fin.castSucc_injective M) (congrArg Subtype.val h)
    · intro e f ⟨v, hv1, hv2⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hv1
      obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hv2
      have := Fin.castSucc_injective M hab
      exact ⟨a, ha, this ▸ hb⟩

theorem announces_tr (z : Fin M) (s : List (Update M)) (x y : Fin (M + 1)) :
    (∃ u ∈ tr z s, announces u x y) ↔
      ∃ a b, (∃ u ∈ s, announces u a b) ∧ x = Fin.castSucc a ∧ y = Fin.castSucc b := by
  constructor
  · rintro ⟨u, hu, hann⟩
    obtain ⟨u0, hu0, hu⟩ := List.mem_flatMap.1 hu
    rcases u0 with ⟨p, q⟩ | ⟨v, ns⟩
    · simp [per, mapU] at hu
      subst hu
      simp [announces] at hann
      exact ⟨p, q, ⟨_, hu0, by simp [announces]⟩, hann.1, hann.2⟩
    · have hu' : u = Sum.inr (Fin.last M, ∅) ∨ u = mapU (Sum.inr (v, ns)) := by
        by_cases hv : v = z
        · simpa [per, hv] using hu
        · right; simpa [per, hv] using hu
      rcases hu' with rfl | rfl
      · simp [announces] at hann
      · simp [announces, mapU] at hann
        obtain ⟨h1, b, hb, h2⟩ := hann
        exact ⟨v, b, ⟨_, hu0, by simp [announces, hb]⟩, h1, h2.symm⟩
  · rintro ⟨a, b, ⟨u, hu, hann⟩, rfl, rfl⟩
    rcases u with ⟨p, q⟩ | ⟨v, ns⟩
    · refine ⟨mapU (Sum.inl (p, q)), List.mem_flatMap.2 ⟨_, hu, by simp [per]⟩, ?_⟩
      simp [announces, mapU] at hann ⊢
      obtain ⟨rfl, rfl⟩ := hann
      simp
    · refine ⟨mapU (Sum.inr (v, ns)), List.mem_flatMap.2 ⟨_, hu, ?_⟩, ?_⟩
      · by_cases hv : v = z <;> simp [per, hv]
      · simp [announces, mapU] at hann ⊢
        obtain ⟨rfl, hb⟩ := hann
        exact ⟨rfl, hb⟩

theorem adj_tr (z : Fin M) (s : List (Update M)) (x y : Fin (M + 1)) :
    (streamGraph (tr z s)).Adj x y ↔
      ∃ a b, (streamGraph s).Adj a b ∧ x = Fin.castSucc a ∧ y = Fin.castSucc b := by
  unfold streamGraph
  simp only [SimpleGraph.fromRel_adj]
  rw [announces_tr z s x y, announces_tr z s y x]
  constructor
  · rintro ⟨hne, ⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩⟩
    · exact ⟨a, b, ⟨fun h' => hne (by rw [h']), Or.inl h⟩, rfl, rfl⟩
    · exact ⟨b, a, ⟨fun h' => hne (by rw [h']), Or.inr h⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨hne, h | h⟩, rfl, rfl⟩
    · exact ⟨fun h' => hne (Fin.castSucc_injective M h'), Or.inl ⟨a, b, h, rfl, rfl⟩⟩
    · exact ⟨fun h' => hne (Fin.castSucc_injective M h'), Or.inr ⟨b, a, h, rfl, rfl⟩⟩

theorem respects_tr (z : Fin M) (s : List (Update M)) (color : Fin M → Bool)
    (h : Respects color (streamGraph s)) :
    Respects (extColor color) (streamGraph (tr z s)) := by
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (adj_tr z s x y).1 hxy
  rw [extColor_cs, extColor_cs]
  exact h a b hab

theorem tr_edge (z : Fin M) (s : List (Update M))
    (hall : ∀ u ∈ s, ∃ x y, u = (Sum.inl (x, y) : Update M)) : tr z s = s.map mapU := by
  unfold tr
  induction s with
  | nil => simp
  | cons u s ih =>
    obtain ⟨x, y, rfl⟩ := hall u (by simp)
    simp only [List.flatMap_cons, List.map_cons, per]
    rw [ih (fun u hu => hall u (by simp [hu]))]
    rfl

theorem filterMap_edge (F : Update M → Option (Sym2 (Fin M)))
    (F' : Update (M + 1) → Option (Sym2 (Fin (M + 1))))
    (hF : ∀ x y, F (Sum.inl (x, y)) = some s(x, y))
    (hF' : ∀ x y, F' (Sum.inl (x, y)) = some s(x, y))
    (s : List (Update M))
    (hall : ∀ u ∈ s, ∃ x y, u = (Sum.inl (x, y) : Update M)) :
    (s.map mapU).filterMap F' = (s.filterMap F).map (Sym2.map Fin.castSucc) := by
  induction s with
  | nil => simp
  | cons u s ih =>
    obtain ⟨x, y, rfl⟩ := hall u (by simp)
    simp only [List.map_cons, List.filterMap_cons, mapU, hF, hF']
    rw [ih (fun u hu => hall u (by simp [hu]))]
    simp

theorem nodup_edge (F : Update M → Option (Sym2 (Fin M)))
    (F' : Update (M + 1) → Option (Sym2 (Fin (M + 1))))
    (hF : ∀ x y, F (Sum.inl (x, y)) = some s(x, y))
    (hF' : ∀ x y, F' (Sum.inl (x, y)) = some s(x, y))
    (s : List (Update M))
    (hall : ∀ u ∈ s, ∃ x y, u = (Sum.inl (x, y) : Update M))
    (h : (s.filterMap F).Nodup) : ((s.map mapU).filterMap F').Nodup := by
  rw [filterMap_edge F F' hF hF' s hall]
  exact h.map (Sym2.map.injective (Fin.castSucc_injective M))

theorem legal_edge (z : Fin M) (s : List (Update M)) (h : Legal Arrival.edge s) :
    Legal Arrival.edge (tr z s) := by
  obtain ⟨h1, h2⟩ := h
  have hall : ∀ u ∈ s, ∃ x y, u = (Sum.inl (x, y) : Update M) := by
    intro u hu
    obtain ⟨x, y, hu', _⟩ := h1 u hu
    exact ⟨x, y, hu'⟩
  rw [tr_edge z s hall]
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu
    obtain ⟨x, y, rfl, hne⟩ := h1 u0 hu0
    exact ⟨Fin.castSucc x, Fin.castSucc y, rfl, fun h' => hne (Fin.castSucc_injective M h')⟩
  · exact nodup_edge _ _ (fun x y => rfl) (fun x y => rfl) s hall h2

def perV (z : Fin M) : Fin M × Finset (Fin M) → List (Fin (M + 1) × Finset (Fin (M + 1)))
  | (v, ns) =>
      if v = z then [(Fin.last M, ∅), (Fin.castSucc v, ns.image Fin.castSucc)]
      else [(Fin.castSucc v, ns.image Fin.castSucc)]

theorem per_inr (z : Fin M) (x : Fin M × Finset (Fin M)) :
    per z (Sum.inr x) = (perV z x).map Sum.inr := by
  obtain ⟨v, ns⟩ := x
  by_cases hv : v = z <;> simp [per, perV, hv, mapU]

theorem tr_vertex (z : Fin M) (vs : List (Fin M × Finset (Fin M))) :
    tr z (vs.map Sum.inr) = (vs.flatMap (perV z)).map Sum.inr := by
  unfold tr
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext x
  exact per_inr z x

def Good : Set (Fin M) → List (Fin M × Finset (Fin M)) → Prop
  | _, [] => True
  | seen, v :: vs => (∀ x ∈ v.2, x ∈ seen) ∧ Good (insert v.1 seen) vs

theorem good_iff (vs : List (Fin M × Finset (Fin M))) (seen : Set (Fin M)) :
    (∀ i v, vs[i]? = some v → ∀ x ∈ v.2, x ∈ seen ∨ x ∈ (vs.take i).map Prod.fst) ↔
      Good seen vs := by
  induction vs generalizing seen with
  | nil => simp [Good]
  | cons w vs ih =>
    simp only [Good]
    rw [← ih]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun i v hv x hx => ?_⟩
      · have := h 0 w rfl x hx
        simpa using this
      · have := h (i + 1) v (by simpa using hv) x hx
        simp only [List.take_succ_cons, List.map_cons, List.mem_cons] at this
        rcases this with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · rintro ⟨h0, h1⟩ i v hv x hx
      cases i with
      | zero =>
        simp at hv
        subst hv
        exact Or.inl (h0 x hx)
      | succ i =>
        have := h1 i v (by simpa using hv) x hx
        simp only [List.take_succ_cons, List.map_cons, List.mem_cons]
        rcases this with h | h
        · rcases h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem good_tr (z : Fin M) (vs : List (Fin M × Finset (Fin M))) :
    ∀ (seen : Set (Fin M)) (T : Set (Fin (M + 1))), Good seen vs →
      Fin.castSucc '' seen ⊆ T → Good T (vs.flatMap (perV z)) := by
  induction vs with
  | nil => intros; trivial
  | cons w vs ih =>
    intro seen T hg hsub
    obtain ⟨v, ns⟩ := w
    obtain ⟨h0, h1⟩ := hg
    have hns : ∀ x ∈ ns.image Fin.castSucc, x ∈ T := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hsub ⟨a, h0 a ha, rfl⟩
    have hsub' : ∀ T' : Set (Fin (M + 1)), T ⊆ T' → 
        Fin.castSucc '' (insert v seen) ⊆ insert (Fin.castSucc v) T' := by
      intro T' hT
      rintro _ ⟨a, ha | ha, rfl⟩
      · rw [ha]; exact Or.inl rfl
      · exact Or.inr (hT (hsub ⟨a, ha, rfl⟩))
    by_cases hv : v = z
    · simp only [List.flatMap_cons, perV, hv, if_true, List.cons_append, List.nil_append]
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx; exact Or.inr (hns x hx)
      · exact ih _ _ h1 (by
          have := hsub' (insert (Fin.last M) T) (fun x hx => Or.inr hx)
          simpa [hv] using this)
    · simp only [List.flatMap_cons, perV, hv, if_false, List.cons_append, List.nil_append]
      refine ⟨hns, ?_⟩
      exact ih _ _ h1 (hsub' T (fun x hx => hx))

theorem perV_fst (z : Fin M) (x : Fin M × Finset (Fin M)) :
    (perV z x).map Prod.fst =
      if x.1 = z then [Fin.last M, Fin.castSucc x.1] else [Fin.castSucc x.1] := by
  obtain ⟨v, ns⟩ := x
  by_cases hv : v = z <;> simp [perV, hv]

theorem legal_vertex (z : Fin M) (s : List (Update M)) (h : Legal Arrival.vertex s) :
    Legal Arrival.vertex (tr z s) := by
  obtain ⟨vs, rfl, hnd, hall, hnb⟩ := h
  refine ⟨vs.flatMap (perV z), tr_vertex z vs, ?_, ?_, ?_⟩
  · rw [List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro x _
      rw [perV_fst]
      split_ifs
      · simp
        exact fun h => Fin.castSucc_ne_last _ h.symm
      · simp
    · have hp := List.pairwise_map.1 hnd
      refine hp.imp ?_
      intro a b hab
      simp only [Function.onFun]
      rw [perV_fst, perV_fst]
      rw [List.disjoint_left]
      intro x hx hx'
      split_ifs at hx hx' with h1 h2 h2
      · exact hab (h1.trans h2.symm)
      · simp at hx hx'
        rcases hx with rfl | rfl
        · exact Fin.castSucc_ne_last _ hx'.symm
        · exact hab (Fin.castSucc_injective M hx')
      · simp at hx hx'
        rcases hx' with rfl | rfl
        · exact Fin.castSucc_ne_last _ hx.symm
        · exact hab (Fin.castSucc_injective M hx).symm
      · simp at hx hx'
        exact hab (Fin.castSucc_injective M (hx.symm.trans hx'))
  · intro x
    rw [List.map_flatMap]
    rw [List.mem_flatMap]
    induction x using Fin.lastCases with
    | last =>
      obtain ⟨w, hw, hwz⟩ := List.mem_map.1 (hall z)
      exact ⟨w, hw, by rw [perV_fst]; simp [hwz]⟩
    | cast a =>
      obtain ⟨w, hw, hwz⟩ := List.mem_map.1 (hall a)
      exact ⟨w, hw, by rw [perV_fst]; split_ifs <;> simp [hwz]⟩
  · have hg : Good ∅ vs := (good_iff vs ∅).1 (fun i v hv x hx => Or.inr (hnb i v hv x hx))
    have hg' := good_tr z vs ∅ ∅ hg (by simp)
    intro i v hv x hx
    rcases (good_iff _ ∅).2 hg' i v hv x hx with h | h
    · exact absurd h (by simp)
    · exact h

theorem vc_eq_zero {n : ℕ} [IsEmpty (Fin n)] (G : SimpleGraph (Fin n)) : vc G = 0 := by
  classical
  unfold vc
  exact Nat.le_zero.1 (Nat.find_min' _ ⟨∅, by simp, fun a _ _ => isEmptyElim a⟩)

noncomputable def zeroMachine (n S : ℕ) : Estimator n S where
  initial _ := PMF.pure ⟨0, by positivity⟩
  step _ _ _ _ := PMF.pure ⟨0, by positivity⟩
  output _ _ := ⟨MeasureTheory.Measure.dirac (0 : ℝ), inferInstance⟩

theorem zeroMachine_law (n S p : ℕ) (color : Fin n → Bool) (s : List (Update n))
    (T : Set ℝ) (hT : MeasurableSet T) (h0 : (0 : ℝ) ∈ T) :
    (((zeroMachine n S).law p color s : MeasureTheory.ProbabilityMeasure ℝ) T : ENNReal) = 1 := by
  rw [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  show (MeasureTheory.Measure.bind ((zeroMachine n S).states p color s).toMeasure
    (fun st => ((zeroMachine n S).output color st : MeasureTheory.Measure ℝ))) T = 1
  rw [MeasureTheory.Measure.bind_apply hT (measurable_of_countable _).aemeasurable]
  have : ∀ st, (((zeroMachine n S).output color st : MeasureTheory.Measure ℝ)) T = 1 := by
    intro st
    show (MeasureTheory.Measure.dirac (0 : ℝ)) T = 1
    rw [MeasureTheory.Measure.dirac_apply' _ hT]
    simp [Set.indicator, h0]
  simp only [this]
  simp

end PadAux

theorem mm_le_vc {n : ℕ} (G : SimpleGraph (Fin n)) : mm G ≤ vc G := by
  classical
  obtain ⟨C, hC, hcov⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Finset (Fin n), C.card = k ∧
    G.IsVertexCover (C : Set (Fin n)) from
    ⟨n, Finset.univ, by simp, by simp [SimpleGraph.IsVertexCover]⟩)
  have key : ∀ e : G.edgeSet, ∃ v, v ∈ C ∧ v ∈ (e : Sym2 (Fin n)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := he
      rcases hcov hab with h | h
      · exact ⟨a, by simpa using h, by simp⟩
      · exact ⟨b, by simpa using h, by simp⟩
  choose ψ hψC hψe using key
  have : mm G ≤ C.card := by
    unfold mm CatalyticMatching.General.matchingNumber
    apply Finset.sup_le
    intro M hM
    have hM' : CatalyticMatching.General.IsMatching M := (Finset.mem_filter.1 hM).2
    apply Finset.card_le_card_of_injOn ψ
    · intro e _; exact hψC e
    · intro e he f hf h
      exact hM' (ψ e) e he f hf (hψe e) (h ▸ hψe f)
  unfold vc
  exact le_of_le_of_eq this hC

theorem correct_widen {n S : ℕ} (A : Estimator n S) (mode : Arrival) (p : ℕ) (c c' : ℝ)
    (mixed : Bool) (hc : 1 ≤ c) (hcc : c ≤ c') (h : Correct A mode p c mixed) :
    Correct A mode p c' mixed := by
  intro color s hs hr
  refine le_trans (h color s hs hr) ?_
  refine ENNReal.coe_le_coe.2 (MeasureTheory.ProbabilityMeasure.apply_mono _ ?_)
  have h0 : (0:ℝ) ≤ (if mixed then (vc (streamGraph s) : ℝ) else (mm (streamGraph s) : ℝ)) := by
    split_ifs <;> positivity
  have hm : (0:ℝ) ≤ (mm (streamGraph s) : ℝ) := by positivity
  intro x ⟨h1, h2⟩
  refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
  · apply div_le_div_of_nonneg_left hm (by linarith) hcc
  · exact mul_le_mul_of_nonneg_right hcc h0

theorem correct_false_true {n S : ℕ} (A : Estimator n S) (mode : Arrival) (p : ℕ) (c : ℝ)
    (hc : 1 ≤ c) (h : Correct A mode p c false) : Correct A mode p c true := by
  intro color s hs hr
  refine le_trans (h color s hs hr) ?_
  refine ENNReal.coe_le_coe.2 (MeasureTheory.ProbabilityMeasure.apply_mono _ ?_)
  have : (mm (streamGraph s) : ℝ) ≤ (vc (streamGraph s) : ℝ) := by
    exact_mod_cast mm_le_vc _
  intro x ⟨h1, h2⟩
  refine ⟨h1, le_trans (by simpa using h2) (mul_le_mul_of_nonneg_left this (by linarith))⟩

theorem pad (N n S : ℕ) (hn : n = N + N ∨ n = N + N + 1) (A : Estimator n S) :
    ∃ A' : Estimator (N + N) S, ∀ (mode : Arrival) (p : ℕ) (c : ℝ), 1 ≤ c →
      Correct A mode p c false → Correct A' mode p c true := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨PadAux.zeroMachine _ S, ?_⟩
    intro mode p c hc _ color s _ _
    have : IsEmpty (Fin (0 + 0)) := ⟨fun x => absurd x.2 (by omega)⟩
    have hv : vc (streamGraph s) = 0 := PadAux.vc_eq_zero _
    have hm : mm (streamGraph s) = 0 := by
      have := mm_le_vc (streamGraph s)
      omega
    rw [hv, hm]
    have := PadAux.zeroMachine_law (0 + 0) S p color s
      (Set.Icc (((0 : ℕ) : ℝ) / c) (c * ((0 : ℕ) : ℝ))) measurableSet_Icc (by simp)
    simp only [if_true]
    rw [this]
    simp only [ENNReal.ofReal_le_one]
    norm_num
  · rcases hn with rfl | rfl
    · exact ⟨A, fun mode p c hc h => correct_false_true A mode p c hc h⟩
    · let z : Fin (N + N) := ⟨0, by omega⟩
      refine ⟨PadAux.mk z A, ?_⟩
      intro mode p c hc h color s hs hr
      have hl : Legal mode (PadAux.tr z s) := by
        cases mode
        · exact PadAux.legal_edge z s hs
        · exact PadAux.legal_vertex z s hs
      have h1 := h (PadAux.extColor color) (PadAux.tr z s) hl (PadAux.respects_tr z s color hr)
      have hlaw : (PadAux.mk z A).law p color s = A.law p (PadAux.extColor color) (PadAux.tr z s) := by
        have hs := PadAux.states_mk z A p color s
        apply Subtype.ext
        simp only [StreamingMachine.law, hs]
        rfl
      have hmm : mm (streamGraph (PadAux.tr z s)) = mm (streamGraph s) :=
        PadAux.mm_eq_of_adj _ _ z (PadAux.adj_tr z s)
      rw [hmm] at h1
      refine le_trans h1 ?_
      rw [hlaw]
      refine ENNReal.coe_le_coe.2 (MeasureTheory.ProbabilityMeasure.apply_mono _ ?_)
      have : (mm (streamGraph s) : ℝ) ≤ (vc (streamGraph s) : ℝ) := by
        exact_mod_cast mm_le_vc _
      intro x ⟨h1, h2⟩
      refine ⟨h1, le_trans (by simpa using h2) (mul_le_mul_of_nonneg_left this (by linarith))⟩

end CoarseMatching.Dev
end

section
namespace CoarseMatching.Dev
open CoarseMatching.LowerBound

theorem seg_sum (l : List Bool) : ((segments l).map Prod.snd).sum = l.length := by
  induction l with
  | nil => simp [segments]
  | cons b bs ih =>
    simp only [segments]
    cases hs : segments bs with
    | nil => simp [hs] at ih ⊢; exact (List.length_eq_zero_iff.1 ih.symm)
    | cons cc cs =>
      obtain ⟨c, k⟩ := cc
      simp only [hs, List.map_cons, List.sum_cons] at ih
      by_cases hb : b = c
      · simp [hb, hs, List.length_cons] at ih ⊢; omega
      · simp [hb, hs, List.length_cons] at ih ⊢; omega

theorem exec_length (t : CaiZhuInfo.Matrix.CommunicationTree) (a b : List Bool → Bool) (h : List Bool) :
    (t.execute a b h).length = h.length + (BitTree.speakers t a b h).length := by
  induction t generalizing h with
  | leaf => simp [CaiZhuInfo.Matrix.CommunicationTree.execute, BitTree.speakers]
  | alice l r ihl ihr =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute, BitTree.speakers]
    split_ifs
    · rw [ihr]; simp; omega
    · rw [ihl]; simp; omega
  | bob l r ihl ihr =>
    simp only [CaiZhuInfo.Matrix.CommunicationTree.execute, BitTree.speakers]
    split_ifs
    · rw [ihr]; simp; omega
    · rw [ihl]; simp; omega

theorem cost_of_profile {X Y : Type} (D : X → Y → Prop) (P : Protocol X Y) (S k : ℕ)
    (h : ProfileOn D P (List.replicate k S)) : CostOn D P ((k : ℝ) * S) := by
  intro x y hxy c
  obtain ⟨hlen, hbd⟩ := h x y hxy c
  have hl : (P.history x y c).length = ((messages P x y c).map Prod.snd).sum := by
    unfold messages
    rw [seg_sum]
    unfold Protocol.history
    rw [exec_length]; simp
  have hsum : ((messages P x y c).map Prod.snd).sum ≤ k * S := by
    have := List.sum_le_card_nsmul ((messages P x y c).map Prod.snd) S (by
      intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have := hbd i
      have hik : i < k := by simpa [hlen] using hi
      simpa [List.getElem?_eq_getElem hi, hik] using this)
    simpa [hlen] using this
  rw [hl]
  exact_mod_cast hsum

end CoarseMatching.Dev
end

section
open MeasureTheory

namespace CoarseMatching.Dev
open CoarseMatching.LowerBound

def mem0_unique : Unique (Memory 0) := inferInstanceAs (Unique (Fin 1))

theorem pmf_mem0 (q q' : PMF (Memory 0)) : q = q' := by
  let _ := mem0_unique
  ext a
  have h1 := q.tsum_coe
  have h2 := q'.tsum_coe
  rw [tsum_fintype, Fintype.sum_unique] at h1 h2
  rw [Subsingleton.elim a default]; exact h1.trans h2.symm

theorem law_mem0 {n : ℕ} (A : Estimator n 0) (p : ℕ) (color : Fin n → Bool)
    (s s' : List (Update n)) : A.law p color s = A.law p color s' := by
  apply Subtype.ext
  show (A.states p color s).toMeasure.bind _ = (A.states p color s').toMeasure.bind _
  rw [pmf_mem0 (A.states p color s) (A.states p color s')]

theorem mm_zero {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ u v, ¬ G.Adj u v) : mm G = 0 := by
  classical
  unfold mm CatalyticMatching.General.matchingNumber
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro M _
  have : M = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e _
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact h u v he
  simp [this]

theorem mm_pos {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (h : G.Adj u v) : 1 ≤ mm G := by
  classical
  unfold mm CatalyticMatching.General.matchingNumber
  have hm : ({⟨s(u, v), h⟩} : Finset G.edgeSet) ∈
      Finset.univ.filter (fun M : Finset G.edgeSet => CatalyticMatching.General.IsMatching M) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w e he f hf _ _
    simp at he hf
    rw [he, hf]
  exact le_trans (by simp) (Finset.le_sup (f := Finset.card) hm)


theorem key {n : ℕ} (A : Estimator n 0) (mode : Arrival) (p : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (hcor : Correct A mode p c false) (color : Fin n → Bool) (s1 s2 : List (Update n))
    (l1 : Legal mode s1) (l2 : Legal mode s2)
    (r1 : Respects color (streamGraph s1)) (r2 : Respects color (streamGraph s2))
    (m1 : mm (streamGraph s1) = 0) (m2 : 1 ≤ mm (streamGraph s2)) : False := by
  have h1 := hcor color s1 l1 r1
  have h2 := hcor color s2 l2 r2
  simp only [Bool.false_eq_true, if_false, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h1 h2
  rw [law_mem0 A p color s1 s2] at h1
  set μ := (A.law p color s2 : MeasureTheory.Measure ℝ) with hμ
  haveI : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  rw [m1] at h1
  simp only [Nat.cast_zero, zero_div, mul_zero, Set.Icc_self] at h1
  have hm : (1 : ℝ) ≤ mm (streamGraph s2) := by exact_mod_cast m2
  have hpos : 0 < (mm (streamGraph s2) : ℝ) / c := by
    have : (0:ℝ) < c := by linarith
    positivity
  have hdis : Disjoint ({0} : Set ℝ)
      (Set.Icc ((mm (streamGraph s2) : ℝ) / c) (c * (mm (streamGraph s2) : ℝ))) := by
    rw [Set.disjoint_singleton_left]
    intro h; exact absurd h.1 (not_le.2 hpos)
  have hu := MeasureTheory.measure_union hdis measurableSet_Icc (μ := μ)
  have hle : μ {0} + μ (Set.Icc ((mm (streamGraph s2) : ℝ) / c) (c * (mm (streamGraph s2) : ℝ))) ≤ 1 := by
    rw [← hu]; exact MeasureTheory.prob_le_one
  have := add_le_add h1 h2
  have h23 : (1 : ENNReal) < ENNReal.ofReal (2/3) + ENNReal.ofReal (2/3) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact absurd (h23.trans_le this) (not_lt.2 hle)


theorem zero_space (n : ℕ) (hn : 2 ≤ n) (A : Estimator n 0) (mode : Arrival) (p : ℕ) (c : ℝ)
    (hc : 1 ≤ c) : ¬ Correct A mode p c false := by
  intro hcor
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let color : Fin n → Bool := fun v => decide (v ≠ i0)
  cases mode with
  | edge =>
    refine key A .edge p c hc hcor color [] [Sum.inl (i0, i1)] ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simp, by simp⟩
    · refine ⟨by intro u hu; simp at hu; exact ⟨i0, i1, by rw [hu], h01⟩, by simp⟩
    · intro x y hxy; simp [streamGraph, SimpleGraph.fromRel_adj, announces] at hxy
    · intro x y hxy
      simp only [streamGraph, SimpleGraph.fromRel_adj, announces, List.mem_singleton, exists_eq_left] at hxy
      obtain ⟨-, h | h⟩ := hxy
      · obtain ⟨rfl, rfl⟩ := h; simp [color, h01.symm]
      · obtain ⟨rfl, rfl⟩ := h; simp [color, h01.symm]
    · exact mm_zero _ (by intro u v hxy; simp [streamGraph, SimpleGraph.fromRel_adj, announces] at hxy)
    · exact mm_pos _ i0 i1 (by simp [streamGraph, SimpleGraph.fromRel_adj, announces, h01])
  | vertex =>
    let vs1 : List (Fin n × Finset (Fin n)) := (List.finRange n).map (fun v => (v, ∅))
    let vs2 : List (Fin n × Finset (Fin n)) :=
      (List.finRange n).map (fun v => (v, if v = i1 then {i0} else ∅))
    refine key A .vertex p c hc hcor color (vs1.map Sum.inr) (vs2.map Sum.inr) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨vs1, rfl, ?_, ?_, ?_⟩
      · simp [vs1, List.nodup_finRange, Function.comp_def]
      · intro v; simp [vs1]
      · intro i v hv; simp [vs1] at hv
        obtain ⟨w, hw, rfl⟩ := hv; simp
    · refine ⟨vs2, rfl, ?_, ?_, ?_⟩
      · simp [vs2, List.nodup_finRange, Function.comp_def]
      · intro v; simp [vs2]
      · intro i v hv
        simp [vs2] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        intro x hx
        by_cases hwi : w = i1
        · subst hwi
          simp at hx
          subst hx
          have hi : i = 1 := by
            obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.1 hw
            have := congrArg Fin.val hh
            simp [List.getElem_finRange, i1] at this
            exact this
          subst hi
          have h1 : (List.take 1 vs2).map Prod.fst = [i0] := by
            obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            subst hk
            simp [vs2, List.finRange_succ, List.take_succ, i0]
          rw [h1]; simp
        · simp [hwi] at hx
    · intro x y hxy
      simp [streamGraph, SimpleGraph.fromRel_adj, announces, vs1] at hxy
    · intro x y hxy
      simp [streamGraph, SimpleGraph.fromRel_adj, announces, vs2] at hxy
      obtain ⟨-, h | h⟩ := hxy
      · by_cases hx : x = i1
        · simp [hx] at h; subst h; simp [color, h01.symm, hx]
        · simp [hx] at h
      · by_cases hy : y = i1
        · simp [hy] at h; subst h; simp [color, h01.symm, hy]
        · simp [hy] at h
    · exact mm_zero _ (by intro u v hxy; simp [streamGraph, SimpleGraph.fromRel_adj, announces, vs1] at hxy)
    · exact mm_pos _ i1 i0 (by
        simp only [streamGraph, SimpleGraph.fromRel_adj, announces, vs2, List.mem_map]
        refine ⟨h01.symm, Or.inl ⟨Sum.inr (i1, {i0}), ⟨(i1, {i0}), ⟨i1, by simp, by simp⟩, rfl⟩, by simp⟩⟩)

end CoarseMatching.Dev
end

section
open Filter

namespace CoarseMatching.Dev
open CoarseMatching.LowerBound

/-- body of Lemma 4.4's conclusion -/
def Q4 (t : ℕ) (C : ℝ) (a m d h : ℕ) (P₀ P₁ : CountLaw d) : Prop :=
  1 ≤ d ∧ d ≤ h ∧ (h : ℝ) ≤ C*(a : ℝ)*(m : ℝ) ∧
        EquationFour (a : ℝ) P₀ P₁ ∧
        ∀ (U : Type) [Fintype U] [DecidableEq U], a*h ≤ Fintype.card U →
          ∀ π : Protocol (Finset U) (Finset U),
            π.TranscriptDetermined → OutputSentOn (HiddenInputs h d) π →
            ∃ τ : Protocol (UDInput m t) (UDInput m t),
              τ.TranscriptDetermined ∧ OutputSentOn (UDInputs m t) τ ∧
              Preserves (HiddenInputs h d) (UDInputs m t) π τ ∧
              (2 : ℝ)^(1-(t : ℝ))*hiddenGap h d P₀ P₁ π ≤ udGap m t τ

def HasQ (t : ℕ) (C : ℝ) (a m : ℕ) : Prop :=
  ∃ d h : ℕ, ∃ P₀ P₁ : CountLaw d, Q4 t C a m d h P₀ P₁

open Classical in
noncomputable def fam (ε : ℝ) (t : ℕ) (C : ℝ) (N : ℕ) : GraphParameters N :=
  if hex : HasQ t C (aN ε N) (mN ε t C N) then
    ⟨Real.sqrt ((aN ε N : ℝ) / 24), (aN ε N : ℝ), hex.choose, hex.choose_spec.choose,
      hex.choose_spec.choose_spec.choose, hex.choose_spec.choose_spec.choose_spec.choose⟩
  else ⟨1, 0, 0, 0, PMF.pure 0, PMF.pure 0⟩

theorem fam_spec (ε : ℝ) (t : ℕ) (C : ℝ) (N : ℕ) (hex : HasQ t C (aN ε N) (mN ε t C N)) :
    ∃ (d h : ℕ) (P₀ P₁ : CountLaw d),
      fam ε t C N = ⟨Real.sqrt ((aN ε N : ℝ) / 24), (aN ε N : ℝ), d, h, P₀, P₁⟩ ∧
      Q4 t C (aN ε N) (mN ε t C N) d h P₀ P₁ := by
  refine ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose, ?_, ?_⟩
  · unfold fam; rw [dif_pos hex]
  · exact hex.choose_spec.choose_spec.choose_spec.choose_spec

theorem costOn_mono {X Y : Type} (D : X → Y → Prop) (P : Protocol X Y) (L L' : ℝ)
    (h : CostOn D P L) (hl : L ≤ L') : CostOn D P L' :=
  fun x y hxy c => (h x y hxy c).trans hl

theorem core_even (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (c : ℝ) (p S : ℕ) (A : Estimator (N+N) S) (mode : Arrival),
      1 ≤ c → c ≤ (N : ℝ) ^ (ε / 100) → 1 ≤ p → (p : ℝ) ≤ (N : ℝ) ^ (ε / 100) → 1 ≤ S →
      Correct A mode p c true → (1/3 : ℝ) * (N : ℝ) ^ (1 - ε) ≤ (S : ℝ) := by
  obtain ⟨C₃, hC₃, H3⟩ := lemma_4_3
  obtain ⟨t, ht2, htC, m₀, hm₀, H3'⟩ := H3 (ε / 4) (by linarith) (by linarith)
  obtain ⟨C₄, hC₄, H4⟩ := lemma_4_4 t ht2
  obtain ⟨N₁, hN₁, Har⟩ := arith ε hε0 hε1 t ht2 C₄ hC₄ m₀
  have hHasQ : ∀ N, N₁ ≤ N → HasQ t C₄ (aN ε N) (mN ε t C₄ N) := by
    intro N hN
    obtain ⟨ha2, -, -, hm1, -, -, -⟩ := Har N hN
    exact H4 (aN ε N) (mN ε t C₄ N) ha2 hm1 (by unfold mN; exact Dvd.intro _ rfl)
  have hadm : Admissible (fam ε t C₄) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop N₁] with N hN
      obtain ⟨ha2, ha24, -, -, hCam, -, -⟩ := Har N hN
      obtain ⟨d, h, P₀, P₁, hf, hQ⟩ := fam_spec ε t C₄ N (hHasQ N hN)
      obtain ⟨hd1, hdh, hh, heq, -⟩ := hQ
      rw [hf]
      refine ⟨?_, ?_, hd1, hdh, ?_, heq⟩
      · show 1 ≤ Real.sqrt _
        rw [Real.one_le_sqrt]; linarith
      · show (aN ε N : ℝ) = 24 * Real.sqrt ((aN ε N : ℝ) / 24) ^ 2
        rw [Real.sq_sqrt (by positivity)]; ring
      · show (aN ε N : ℝ) * _ ≤ _
        have ha0 : (0:ℝ) ≤ aN ε N := by positivity
        calc (aN ε N : ℝ) * (_ : ℕ) ≤ (aN ε N : ℝ) * (C₄ * (aN ε N : ℝ) * (mN ε t C₄ N : ℝ)) :=
              mul_le_mul_of_nonneg_left hh ha0
          _ = C₄ * (aN ε N : ℝ) ^ 2 * (mN ε t C₄ N : ℝ) := by ring
          _ ≤ N := hCam
    · have := a_div ε hε0 hε1
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop N₁] with N hN
      obtain ⟨d, h, P₀, P₁, hf, -⟩ := fam_spec ε t C₄ N (hHasQ N hN)
      rw [hf]
  have H42 := lemma_4_2 (fam ε t C₄) hadm
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 H42
  refine ⟨max N₁ N₂, fun N hN c p S A mode hc1 hcN hp1 hpN hS hcor => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  by_contra hlt
  push Not at hlt
  obtain ⟨ha2, ha24, hm0, hm1, hCam, hpow, hsmall⟩ := Har N hN1
  have hex := hHasQ N hN1
  obtain ⟨d, h, P₀, P₁, hf, hQ⟩ := fam_spec ε t C₄ N hex
  obtain ⟨hd1, hdh, hh, heq, hU⟩ := hQ
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hN₁ hN1
    exact_mod_cast this
  -- the family's c dominates c
  have hcfam : c ≤ (fam ε t C₄ N).c := by
    rw [hf]
    show c ≤ Real.sqrt _
    refine hcN.trans (Real.le_sqrt_of_sq_le ?_)
    have h1 : ((N : ℝ) ^ (ε / 100)) ^ 2 = (N : ℝ) ^ (2 * ε / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    rw [h1, le_div_iff₀ (by norm_num : (0:ℝ) < 24)]
    have := aN_ge ε hε0 N
    linarith
  have hcor' := correct_widen A mode p c _ true hc1 hcfam hcor
  obtain ⟨τ, hτd, hτo, hτs, hτp, hgap⟩ := hN₂ N hN2 p S A mode hp1 hS hcor'
  have hah : (aN ε N) * h ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have ha0 : (0:ℝ) ≤ aN ε N := by positivity
    have : ((aN ε N * h : ℕ) : ℝ) ≤ N := by
      push_cast
      calc (aN ε N : ℝ) * _ ≤ (aN ε N : ℝ) * (C₄ * (aN ε N : ℝ) * (mN ε t C₄ N : ℝ)) :=
            mul_le_mul_of_nonneg_left hh ha0
        _ = C₄ * (aN ε N : ℝ) ^ 2 * (mN ε t C₄ N : ℝ) := by ring
        _ ≤ N := hCam
    exact_mod_cast this
  rw [hf] at hτo hτs hτp hgap
  dsimp only at hτo hτs hτp hgap
  obtain ⟨τ', -, -, hpres, hgapud⟩ := hU (Fin N) hah τ hτd hτo
  have hc0 := cost_of_profile _ τ S (2 * p + 1) hτp
  have hcost := hpres.1 _ hc0
  have hSN : (S : ℝ) < (1/3) * (N : ℝ) ^ (1 - ε) := hlt
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hbound : (((2 * p + 1 : ℕ) : ℝ)) * S ≤ (mN ε t C₄ N : ℝ) ^ (1 - ε / 4) := by
    have h1 : (((2 * p + 1 : ℕ) : ℝ)) ≤ 3 * (N : ℝ) ^ (ε / 100) := by
      push_cast; nlinarith
    have hS0 : (0 : ℝ) ≤ S := by positivity
    calc (((2 * p + 1 : ℕ) : ℝ)) * S ≤ (3 * (N : ℝ) ^ (ε / 100)) * S :=
          mul_le_mul_of_nonneg_right h1 hS0
      _ ≤ (3 * (N : ℝ) ^ (ε / 100)) * ((1/3) * (N : ℝ) ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left hSN.le (by positivity)
      _ = (N : ℝ) ^ (ε / 100) * (N : ℝ) ^ (1 - ε) := by ring
      _ ≤ _ := hpow
  have hud := H3' (mN ε t C₄ N) hm0 τ' (costOn_mono _ _ _ _ hcost hbound)
  have hN4 : (0 : ℝ) < 4 * N := by positivity
  have hgap' : (2 : ℝ) ^ (1 - (t : ℝ)) * (1 / (4 * (N : ℝ))) ≤
      (2 : ℝ) ^ (1 - (t : ℝ)) * hiddenGap h d P₀ P₁ τ :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  linarith

end CoarseMatching.Dev
end

section
open Filter

namespace CoarseMatching.Dev
open CoarseMatching.LowerBound

theorem rpow_n_le (n N : ℕ) (hN3 : 3 ≤ N) (hn : n ≤ 2 * N + 1) (r : ℝ) (hr : 0 ≤ r) :
    (n : ℝ) ^ (r / 2) ≤ (N : ℝ) ^ r := by
  have hN : (0 : ℝ) < N := by positivity
  have h1 : (n : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have : n ≤ N ^ 2 := by nlinarith
    rw [Real.rpow_two]; exact_mod_cast this
  calc (n : ℝ) ^ (r / 2) ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (r / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (N : ℝ) ^ r := by
        rw [← Real.rpow_mul hN.le]; congr 1; ring

end CoarseMatching.Dev

namespace CoarseMatching.LowerBound
open CoarseMatching.Dev

theorem chk_theorem_1_1 :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (c : ℝ) (p S : ℕ) (A : Estimator n S) (mode : Arrival),
          1 ≤ c → c ≤ (n : ℝ) ^ (ε/K) →
          1 ≤ p → (p : ℝ) ≤ (n : ℝ) ^ (ε/K) →
          Correct A mode p c false → b * (n : ℝ) ^ (1-ε) ≤ (S : ℝ) := by
  refine ⟨200, by norm_num, fun ε hε0 hε1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := core_even ε hε0 hε1
  refine ⟨1/9, by norm_num, 2 * N₀ + 6, fun n hn c p S A mode hc1 hcn hp1 hpn hcor => ?_⟩
  set N := n / 2 with hNdef
  have hN3 : 3 ≤ N := by omega
  have hNN₀ : N₀ ≤ N := by omega
  have hnN : n = N + N ∨ n = N + N + 1 := by omega
  have hnle : n ≤ 2 * N + 1 := by omega
  have hn2 : 2 ≤ n := by omega
  have hr : ε / 200 = (ε / 100) / 2 := by ring
  have hcN : c ≤ (N : ℝ) ^ (ε / 100) :=
    hcn.trans (by rw [hr]; exact rpow_n_le n N hN3 hnle _ (by positivity))
  have hpN : (p : ℝ) ≤ (N : ℝ) ^ (ε / 100) :=
    hpn.trans (by rw [hr]; exact rpow_n_le n N hN3 hnle _ (by positivity))
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS
    exact absurd hcor (zero_space n hn2 A mode p c hc1)
  · obtain ⟨A', hA'⟩ := pad N n S hnN A
    have h := hN₀ N hNN₀ c p S A' mode hc1 hcN hp1 hpN hS (hA' mode p c hc1 hcor)
    have hNpos : (0 : ℝ) < N := by positivity
    have hn3 : (n : ℝ) ≤ 3 * N := by
      have : n ≤ 3 * N := by omega
      exact_mod_cast this
    have hle : (n : ℝ) ^ (1 - ε) ≤ (3 * (N : ℝ)) ^ (1 - ε) :=
      Real.rpow_le_rpow (by positivity) hn3 (by linarith)
    have h3 : (3 : ℝ) ^ (1 - ε) ≤ 3 := by
      calc (3 : ℝ) ^ (1 - ε) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have hmul : (3 * (N : ℝ)) ^ (1 - ε) = 3 ^ (1 - ε) * (N : ℝ) ^ (1 - ε) :=
      Real.mul_rpow (by norm_num) hNpos.le
    have hNp : 0 ≤ (N : ℝ) ^ (1 - ε) := by positivity
    nlinarith
end CoarseMatching.LowerBound
end

theorem solution : type_of% @CoarseMatching.LowerBound.chk_theorem_1_1 := @CoarseMatching.LowerBound.chk_theorem_1_1
