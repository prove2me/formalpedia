-- Prove2me | Definitions.hex_75.hex_fe.Def_DetPermanentApprox_P_01_scalemath
-- name    : DetPermanentApprox_P_01_scalemath
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:18:45.562929+00:00
-- url     : https://prove2.me/theorems/75fe03bf-1284-4d9b-9448-407f77383195
-- title:
--   Phase A correctness: Bellman–Ford, successive shortest paths, scaling and rounding
-- statement:
--   Proofs of correctness for phase A (`DetPermanentApprox_Alg_Scale`): generic facts about synchronous max-product Bellman–Ford (stabilisation under a feasible potential, tight predecessors on lower levels), the invariants of the multiplicative successive-shortest-path phases (feasible potentials, augmentation, the Hall-type certificate $\operatorname{per}A=0$ on failure), the scaling guarantees $A_{ij}X_iY_j\le1$ with equality along a permutation, the identity $\operatorname{per}B=\prod_iX_i\prod_jY_j\operatorname{per}A$, and the rounding bounds $\operatorname{per}B\le\operatorname{per}C\le(1+2^{-s})\operatorname{per}B$.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Mathlib
import Definitions.hex_1d.hex_8c.Def_DetPermanentApprox_Alg_Scale

-- ===== Sol_SCALE_bf =====
section

/-! Generic facts about the synchronous max-product Bellman–Ford iteration `bfRun`. -/

namespace DetPermanentApprox.Alg.ScaleProof

open DetPermanentApprox.Alg

variable {V : Type}

/-! ### maxFold -/

theorem maxFold_cons (x : V) (L : List V) (f : V → ℝ) (b : ℝ) :
    maxFold (x :: L) f b = maxFold L f (max b (f x)) := rfl

theorem le_maxFold_base (L : List V) (f : V → ℝ) (b : ℝ) : b ≤ maxFold L f b := by
  induction L generalizing b with
  | nil => exact le_refl _
  | cons x L ih => rw [maxFold_cons]; exact (le_max_left _ _).trans (ih _)

theorem le_maxFold (L : List V) (f : V → ℝ) (b : ℝ) {u : V} (hu : u ∈ L) :
    f u ≤ maxFold L f b := by
  induction L generalizing b with
  | nil => simp at hu
  | cons x L ih =>
    rw [maxFold_cons]
    rcases List.mem_cons.1 hu with rfl | h
    · exact (le_max_right _ _).trans (le_maxFold_base _ _ _)
    · exact ih _ h

theorem maxFold_cases (L : List V) (f : V → ℝ) (b : ℝ) :
    maxFold L f b = b ∨ ∃ u ∈ L, maxFold L f b = f u := by
  induction L generalizing b with
  | nil => left; rfl
  | cons x L ih =>
    rw [maxFold_cons]
    rcases ih (max b (f x)) with h | ⟨u, hu, h⟩
    · rw [h]
      rcases le_total b (f x) with hb | hb
      · right; exact ⟨x, List.mem_cons_self .., max_eq_right hb⟩
      · left; exact max_eq_left hb
    · right; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem maxFold_le (L : List V) (f : V → ℝ) (b c : ℝ) (hb : b ≤ c) (hf : ∀ u ∈ L, f u ≤ c) :
    maxFold L f b ≤ c := by
  rcases maxFold_cases L f b with h | ⟨u, hu, h⟩
  · rw [h]; exact hb
  · rw [h]; exact hf u hu

/-! ### Bellman–Ford -/

section BF

variable (L : List V) (a : V → V → ℝ) (init : V → ℝ)

/-- values after `k` rounds -/
noncomputable abbrev D (k : ℕ) : V → ℝ := (bfRun L a init k).1
/-- levels after `k` rounds -/
noncomputable abbrev Lv (k : ℕ) : V → ℕ := (bfRun L a init k).2

theorem D_zero : D L a init 0 = init := rfl

theorem D_succ (k : ℕ) (v : V) :
    D L a init (k + 1) v = maxFold L (fun u => D L a init k u * a u v) (D L a init k v) := rfl

theorem Lv_succ (k : ℕ) (v : V) :
    Lv L a init (k + 1) v =
      if D L a init k v < D L a init (k + 1) v then k + 1 else Lv L a init k v := rfl

theorem D_mono_succ (k : ℕ) (v : V) : D L a init k v ≤ D L a init (k + 1) v := by
  rw [D_succ]; exact le_maxFold_base _ _ _

theorem D_mono {j k : ℕ} (h : j ≤ k) (v : V) : D L a init j v ≤ D L a init k v := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · exact (ih (by omega)).trans (D_mono_succ L a init k v)
    · obtain rfl : j = k + 1 := by omega
      exact le_refl _

theorem D_ge (hL : ∀ v, v ∈ L) (k : ℕ) (u v : V) :
    D L a init k u * a u v ≤ D L a init (k + 1) v := by
  rw [D_succ]; exact le_maxFold L (fun u => D L a init k u * a u v) _ (hL u)

theorem D_cases (k : ℕ) (v : V) :
    D L a init (k + 1) v = D L a init k v ∨ ∃ u, D L a init (k + 1) v = D L a init k u * a u v := by
  rw [D_succ]
  rcases maxFold_cases L (fun u => D L a init k u * a u v) (D L a init k v) with h | ⟨u, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, h⟩

theorem D_nonneg (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v) (k : ℕ) (v : V) :
    0 ≤ D L a init k v := by
  induction k generalizing v with
  | zero => exact hinit v
  | succ k ih => exact (ih v).trans (D_mono_succ L a init k v)

/-- Upper bound by a feasible potential. -/
theorem D_le_pot (ha : ∀ u v, 0 ≤ a u v) (π : V → ℝ) (c : ℝ) (hc : 0 ≤ c) (hπ : ∀ u v, π u * a u v ≤ π v)
    (hinit : ∀ v, init v ≤ c * π v) (k : ℕ) (v : V) : D L a init k v ≤ c * π v := by
  induction k generalizing v with
  | zero => exact hinit v
  | succ k ih =>
    rw [D_succ]
    apply maxFold_le _ _ _ _ (ih v)
    intro u _
    calc D L a init k u * a u v ≤ c * π u * a u v := mul_le_mul_of_nonneg_right (ih u) (ha u v)
      _ = c * (π u * a u v) := by ring
      _ ≤ c * π v := mul_le_mul_of_nonneg_left (hπ u v) hc

/-- A positive value comes from a positive source or a positive in-arc. -/
theorem D_pos_src (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v) (k : ℕ) (v : V)
    (h : 0 < D L a init k v) : 0 < init v ∨ ∃ u, 0 < a u v ∧ 0 < D L a init k u := by
  induction k generalizing v with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases D_cases L a init k v with h' | ⟨u, h'⟩
    · rw [h'] at h
      rcases ih v h with h1 | ⟨u, hu, hd⟩
      · exact Or.inl h1
      · exact Or.inr ⟨u, hu, hd.trans_le (D_mono_succ L a init k u)⟩
    · rw [h'] at h
      have hd0 := D_nonneg L a init ha hinit k u
      have ha0 := ha u v
      have h1 : 0 < D L a init k u := by
        rcases hd0.lt_or_eq with h2 | h2
        · exact h2
        · rw [← h2, zero_mul] at h; exact absurd h (lt_irrefl _)
      have h2 : 0 < a u v := by
        rcases ha0.lt_or_eq with h2 | h2
        · exact h2
        · rw [← h2, mul_zero] at h; exact absurd h (lt_irrefl _)
      exact Or.inr ⟨u, h2, h1.trans_le (D_mono_succ L a init k u)⟩

/-- A vertex without in-arcs keeps its initial value. -/
theorem D_noin (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v) (v : V) (hv : ∀ u, a u v = 0)
    (k : ℕ) : D L a init k v = init v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases D_cases L a init k v with h | ⟨u, h⟩
    · rw [h, ih]
    · apply le_antisymm
      · rw [h, hv u, mul_zero, ← ih]; exact D_nonneg L a init ha hinit k v
      · rw [← ih]; exact D_mono_succ L a init k v

/-! ### Levels -/

theorem Lv_le (k : ℕ) (v : V) : Lv L a init k v ≤ k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => rw [Lv_succ]; split_ifs <;> omega

theorem D_Lv (k : ℕ) (v : V) : D L a init (Lv L a init k v) v = D L a init k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Lv_succ]
    split_ifs with h
    · rfl
    · rw [ih]
      exact le_antisymm (D_mono_succ L a init k v) (not_lt.1 h)

theorem Lv_strict (k : ℕ) (v : V) (h1 : 1 ≤ Lv L a init k v) :
    D L a init (Lv L a init k v - 1) v < D L a init (Lv L a init k v) v := by
  induction k with
  | zero => exact absurd h1 (by simp [Lv, bfRun])
  | succ k ih =>
    rw [Lv_succ] at h1 ⊢
    split_ifs with h
    · simpa using h
    · rw [if_neg h] at h1; exact ih h1

theorem Lv_min {j k : ℕ} (hjk : j ≤ k) (v : V) (h : D L a init j v = D L a init k v) :
    Lv L a init k v ≤ j := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · have e : D L a init k v = D L a init (k + 1) v :=
        le_antisymm (D_mono_succ L a init k v)
          (h ▸ D_mono L a init (by omega : j ≤ k) v)
      rw [Lv_succ, if_neg (by rw [e]; exact lt_irrefl _)]
      exact ih (by omega) (h.trans e.symm)
    · obtain rfl : j = k + 1 := by omega
      exact Lv_le L a init _ _

theorem Lv_zero (k : ℕ) (v : V) (h : Lv L a init k v = 0) : D L a init k v = init v := by
  rw [← D_Lv L a init k v, h]; rfl

/-! ### Convergence when a feasible potential exists -/

theorem chain_step (hL : ∀ v, v ∈ L) (ha : ∀ u v, 0 ≤ a u v) {k : ℕ} (hk : 1 ≤ k) (v : V)
    (h : D L a init k v < D L a init (k + 1) v) :
    ∃ u, D L a init (k - 1) u < D L a init k u ∧ D L a init (k + 1) v = D L a init k u * a u v := by
  rcases D_cases L a init k v with h' | ⟨u, h'⟩
  · rw [h'] at h; exact absurd h (lt_irrefl _)
  · refine ⟨u, ?_, h'⟩
    by_contra hu
    have e : D L a init k u ≤ D L a init (k - 1) u := not_lt.1 hu
    have h2 := D_ge L a init hL (k - 1) u v
    rw [Nat.sub_add_cancel hk] at h2
    have : D L a init k u * a u v ≤ D L a init (k - 1) u * a u v :=
      mul_le_mul_of_nonneg_right e (ha u v)
    linarith

theorem chain (hL : ∀ v, v ∈ L) (ha : ∀ u v, 0 ≤ a u v) :
    ∀ k, 1 ≤ k → ∀ v, D L a init (k - 1) v < D L a init k v →
      ∃ f : ℕ → V, f k = v ∧ (∀ m, 1 ≤ m → m ≤ k → D L a init (m - 1) (f m) < D L a init m (f m)) ∧
        (∀ m, 1 ≤ m → m < k → D L a init (m + 1) (f (m + 1)) = D L a init m (f m) * a (f m) (f (m + 1))) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro v hv
    refine ⟨fun _ => v, rfl, ?_, ?_⟩
    · intro m h1 h2; obtain rfl : m = 1 := by omega
      exact hv
    · intro m h1 h2; omega
  | succ k hk ih =>
    intro v hv
    simp only [Nat.add_sub_cancel] at hv
    obtain ⟨u, hu, hvu⟩ := chain_step L a init hL ha hk v hv
    obtain ⟨f, hf1, hf2, hf3⟩ := ih u hu
    refine ⟨fun m => if m = k + 1 then v else f m, by simp, ?_, ?_⟩
    · intro m h1 h2
      rcases Nat.lt_or_ge m (k + 1) with h3 | h3
      · simp only [if_neg (by omega : m ≠ k + 1)]; exact hf2 m h1 (by omega)
      · obtain rfl : m = k + 1 := by omega
        simpa using hv
    · intro m h1 h2
      rcases Nat.lt_or_ge (m + 1) (k + 1) with h3 | h3
      · simp only [if_neg (by omega : m + 1 ≠ k + 1), if_neg (by omega : m ≠ k + 1)]
        exact hf3 m h1 (by omega)
      · obtain rfl : m = k := by omega
        simp only [if_pos rfl, if_neg (by omega : m ≠ m + 1), hf1]
        exact hvu

theorem converge [Fintype V] (hL : ∀ v, v ∈ L) (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v)
    (π : V → ℝ) (hπpos : ∀ v, 0 < π v) (hπ : ∀ u v, π u * a u v ≤ π v)
    {k : ℕ} (hk : Fintype.card V < k) (v : V) : D L a init (k - 1) v = D L a init k v := by
  have hmono : D L a init (k - 1) v ≤ D L a init k v := D_mono L a init (by omega) v
  by_contra hne
  have himp : D L a init (k - 1) v < D L a init k v := lt_of_le_of_ne hmono hne
  obtain ⟨f, -, hf2, hf3⟩ := chain L a init hL ha k (by omega) v himp
  -- ratio monotonicity
  have hstep : ∀ m, 1 ≤ m → m < k →
      D L a init (m + 1) (f (m + 1)) / π (f (m + 1)) ≤ D L a init m (f m) / π (f m) := by
    intro m h1 h2
    rw [hf3 m h1 h2, div_le_div_iff₀ (hπpos _) (hπpos _)]
    have hD := D_nonneg L a init ha hinit m (f m)
    calc D L a init m (f m) * a (f m) (f (m + 1)) * π (f m)
        = D L a init m (f m) * (π (f m) * a (f m) (f (m + 1))) := by ring
      _ ≤ D L a init m (f m) * π (f (m + 1)) := mul_le_mul_of_nonneg_left (hπ _ _) hD
  have hanti : ∀ i, 1 ≤ i → ∀ m, i ≤ m → m ≤ k →
      D L a init m (f m) / π (f m) ≤ D L a init i (f i) / π (f i) := by
    intro i hi m him hmk
    induction m, him using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih => exact (hstep m (by omega) (by omega)).trans (ih (by omega))
  have hcard : (Finset.univ : Finset V).card < (Finset.Icc 1 k).card := by
    simp; omega
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_Icc] at hx hy
  have key : ∀ i j, 1 ≤ i → i < j → j ≤ k → f i = f j → False := by
    intro i j hi hij hj he
    have h1 := hanti i hi j (by omega) hj
    rw [he, div_le_div_iff_of_pos_right (hπpos _)] at h1
    have h2 := D_mono L a init (by omega : i ≤ j - 1) (f j)
    have h3 := hf2 j (by omega) hj
    linarith
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key x y hx.1 h hy.2 hfxy
  · exact key y x hy.1 h hx.2 hfxy.symm

theorem fixed [Fintype V] (hL : ∀ v, v ∈ L) (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v)
    (π : V → ℝ) (hπpos : ∀ v, 0 < π v) (hπ : ∀ u v, π u * a u v ≤ π v)
    {N : ℕ} (hN : Fintype.card V ≤ N) (u v : V) : D L a init N u * a u v ≤ D L a init N v := by
  have h := D_ge L a init hL N u v
  have e := converge L a init hL ha hinit π hπpos hπ (k := N + 1) (by omega) v
  simp only [Nat.add_sub_cancel] at e
  rw [e]; exact h

theorem tight_pred [Fintype V] (hL : ∀ v, v ∈ L) (ha : ∀ u v, 0 ≤ a u v) (hinit : ∀ v, 0 ≤ init v)
    (π : V → ℝ) (hπpos : ∀ v, 0 < π v) (hπ : ∀ u v, π u * a u v ≤ π v)
    {N : ℕ} (hN : Fintype.card V ≤ N) (v : V) (h1 : 1 ≤ Lv L a init N v) :
    ∃ u, 0 < a u v ∧ 0 < D L a init N u ∧ D L a init N u * a u v = D L a init N v ∧
      Lv L a init N u < Lv L a init N v := by
  have hs := Lv_strict L a init N v h1
  have hDL := D_Lv L a init N v
  have hle := Lv_le L a init N v
  obtain ⟨m, hm⟩ : ∃ m, Lv L a init N v = m + 1 := ⟨Lv L a init N v - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at hs
  rw [hm] at hDL hle
  rcases D_cases L a init m v with h' | ⟨u, h'⟩
  · rw [h'] at hs; exact absurd hs (lt_irrefl _)
  · have hD0 := D_nonneg L a init ha hinit m v
    have hpos : 0 < D L a init (m + 1) v := hD0.trans_lt hs
    have hau : 0 < a u v := by
      rcases (ha u v).lt_or_eq with h | h
      · exact h
      · rw [h', ← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
    have hfx := fixed L a init hL ha hinit π hπpos hπ hN u v
    have hmono := D_mono L a init (by omega : m ≤ N) u
    have e1 : D L a init N u * a u v = D L a init N v := by
      apply le_antisymm hfx
      rw [← hDL, h']
      exact mul_le_mul_of_nonneg_right hmono (ha u v)
    have e2 : D L a init m u = D L a init N u := by
      apply le_antisymm hmono
      have : D L a init N u * a u v ≤ D L a init m u * a u v := by rw [e1, ← hDL, h']
      exact le_of_mul_le_mul_right this hau
    refine ⟨u, hau, ?_, e1, ?_⟩
    · have : 0 < D L a init N u * a u v := by rw [e1, ← hDL]; exact hpos
      exact pos_of_mul_pos_left this (ha u v)
    · have := Lv_min L a init (by omega : m ≤ N) u e2
      omega

end BF

end DetPermanentApprox.Alg.ScaleProof

end

-- ===== Sol_SCALE_ssp =====
section

/-! Correctness of one successive-shortest-path phase (functional level). -/

namespace DetPermanentApprox.Alg.ScaleProof

open DetPermanentApprox.Main DetPermanentApprox.Alg
open scoped BigOperators

variable {n : ℕ}

theorem mem_vlist (v : Vertex n) : v ∈ vlist n := by
  rcases v with i | j <;> simp [vlist]

theorem card_vertex_le : Fintype.card (Vertex n) ≤ 2 * n := by
  simp [Fintype.card_sum]; omega

/-- A partial matching using only positive entries. -/
def Valid (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Prop :=
  (∀ i j, M i = some j → 0 < A i j) ∧ (∀ i i' j, M i = some j → M i' = some j → i = i')

/-- Feasible multiplicative potentials for the residual graph extended by a super source
(potential `S`) and super sink (potential `T`). -/
def Feas (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (π : Vertex n → ℝ) (S T : ℝ) : Prop :=
  (∀ v, 0 < π v) ∧ (∀ u v, π u * phaseArc A M u v ≤ π v) ∧ 0 < S ∧
  (∀ i, M i = none → S ≤ π (.inl i)) ∧ (∀ i, M i ≠ none → π (.inl i) ≤ S) ∧
  (∀ j, colFree M j → π (.inr j) ≤ T) ∧ (∀ j, ¬ colFree M j → T ≤ π (.inr j))

theorem phaseArc_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (M : RowMate n)
    (u v : Vertex n) : 0 ≤ phaseArc A M u v := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp only [phaseArc] <;> (try split_ifs) <;>
    first | exact le_refl _ | exact hA _ _ | exact div_nonneg zero_le_one (hA _ _)

theorem phaseInit_nonneg (M : RowMate n) (v : Vertex n) : 0 ≤ phaseInit M v := by
  rcases v with i | j <;> simp only [phaseInit] <;> (try split_ifs) <;> norm_num

theorem phaseArc_rc {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {i j : Fin n}
    (h : M i ≠ some j) : phaseArc A M (.inl i) (.inr j) = A i j := by
  simp [phaseArc, h]

theorem phaseArc_cr {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {i j : Fin n}
    (h : M i = some j) : phaseArc A M (.inr j) (.inl i) = 1 / A i j := by
  simp [phaseArc, h]

/-- Phase values. -/
noncomputable abbrev pd (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Vertex n → ℝ :=
  (phaseBF A M).1
/-- Phase levels. -/
noncomputable abbrev pl (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Vertex n → ℕ :=
  (phaseBF A M).2

section Phase

variable {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {π : Vertex n → ℝ} {S T : ℝ}

theorem pd_eq : pd A M = D (vlist n) (phaseArc A M) (phaseInit M) (2 * n) := rfl
theorem pl_eq : pl A M = Lv (vlist n) (phaseArc A M) (phaseInit M) (2 * n) := rfl

theorem pd_nonneg (hA : ∀ i j, 0 ≤ A i j) (v : Vertex n) : 0 ≤ pd A M v :=
  D_nonneg _ _ _ (phaseArc_nonneg hA M) (phaseInit_nonneg M) _ v

theorem pd_fixed (hA : ∀ i j, 0 ≤ A i j) (hF : Feas A M π S T) (u v : Vertex n) :
    pd A M u * phaseArc A M u v ≤ pd A M v :=
  fixed (vlist n) _ _ mem_vlist (phaseArc_nonneg hA M) (phaseInit_nonneg M) π hF.1 hF.2.1
    card_vertex_le u v

theorem pd_bound (hA : ∀ i j, 0 ≤ A i j) (hF : Feas A M π S T) (v : Vertex n) :
    pd A M v ≤ (1 / S) * π v := by
  obtain ⟨hπ, hfe, hS, hfree, -, -, -⟩ := hF
  refine D_le_pot _ _ _ (phaseArc_nonneg hA M) π (1 / S) (by positivity) hfe ?_ _ v
  intro w
  rcases w with i | j
  · simp only [phaseInit]
    split_ifs with h
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ hS, one_mul]; exact hfree i h
    · have := hπ (.inl i); positivity
  · simp only [phaseInit]; have := hπ (.inr j); positivity

theorem pd_free_row (hA : ∀ i j, 0 ≤ A i j) {i : Fin n} (h : M i = none) :
    pd A M (.inl i) = 1 := by
  rw [pd_eq, D_noin _ _ _ (phaseArc_nonneg hA M) (phaseInit_nonneg M)]
  · simp [phaseInit, h]
  · intro u
    rcases u with i' | j
    · rfl
    · simp [phaseArc, h]

theorem pd_row_le_one (hA : ∀ i j, 0 ≤ A i j) (hF : Feas A M π S T) (i : Fin n) :
    pd A M (.inl i) ≤ 1 := by
  rcases h : M i with _ | j
  · rw [pd_free_row hA h]
  · have h1 := pd_bound hA hF (.inl i)
    have h2 := hF.2.2.2.2.1 i (by simp [h])
    have hS := hF.2.2.1
    calc pd A M (.inl i) ≤ (1 / S) * π (.inl i) := h1
      _ ≤ (1 / S) * S := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 := by field_simp

theorem pd_pos_lev (hA : ∀ i j, 0 ≤ A i j) {v : Vertex n} (hv : phaseInit M v = 0)
    (hpos : 0 < pd A M v) : 1 ≤ pl A M v := by
  by_contra h
  have h0 : pl A M v = 0 := by omega
  have := Lv_zero _ _ _ _ _ h0
  rw [← pd_eq] at this
  rw [this, hv] at hpos
  exact lt_irrefl _ hpos

theorem pd_matched_row (hA : ∀ i j, 0 ≤ A i j) (hV : Valid A M) (hF : Feas A M π S T)
    {i j : Fin n} (h : M i = some j) (hpos : 0 < pd A M (.inl i)) :
    pd A M (.inr j) * (1 / A i j) = pd A M (.inl i) ∧ pl A M (.inr j) < pl A M (.inl i) := by
  have hl := pd_pos_lev hA (by simp [phaseInit, h]) hpos
  obtain ⟨u, hu, -, hdu, hlu⟩ := tight_pred (vlist n) (phaseArc A M) (phaseInit M) mem_vlist
    (phaseArc_nonneg hA M) (phaseInit_nonneg M) π hF.1 hF.2.1 card_vertex_le (.inl i) hl
  rcases u with i' | j'
  · simp [phaseArc] at hu
  · by_cases hj : M i = some j'
    · rw [h] at hj
      obtain rfl := Option.some_injective _ hj
      rw [phaseArc_cr h] at hdu
      exact ⟨hdu, hlu⟩
    · simp [phaseArc, hj] at hu

/-! ### predRow -/

theorem predRow_spec {d : Vertex n → ℝ} {lev : Vertex n → ℕ} {c r : Fin n}
    (h : predRow A M d lev c = some r) :
    M r ≠ some c ∧ 0 < A r c ∧ d (.inl r) * A r c = d (.inr c) ∧ lev (.inl r) < lev (.inr c) := by
  have := List.find?_some h
  simpa using this

theorem predRow_exists (hA : ∀ i j, 0 ≤ A i j) (hF : Feas A M π S T) {c : Fin n}
    (hc : 0 < pd A M (.inr c)) : ∃ r, predRow A M (pd A M) (pl A M) c = some r := by
  have hl := pd_pos_lev hA (by simp [phaseInit]) hc
  obtain ⟨u, hu, -, hdu, hlu⟩ := tight_pred (vlist n) (phaseArc A M) (phaseInit M) mem_vlist
    (phaseArc_nonneg hA M) (phaseInit_nonneg M) π hF.1 hF.2.1 card_vertex_le (.inr c) hl
  rcases u with r | j'
  · have hne : M r ≠ some c := by
      intro h; simp [phaseArc, h] at hu
    rw [phaseArc_rc hne] at hu hdu
    rcases hfind : predRow A M (pd A M) (pl A M) c with _ | r'
    · exfalso
      unfold predRow at hfind
      rw [List.find?_eq_none] at hfind
      have := hfind r (List.mem_finRange r)
      simp only [decide_eq_true_eq] at this
      exact this ⟨hne, hu, hdu, hlu⟩
    · exact ⟨r', rfl⟩
  · simp [phaseArc] at hu

/-! ### The backward walk -/

/-- Properties of the augmenting walk ending at column `c`. -/
def Good (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ) (lev : Vertex n → ℕ)
    (π : Vertex n → ℝ) (K : ℝ) (c : Fin n) (W : List (Fin n × Fin n)) : Prop :=
  (∃ r, (r, c) ∈ W) ∧
  (∀ rx ∈ W, M rx.1 ≠ some rx.2 ∧ 0 < A rx.1 rx.2 ∧ d (.inl rx.1) * A rx.1 rx.2 = d (.inr rx.2) ∧
     lev (.inr rx.2) ≤ lev (.inr c) ∧ lev (.inl rx.1) < lev (.inr c) ∧
     π (.inl rx.1) * K ≤ d (.inl rx.1) ∧ π (.inr rx.2) * K ≤ d (.inr rx.2)) ∧
  (∀ rx ∈ W, ∀ c', M rx.1 = some c' → (∃ r', (r', c') ∈ W) ∧ d (.inl rx.1) * A rx.1 c' = d (.inr c')) ∧
  (∀ rx ∈ W, rx.2 = c ∨ ∃ r' ∈ W.map Prod.fst, M r' = some rx.2) ∧
  (W.map Prod.fst).Nodup ∧ (W.map Prod.snd).Nodup

theorem walk_good (hA : ∀ i j, 0 ≤ A i j) (hV : Valid A M) (hF : Feas A M π S T) (K : ℝ)
    (hK : 0 ≤ K) : ∀ f c, 0 < pd A M (.inr c) → pl A M (.inr c) < 2 * f →
      π (.inr c) * K ≤ pd A M (.inr c) →
      Good A M (pd A M) (pl A M) π K c (walk A M (pd A M) (pl A M) f c) := by
  intro f
  induction f with
  | zero => intro c _ h; omega
  | succ f ih =>
    intro c hc hlev hπc
    obtain ⟨r, hpred⟩ := predRow_exists hA hF hc
    obtain ⟨hne, hArc, hdr, hlr⟩ := predRow_spec hpred
    have hfeas := hF.2.1 (.inl r) (.inr c)
    rw [phaseArc_rc hne] at hfeas
    have hπr : π (.inl r) * K ≤ pd A M (.inl r) := by
      have h1 : π (.inl r) * K * A r c ≤ pd A M (.inl r) * A r c := by
        rw [hdr]
        calc π (.inl r) * K * A r c = (π (.inl r) * A r c) * K := by ring
          _ ≤ π (.inr c) * K := mul_le_mul_of_nonneg_right hfeas hK
          _ ≤ _ := hπc
      exact le_of_mul_le_mul_right h1 hArc
    have hrpos : 0 < pd A M (.inl r) := by
      have : 0 < pd A M (.inl r) * A r c := by rw [hdr]; exact hc
      exact pos_of_mul_pos_left this hArc.le
    have hhead : ∀ rx : Fin n × Fin n, rx = (r, c) →
        M rx.1 ≠ some rx.2 ∧ 0 < A rx.1 rx.2 ∧ pd A M (.inl rx.1) * A rx.1 rx.2 = pd A M (.inr rx.2) ∧
        pl A M (.inr rx.2) ≤ pl A M (.inr c) ∧ pl A M (.inl rx.1) < pl A M (.inr c) ∧
        π (.inl rx.1) * K ≤ pd A M (.inl rx.1) ∧ π (.inr rx.2) * K ≤ pd A M (.inr rx.2) := by
      rintro rx rfl
      exact ⟨hne, hArc, hdr, le_refl _, hlr, hπr, hπc⟩
    rcases hMr : M r with _ | c'
    · have hw : walk A M (pd A M) (pl A M) (f + 1) c = [(r, c)] := by
        simp only [walk, hpred, hMr]
      rw [hw]
      refine ⟨⟨r, List.mem_singleton_self _⟩, ?_, ?_, ?_, by simp, by simp⟩
      · intro rx hrx; exact hhead rx (List.mem_singleton.1 hrx)
      · intro rx hrx c' hc'
        rw [List.mem_singleton.1 hrx] at hc'
        simp [hMr] at hc'
      · intro rx hrx; left; rw [List.mem_singleton.1 hrx]
    · have hw : walk A M (pd A M) (pl A M) (f + 1) c =
          (r, c) :: walk A M (pd A M) (pl A M) f c' := by
        simp only [walk, hpred, hMr]
      rw [hw]
      have hA' := hV.1 r c' hMr
      obtain ⟨hback, hlc'⟩ := pd_matched_row hA hV hF hMr hrpos
      have hdc' : pd A M (.inl r) * A r c' = pd A M (.inr c') := by
        rw [← hback]; field_simp
      have hc'pos : 0 < pd A M (.inr c') := by rw [← hdc']; positivity
      have hfb := hF.2.1 (.inr c') (.inl r)
      rw [phaseArc_cr hMr] at hfb
      have hπc' : π (.inr c') * K ≤ pd A M (.inr c') := by
        have h1 : π (.inr c') ≤ π (.inl r) * A r c' := by
          rw [mul_one_div, div_le_iff₀ hA'] at hfb; exact hfb
        rw [← hdc']
        calc π (.inr c') * K ≤ π (.inl r) * A r c' * K := mul_le_mul_of_nonneg_right h1 hK
          _ = (π (.inl r) * K) * A r c' := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hπr hA'.le
      obtain ⟨⟨r0, hr0⟩, h1, h2, h3, h4, h5⟩ :=
        ih c' hc'pos (by omega) hπc'
      refine ⟨⟨r, List.mem_cons_self ..⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro rx hrx
        rcases List.mem_cons.1 hrx with h | h
        · exact hhead rx h
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 rx h
          exact ⟨a1, a2, a3, by omega, by omega, a6, a7⟩
      · intro rx hrx c'' hc''
        rcases List.mem_cons.1 hrx with h | h
        · subst h
          simp only [hMr, Option.some.injEq] at hc''
          subst hc''
          exact ⟨⟨r0, List.mem_cons_of_mem _ hr0⟩, hdc'⟩
        · obtain ⟨⟨r', hr'⟩, e⟩ := h2 rx h c'' hc''
          exact ⟨⟨r', List.mem_cons_of_mem _ hr'⟩, e⟩
      · intro rx hrx
        rcases List.mem_cons.1 hrx with h | h
        · left; rw [h]
        · right
          rcases h3 rx h with e | ⟨r', hr', e⟩
          · exact ⟨r, by simp, by rw [hMr, e]⟩
          · exact ⟨r', by simp [hr'], e⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, h4⟩
        intro hmem
        dsimp only at hmem
        obtain ⟨rx, hrx, e⟩ := List.mem_map.1 hmem
        have := (h1 rx hrx).2.2.2.2.1
        rw [e] at this
        omega
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, h5⟩
        intro hmem
        dsimp only at hmem
        obtain ⟨rx, hrx, e⟩ := List.mem_map.1 hmem
        have := (h1 rx hrx).2.2.2.1
        rw [e] at this
        omega

end Phase

/-! ### Augmentation -/

theorem augment_cons (M : RowMate n) (rc : Fin n × Fin n) (W : List (Fin n × Fin n)) :
    augment M (rc :: W) = augment (Function.update M rc.1 (some rc.2)) W := rfl

theorem augment_not_mem (W : List (Fin n × Fin n)) :
    ∀ (M : RowMate n) r, r ∉ W.map Prod.fst → augment M W r = M r := by
  induction W with
  | nil => intro M r _; rfl
  | cons rc W ih =>
    intro M r hr
    rw [augment_cons, ih _ r (fun h => hr (List.mem_cons_of_mem _ h))]
    rw [Function.update_of_ne]
    intro e; apply hr; rw [e]; simp

theorem augment_mem (W : List (Fin n × Fin n)) (hnd : (W.map Prod.fst).Nodup) :
    ∀ (M : RowMate n) r x, (r, x) ∈ W → augment M W r = some x := by
  induction W with
  | nil => intro M r x h; simp at h
  | cons rc W ih =>
    intro M r x h
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [augment_cons]
    rcases List.mem_cons.1 h with e | e
    · subst e
      rw [augment_not_mem W _ _ hnd.1]; simp
    · exact ih hnd.2 _ r x e

/-! ### chooseCol -/

open Classical in
/-- The fold step of `chooseCol`. -/
noncomputable def chooseStep (M : RowMate n) (d : Vertex n → ℝ) (best : Option (Fin n)) (j : Fin n) :
    Option (Fin n) :=
  if colFree M j ∧ 0 < d (.inr j) ∧
      (match best with | none => True | some b => d (.inr b) < d (.inr j))
  then some j else best

theorem chooseCol_eq (M : RowMate n) (d : Vertex n → ℝ) :
    chooseCol M d = (List.finRange n).foldl (chooseStep M d) none := rfl

/-- Invariant of the fold. -/
def ChooseInv (M : RowMate n) (d : Vertex n → ℝ) (best : Option (Fin n)) (P : Fin n → Prop) : Prop :=
  (best = none → ∀ j, P j → colFree M j → d (.inr j) ≤ 0) ∧
  (∀ b, best = some b → colFree M b ∧ 0 < d (.inr b) ∧ ∀ j, P j → colFree M j → d (.inr j) ≤ d (.inr b))

theorem chooseInv_step (M : RowMate n) (d : Vertex n → ℝ) (best : Option (Fin n)) (P : Fin n → Prop)
    (h : ChooseInv M d best P) (j : Fin n) :
    ChooseInv M d (chooseStep M d best j) (fun x => P x ∨ x = j) := by
  obtain ⟨h1, h2⟩ := h
  unfold chooseStep
  split_ifs with hc
  · obtain ⟨hcf, hcp, hcm⟩ := hc
    refine ⟨fun h => by simp at h, ?_⟩
    intro b hb
    simp only [Option.some.injEq] at hb
    subst hb
    refine ⟨hcf, hcp, ?_⟩
    rintro x (hx | rfl) hxf
    · rcases hbest : best with _ | b'
      · exact (h1 hbest x hx hxf).trans hcp.le
      · rw [hbest] at hcm
        exact ((h2 b' hbest).2.2 x hx hxf).trans hcm.le
    · exact le_refl _
  · refine ⟨?_, ?_⟩
    · intro hb x hx hxf
      rcases hx with hx | rfl
      · exact h1 hb x hx hxf
      · rw [hb] at hc
        simp only [and_true] at hc
        by_contra hneg
        exact hc ⟨hxf, lt_of_not_ge hneg⟩
    · intro b hb
      obtain ⟨hb1, hb2, hb3⟩ := h2 b hb
      refine ⟨hb1, hb2, ?_⟩
      rintro x (hx | rfl) hxf
      · exact hb3 x hx hxf
      · rw [hb] at hc
        by_contra hneg
        exact hc ⟨hxf, hb2.trans (lt_of_not_ge hneg), lt_of_not_ge hneg⟩

theorem chooseInv_fold (M : RowMate n) (d : Vertex n → ℝ) (l : List (Fin n)) :
    ∀ (best : Option (Fin n)) (P : Fin n → Prop), ChooseInv M d best P →
      ChooseInv M d (l.foldl (chooseStep M d) best) (fun x => P x ∨ x ∈ l) := by
  induction l with
  | nil =>
    intro best P h
    simpa using h
  | cons j l ih =>
    intro best P h
    have := ih _ _ (chooseInv_step M d best P h j)
    rw [List.foldl_cons]
    refine ⟨fun hb x hx hxf => this.1 hb x ?_ hxf, fun b hb => ?_⟩
    · rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.1 hx with e | e
        · exact Or.inl (Or.inr e)
        · exact Or.inr e
    · obtain ⟨a1, a2, a3⟩ := this.2 b hb
      refine ⟨a1, a2, fun x hx hxf => a3 x ?_ hxf⟩
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.1 hx with e | e
        · exact Or.inl (Or.inr e)
        · exact Or.inr e

theorem chooseCol_spec (M : RowMate n) (d : Vertex n → ℝ) :
    (chooseCol M d = none → ∀ j, colFree M j → d (.inr j) ≤ 0) ∧
    (∀ t, chooseCol M d = some t →
      colFree M t ∧ 0 < d (.inr t) ∧ ∀ j, colFree M j → d (.inr j) ≤ d (.inr t)) := by
  have h := chooseInv_fold M d (List.finRange n) none (fun _ => False)
    ⟨fun _ j hj => hj.elim, fun b hb => by simp at hb⟩
  rw [← chooseCol_eq] at h
  refine ⟨fun hn j hj => h.1 hn j (Or.inr (List.mem_finRange j)) hj, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 t ht
  exact ⟨a1, a2, fun j hj => a3 j (Or.inr (List.mem_finRange j)) hj⟩

end DetPermanentApprox.Alg.ScaleProof

end

-- ===== Sol_SCALE_phase =====
section

/-! One SSP phase preserves the potential invariant; a failed phase certifies `per A = 0`. -/

namespace DetPermanentApprox.Alg.ScaleProof

open DetPermanentApprox.Main DetPermanentApprox.Alg
open scoped BigOperators

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {π : Vertex n → ℝ} {S T : ℝ}

theorem phase_step (hA : ∀ i j, 0 ≤ A i j) (hV : Valid A M) (hF : Feas A M π S T)
    {M' : RowMate n} (h : phase A M = some M') :
    Valid A M' ∧ (∃ π' S' T', Feas A M' π' S' T') ∧ (∀ j, ¬ colFree M j → ¬ colFree M' j) ∧
      ∃ t, colFree M t ∧ ¬ colFree M' t ∧ ∀ j, ¬ colFree M' j → j = t ∨ ¬ colFree M j := by
  unfold phase at h
  rcases hc : chooseCol M (pd A M) with _ | t
  · simp only [hc] at h; exact absurd h (by simp)
  simp only [hc, Option.some.injEq] at h
  subst h
  obtain ⟨htf, htpos, htmax⟩ := (chooseCol_spec M (pd A M)).2 t hc
  obtain ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ := hF
  set d := pd A M with hd
  set D := d (.inr t) with hD
  have hTt : π (.inr t) ≤ T := hcf t htf
  have hT : 0 < T := (hπpos _).trans_le hTt
  set K := D / T with hK
  have hKpos : 0 < K := div_pos htpos hT
  have hπt : π (.inr t) * K ≤ d (.inr t) := by
    rw [hK, ← hD, mul_div_assoc', div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_right hTt htpos.le |>.trans_eq (by ring)
  have hlev : pl A M (.inr t) < 2 * (n + 1) := by
    have := Lv_le (vlist n) (phaseArc A M) (phaseInit M) (2 * n) (.inr t)
    rw [← pl_eq] at this; omega
  set W := walk A M (pd A M) (pl A M) (n + 1) t with hW
  obtain ⟨⟨r1, hr1⟩, G1, G2, G3, G4, G5⟩ :=
    walk_good hA hV ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ K hKpos.le (n + 1) t htpos hlev hπt
  set M' := augment M W with hM'
  have hmem : ∀ r x, (r, x) ∈ W → M' r = some x := fun r x h => augment_mem W G4 M r x h
  have hnot : ∀ r, r ∉ W.map Prod.fst → M' r = M r := fun r h => augment_not_mem W M r h
  have hrow : ∀ r, r ∈ W.map Prod.fst → ∃ x, (r, x) ∈ W := by
    intro r hr
    obtain ⟨rx, hrx, e⟩ := List.mem_map.1 hr
    exact ⟨rx.2, by rw [← e]; exact hrx⟩
  have hrowmem : ∀ r x, (r, x) ∈ W → r ∈ W.map Prod.fst := fun r x h => List.mem_map.2 ⟨_, h, rfl⟩
  -- colFree transfers
  have hA2 : ∀ j, colFree M' j → colFree M j := by
    intro j hj i hi
    by_cases hr : i ∈ W.map Prod.fst
    · obtain ⟨x, hx⟩ := hrow i hr
      obtain ⟨⟨r', hr'⟩, -⟩ := G2 (i, x) hx j hi
      exact hj r' (hmem r' j hr')
    · exact hj i (by rw [hnot i hr]; exact hi)
  have htM' : ¬ colFree M' t := fun hf => hf r1 (hmem r1 t hr1)
  have hA3 : ∀ j, ¬ colFree M' j → j = t ∨ ¬ colFree M j := by
    intro j hj
    unfold colFree at hj
    push Not at hj
    obtain ⟨i, hi⟩ := hj
    by_cases hr : i ∈ W.map Prod.fst
    · obtain ⟨x, hx⟩ := hrow i hr
      rw [hmem i x hx, Option.some.injEq] at hi
      subst hi
      rcases G3 (i, x) hx with e | ⟨r', -, e⟩
      · exact Or.inl e
      · exact Or.inr fun hf => hf r' e
    · rw [hnot i hr] at hi
      exact Or.inr fun hf => hf i hi
  -- validity
  have hVal : Valid A M' := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases hr : i ∈ W.map Prod.fst
      · obtain ⟨x, hx⟩ := hrow i hr
        rw [hmem i x hx, Option.some.injEq] at hij
        subst hij
        exact (G1 (i, x) hx).2.1
      · rw [hnot i hr] at hij; exact hV.1 i j hij
    · have key : ∀ i i' j, i ∈ W.map Prod.fst → i' ∉ W.map Prod.fst → M' i = some j →
          M' i' = some j → False := by
        intro i i' j hi hi' hij hi'j
        obtain ⟨x, hx⟩ := hrow i hi
        rw [hmem i x hx, Option.some.injEq] at hij
        subst hij
        rw [hnot i' hi'] at hi'j
        rcases G3 (i, x) hx with e | ⟨r', hr', e⟩
        · have e' : x = t := e
          rw [e'] at hi'j; exact htf i' hi'j
        · obtain rfl := hV.2 r' i' x e hi'j
          exact hi' hr'
      intro i i' j hij hi'j
      by_cases hr : i ∈ W.map Prod.fst <;> by_cases hr' : i' ∈ W.map Prod.fst
      · obtain ⟨x, hx⟩ := hrow i hr
        obtain ⟨x', hx'⟩ := hrow i' hr'
        rw [hmem i x hx, Option.some.injEq] at hij
        rw [hmem i' x' hx', Option.some.injEq] at hi'j
        subst hij; subst hi'j
        have := List.inj_on_of_nodup_map G5 hx hx' rfl
        simp only [Prod.mk.injEq] at this
        exact this.1
      · exact (key i i' j hr hr' hij hi'j).elim
      · exact (key i' i j hr' hr hi'j hij).elim
      · rw [hnot i hr] at hij; rw [hnot i' hr'] at hi'j
        exact hV.2 i i' j hij hi'j
  -- new potentials
  set π' : Vertex n → ℝ := fun v => max (d v) (π v * K) with hπ'
  have hπ'pos : ∀ v, 0 < π' v := fun v => lt_max_of_lt_right (mul_pos (hπpos v) hKpos)
  have hold : ∀ u v, π' u * phaseArc A M u v ≤ π' v := by
    intro u v
    have ha := phaseArc_nonneg hA M u v
    simp only [hπ']
    rw [max_mul_of_nonneg _ _ ha]
    apply max_le_max (pd_fixed hA ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ u v)
    calc π u * K * phaseArc A M u v = (π u * phaseArc A M u v) * K := by ring
      _ ≤ π v * K := mul_le_mul_of_nonneg_right (hfe u v) hKpos.le
  have hπ'eq : ∀ v, π v * K ≤ d v → π' v = d v := fun v h => max_eq_left h
  have hfe' : ∀ u v, π' u * phaseArc A M' u v ≤ π' v := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [phaseArc, mul_zero]; exact (hπ'pos _).le
    · by_cases hij : M' i = some j'
      · simp only [phaseArc, hij, if_true, mul_zero]; exact (hπ'pos _).le
      · rw [phaseArc_rc hij]
        by_cases hm : M i = some j'
        · have hr : i ∈ W.map Prod.fst := by
            by_contra hr; rw [hnot i hr] at hij; exact hij hm
          obtain ⟨x, hx⟩ := hrow i hr
          obtain ⟨⟨r', hr'⟩, e⟩ := G2 (i, x) hx j' hm
          rw [hπ'eq _ (G1 (i, x) hx).2.2.2.2.2.1, hπ'eq _ (G1 (r', j') hr').2.2.2.2.2.2]
          exact e.le
        · have := hold (.inl i) (.inr j')
          rw [phaseArc_rc hm] at this; exact this
    · by_cases hij : M' i' = some j
      · rw [phaseArc_cr hij]
        by_cases hm : M i' = some j
        · have := hold (.inr j) (.inl i')
          rw [phaseArc_cr hm] at this; exact this
        · have hr : i' ∈ W.map Prod.fst := by
            by_contra hr; rw [hnot i' hr] at hij; exact hm hij
          obtain ⟨x, hx⟩ := hrow i' hr
          rw [hmem i' x hx, Option.some.injEq] at hij
          subst hij
          obtain ⟨-, hApos, e, -, -, h6, h7⟩ := G1 (i', x) hx
          rw [hπ'eq _ h6, hπ'eq _ h7, hd]
          simp only at e hApos ⊢
          rw [← e]
          field_simp
          exact le_refl _
      · simp only [phaseArc, hij, if_false, mul_zero]; exact (hπ'pos _).le
    · simp only [phaseArc, mul_zero]; exact (hπ'pos _).le
  -- bounds
  have hDT : S * D ≤ T := by
    have := pd_bound hA ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ (.inr t)
    rw [← hd, ← hD] at this
    have h2 : S * D ≤ π (.inr t) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hS] at this; linarith
    linarith
  refine ⟨hVal, ⟨π', 1, D, hπ'pos, hfe', one_pos, ?_, ?_, ?_, ?_⟩,
    fun j hj hf => hj (hA2 j hf), t, htf, htM', hA3⟩
  · intro i hi
    have hr : i ∉ W.map Prod.fst := by
      intro hr; obtain ⟨x, hx⟩ := hrow i hr; rw [hmem i x hx] at hi; simp at hi
    rw [hnot i hr] at hi
    have := pd_free_row hA hi
    rw [← hd] at this
    exact this.symm.le.trans (le_max_left _ _)
  · intro i hi
    apply max_le (pd_row_le_one hA ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ i)
    by_cases hr : i ∈ W.map Prod.fst
    · obtain ⟨x, hx⟩ := hrow i hr
      exact (G1 (i, x) hx).2.2.2.2.2.1.trans
        (pd_row_le_one hA ⟨hπpos, hfe, hS, hfree, hmatched, hcf, hcm⟩ i)
    · rw [hnot i hr] at hi
      have h1 := hmatched i hi
      rw [hK, mul_div_assoc', div_le_one hT]
      calc π (.inl i) * D ≤ S * D := mul_le_mul_of_nonneg_right h1 htpos.le
        _ ≤ T := hDT
  · intro j hj
    have hjM := hA2 j hj
    apply max_le (htmax j hjM)
    have h1 := hcf j hjM
    rw [hK, mul_div_assoc', div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_right h1 htpos.le |>.trans_eq (by ring)
  · intro j hj
    rcases hA3 j hj with rfl | hjM
    · exact le_max_left _ _
    · have h1 := hcm j hjM
      refine le_trans ?_ (le_max_right _ _)
      rw [hK, mul_div_assoc', le_div_iff₀ hT]
      exact (mul_le_mul_of_nonneg_left h1 htpos.le).trans_eq (by ring)

theorem phase_fail (hA : ∀ i j, 0 ≤ A i j) (hV : Valid A M) (hF : Feas A M π S T)
    (hfr : ∃ i, M i = none) (h : phase A M = none) : A.permanent = 0 := by
  classical
  unfold phase at h
  rcases hc : chooseCol M (pd A M) with _ | t
  swap
  · simp only [hc] at h; exact absurd h (by simp)
  have hnone := (chooseCol_spec M (pd A M)).1 hc
  set R := Finset.univ.filter (fun i => 0 < pd A M (.inl i)) with hR
  set J := Finset.univ.filter (fun j => 0 < pd A M (.inr j)) with hJ
  obtain ⟨r0, hr0⟩ := hfr
  have hr0R : r0 ∈ R := by simp [hR, pd_free_row hA hr0]
  have hRJ : ∀ i ∈ R, ∀ j, 0 < A i j → j ∈ J := by
    intro i hi j hij
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : M i = some j
    · have := (pd_matched_row hA hV hF hm hi).1
      rw [← this] at hi
      exact pos_of_mul_pos_left hi (by positivity)
    · have := pd_fixed hA hF (.inl i) (.inr j)
      rw [phaseArc_rc hm] at this
      exact (mul_pos hi hij).trans_le this
  have hJR : ∀ j ∈ J, ∃ i, M i = some j ∧ i ∈ R := by
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hnf : ¬ colFree M j := fun hf => absurd (hnone j hf) (not_le.2 hj)
    unfold colFree at hnf
    push Not at hnf
    obtain ⟨i, hi⟩ := hnf
    refine ⟨i, hi, ?_⟩
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
    have := pd_fixed hA hF (.inr j) (.inl i)
    rw [phaseArc_cr hi] at this
    exact (mul_pos hj (by have := hV.1 i j hi; positivity)).trans_le this
  have hcard : J.card < R.card := by
    let g : Fin n → Fin n := fun j => if h : ∃ i, M i = some j then Classical.choose h else r0
    have hg : ∀ j ∈ J, M (g j) = some j ∧ g j ∈ R := by
      intro j hj
      obtain ⟨i, hi, hiR⟩ := hJR j hj
      have hex : ∃ i, M i = some j := ⟨i, hi⟩
      have e1 : g j = Classical.choose hex := dif_pos hex
      have e2 := Classical.choose_spec hex
      rw [e1]
      refine ⟨e2, ?_⟩
      rw [hV.2 _ _ _ e2 hi]; exact hiR
    have hle : J.card ≤ (R.erase r0).card := by
      apply Finset.card_le_card_of_injOn g
      · intro j hj
        obtain ⟨h1, h2⟩ := hg j hj
        refine Finset.mem_erase.2 ⟨?_, h2⟩
        intro e; rw [e, hr0] at h1; simp at h1
      · intro j hj j' hj' e
        have h1 := (hg j hj).1
        have h2 := (hg j' hj').1
        rw [e, h2] at h1
        exact (Option.some_injective _ h1).symm
    rw [Finset.card_erase_of_mem hr0R] at hle
    have : 0 < R.card := Finset.card_pos.2 ⟨r0, hr0R⟩
    omega
  unfold Matrix.permanent
  apply Finset.sum_eq_zero
  intro τ _
  by_contra hne
  have hall : ∀ i, 0 < A (τ i) i := by
    intro i
    by_contra h0
    apply hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact le_antisymm (not_lt.1 h0) (hA _ _)
  have : R.card ≤ J.card := by
    apply Finset.card_le_card_of_injOn τ.symm
    · intro i hi
      apply hRJ i hi
      have := hall (τ.symm i)
      simpa using this
    · intro x _ y _ e; exact τ.symm.injective e
  omega

/-! ### The loop -/

/-- Number of matched columns. -/
noncomputable def numMatched (M : RowMate n) : ℕ :=
  (Finset.univ.filter (fun j => ¬ colFree M j)).card

theorem numMatched_le (M : RowMate n) : numMatched M ≤ n := by
  unfold numMatched
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem free_row_of_lt (hV : Valid A M) (h : numMatched M < n) : ∃ i, M i = none := by
  by_contra hall
  push Not at hall
  have hf : ∀ i, M i = some ((M i).getD i) := by
    intro i; rcases hi : M i with _ | j
    · exact absurd hi (hall i)
    · rfl
  have : (Finset.univ : Finset (Fin n)).card ≤ numMatched M := by
    apply Finset.card_le_card_of_injOn (fun i => (M i).getD i)
    · intro i _
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc => hc i (hf i)⟩)
    · intro i _ i' _ e
      simp only at e
      exact hV.2 i i' _ (hf i) (e ▸ hf i')
  simp at this; omega

theorem numMatched_phase (hA : ∀ i j, 0 ≤ A i j) (hV : Valid A M) (hF : Feas A M π S T)
    {M' : RowMate n} (h : phase A M = some M') :
    Valid A M' ∧ (∃ π' S' T', Feas A M' π' S' T') ∧ numMatched M' = numMatched M + 1 := by
  classical
  obtain ⟨hV', hF', hmono, t, htf, htm, hsub⟩ := phase_step hA hV hF h
  refine ⟨hV', hF', ?_⟩
  unfold numMatched
  have e : Finset.univ.filter (fun j => ¬ colFree M' j) =
      insert t (Finset.univ.filter (fun j => ¬ colFree M j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · exact hsub j
    · rintro (rfl | hj)
      · exact htm
      · exact hmono j hj
  rw [e, Finset.card_insert_of_notMem]
  simp [htf]

theorem sspLoop_correct (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k (M : RowMate n), Valid A M → (∃ π S T, Feas A M π S T) → numMatched M + k ≤ n →
      (sspLoop A k M = none → A.permanent = 0) ∧
      (∀ M', sspLoop A k M = some M' →
        Valid A M' ∧ (∃ π S T, Feas A M' π S T) ∧ numMatched M' = numMatched M + k) := by
  intro k
  induction k with
  | zero =>
    intro M hV hF _
    refine ⟨fun h => by simp [sspLoop] at h, fun M' h => ?_⟩
    simp only [sspLoop, Option.some.injEq] at h
    subst h
    exact ⟨hV, hF, rfl⟩
  | succ k ih =>
    intro M hV ⟨π, S, T, hF⟩ hk
    rcases hp : phase A M with _ | M1
    · refine ⟨fun _ => phase_fail hA hV hF (free_row_of_lt hV (by omega)) hp, ?_⟩
      intro M' h
      simp [sspLoop, hp] at h
    · obtain ⟨hV1, hF1, hn1⟩ := numMatched_phase hA hV hF hp
      have := ih M1 hV1 hF1 (by omega)
      have e : sspLoop A (k + 1) M = sspLoop A k M1 := by simp [sspLoop, hp]
      rw [e]
      refine ⟨this.1, fun M' h => ?_⟩
      obtain ⟨a, b, c⟩ := this.2 M' h
      exact ⟨a, b, by omega⟩

end DetPermanentApprox.Alg.ScaleProof

end

-- ===== Sol_SCALE_round =====
section

/-! Permanent of a diagonally scaled matrix, and the rounding step of phase A. -/

namespace DetPermanentApprox.Alg.ScaleProof

open DetPermanentApprox.Main DetPermanentApprox.Alg
open scoped BigOperators

variable {n : ℕ}

/-- `per (diag X · A · diag Y) = (∏ X)(∏ Y) per A`. -/
theorem permanent_scaleMatrix (A : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) :
    (scaleMatrix A X Y).permanent = (∏ i, X i) * (∏ j, Y j) * A.permanent := by
  unfold Matrix.permanent scaleMatrix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hX : ∏ i, X (σ i) = ∏ i, X i := Equiv.prod_comp σ X
  rw [hX]; ring

/-- A permanent of a nonnegative matrix dominates each permutation product. -/
theorem prod_le_permanent (B : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (σ : Equiv.Perm (Fin n)) : ∏ i, B i (σ i) ≤ B.permanent := by
  unfold Matrix.permanent
  have e : ∏ i, B i (σ i) = ∏ i, B (σ⁻¹ i) i := by
    rw [← Equiv.prod_comp σ (fun i => B (σ⁻¹ i) i)]
    simp
  rw [e]
  exact Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) => ∏ i, B (τ i) i)
    (fun τ _ => Finset.prod_nonneg fun i _ => hB _ _) (Finset.mem_univ σ⁻¹)

/-- `∏ g - ∏ f ≤ ∑ (g - f)` for `0 ≤ f ≤ g ≤ 1`. -/
theorem prod_sub_prod_le {ι : Type} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) (hg : ∀ i, g i ≤ 1) :
    ∏ i ∈ s, g i - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (g i - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hg1 : ∏ i ∈ s, g i ≤ 1 :=
      Finset.prod_le_one (fun i _ => (hf i).trans (hfg i)) (fun i _ => hg i)
    have hfg' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      Finset.prod_le_prod (fun i _ => hf i) (fun i _ => hfg i)
    have hf1 : f a ≤ 1 := (hfg a).trans (hg a)
    have hg0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i _ => (hf i).trans (hfg i)
    have e : g a * ∏ i ∈ s, g i - f a * ∏ i ∈ s, f i =
        (g a - f a) * ∏ i ∈ s, g i + f a * (∏ i ∈ s, g i - ∏ i ∈ s, f i) := by ring
    rw [e]
    have h1 : (g a - f a) * ∏ i ∈ s, g i ≤ g a - f a := by
      have := sub_nonneg.2 (hfg a)
      nlinarith
    have h2 : f a * (∏ i ∈ s, g i - ∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i - ∏ i ∈ s, f i := by
      have := sub_nonneg.2 hfg'
      have := hf a
      nlinarith
    linarith

/-- The integer numerator of a rounded entry. -/
theorem roundUp_cast (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (i j : Fin n) :
    ((roundUp B p i j : ℚ) : ℝ) = ((max ⌈B i j * (2 : ℝ) ^ p⌉ 1 : ℤ) : ℝ) / 2 ^ p := by
  unfold roundUp; push_cast; rfl

theorem roundUp_entry (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (i j : Fin n)
    (h0 : 0 ≤ B i j) (h1 : B i j ≤ 1) :
    B i j ≤ ((roundUp B p i j : ℚ) : ℝ) ∧ ((roundUp B p i j : ℚ) : ℝ) ≤ B i j + 1 / 2 ^ p ∧
      ((roundUp B p i j : ℚ) : ℝ) ≤ 1 ∧ 0 < roundUp B p i j ∧
      ∃ k : ℕ, roundUp B p i j = k / (2 : ℚ) ^ p := by
  have hq : (0 : ℝ) < 2 ^ p := by positivity
  set z : ℤ := max ⌈B i j * (2 : ℝ) ^ p⌉ 1 with hz
  have hz1 : (1 : ℤ) ≤ z := le_max_right _ _
  have hzc : B i j * 2 ^ p ≤ (z : ℝ) :=
    (Int.le_ceil _).trans (by rw [hz]; exact Int.cast_le.2 (le_max_left _ _))
  have hzu : (z : ℝ) ≤ B i j * 2 ^ p + 1 := by
    rcases le_total ⌈B i j * (2 : ℝ) ^ p⌉ 1 with h | h
    · rw [hz, max_eq_right h]; push_cast; nlinarith
    · rw [hz, max_eq_left h]; exact (Int.ceil_lt_add_one _).le
  have hzq : z ≤ (2 : ℤ) ^ p := by
    apply max_le
    · rw [Int.ceil_le]; push_cast; nlinarith
    · exact_mod_cast Nat.one_le_two_pow
  have hzqR : (z : ℝ) ≤ 2 ^ p := by exact_mod_cast hzq
  rw [roundUp_cast]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hq]; exact hzc
  · rw [div_le_iff₀ hq, add_mul, one_div, inv_mul_cancel₀ hq.ne']; exact hzu
  · rw [div_le_one hq]; exact hzqR
  · unfold roundUp; rw [← hz]; positivity
  · refine ⟨z.toNat, ?_⟩
    unfold roundUp
    rw [← hz]
    congr 1
    have : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by rw [Int.toNat_of_nonneg (by omega)]
    rw [← this]; rfl

/-- Rounding: data `C` is admissible for phase B and its permanent is within `1 + α` of `per B`. -/
theorem roundUp_correct (B : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) (hB0 : ∀ i j, 0 ≤ B i j)
    (hB1 : ∀ i j, B i j ≤ 1) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, B i (σ i) = 1) :
    RoundedData (roundUp B (precision n s)) (precision n s) ∧
      (∀ i j, 0 < roundUp B (precision n s) i j) ∧
      B.permanent ≤ (realMatrix (roundUp B (precision n s))).permanent ∧
      (realMatrix (roundUp B (precision n s))).permanent ≤ (1 + (alpha s : ℝ)) * B.permanent := by
  set p := precision n s
  set C := roundUp B p
  have hE := fun i j => roundUp_entry B p i j (hB0 i j) (hB1 i j)
  have hperB : 1 ≤ B.permanent := by
    have := prod_le_permanent B hB0 σ
    simp only [hσ, Finset.prod_const_one] at this
    exact this
  have hlo : B.permanent ≤ (realMatrix C).permanent := by
    unfold Matrix.permanent realMatrix
    exact Finset.sum_le_sum fun τ _ =>
      Finset.prod_le_prod (fun i _ => hB0 _ _) (fun i _ => (hE _ _).1)
  have hup : (realMatrix C).permanent - B.permanent ≤ (n.factorial : ℝ) * (n / 2 ^ p) := by
    unfold Matrix.permanent realMatrix
    rw [← Finset.sum_sub_distrib]
    have : ∀ τ : Equiv.Perm (Fin n),
        (∏ i, ((C (τ i) i : ℚ) : ℝ)) - ∏ i, B (τ i) i ≤ n / 2 ^ p := by
      intro τ
      refine (prod_sub_prod_le Finset.univ (fun i => B (τ i) i) (fun i => ((C (τ i) i : ℚ) : ℝ))
        (fun i => hB0 _ _) (fun i => (hE _ _).1) (fun i => (hE _ _).2.2.1)).trans ?_
      calc ∑ i, (((C (τ i) i : ℚ) : ℝ) - B (τ i) i) ≤ ∑ _i : Fin n, (1 / 2 ^ p : ℝ) :=
            Finset.sum_le_sum fun i _ => by linarith [(hE (τ i) i).2.1]
        _ = n / 2 ^ p := by simp [div_eq_mul_inv]
    calc ∑ τ : Equiv.Perm (Fin n), ((∏ i, ((C (τ i) i : ℚ) : ℝ)) - ∏ i, B (τ i) i)
        ≤ ∑ _τ : Equiv.Perm (Fin n), (n / 2 ^ p : ℝ) := Finset.sum_le_sum fun τ _ => this τ
      _ = (n.factorial : ℝ) * (n / 2 ^ p) := by
          simp [Finset.card_univ, Fintype.card_perm]
  have hsmall : (n.factorial : ℝ) * (n / 2 ^ p) ≤ (alpha s : ℝ) := by
    have h1 : n * n.factorial ≤ 2 ^ Nat.clog 2 (n * n.factorial) := Nat.le_pow_clog (by norm_num) _
    have h1' : (n : ℝ) * n.factorial ≤ 2 ^ Nat.clog 2 (n * n.factorial) := by exact_mod_cast h1
    have hp : (2 : ℝ) ^ p = 2 ^ Nat.clog 2 (n * n.factorial) * 2 ^ s := by
      simp only [p, precision, pow_add]
    unfold alpha; push_cast
    rw [hp, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  refine ⟨⟨fun i j => ⟨(hE i j).2.2.2.1.le, by exact_mod_cast (hE i j).2.2.1⟩,
    fun i j => (hE i j).2.2.2.2, hperB.trans hlo, ?_⟩, fun i j => (hE i j).2.2.2.1, hlo, ?_⟩
  · intro i j _
    refine ⟨Equiv.swap i j, by simp, fun k => ?_⟩
    unfold realMatrix; exact_mod_cast (hE _ _).2.2.2.1
  · have ha0 : (0 : ℝ) ≤ alpha s := by unfold alpha; positivity
    nlinarith

end DetPermanentApprox.Alg.ScaleProof

end

-- ===== Sol_SCALE_main =====
section

/-! Correctness of phase A: SSP + final duals + rounding. -/

namespace DetPermanentApprox.Alg.ScaleProof

open DetPermanentApprox.Main DetPermanentApprox.Alg
open scoped BigOperators

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem empty_valid : Valid A (fun _ => none) :=
  ⟨fun i j h => by simp at h, fun i i' j h => by simp at h⟩

theorem empty_feas (hA : ∀ i j, 0 ≤ A i j) :
    ∃ π S T, Feas A (fun _ => none) π S T := by
  set Tv : ℝ := 1 + ∑ i, ∑ j, A i j with hTv
  have hsum : 0 ≤ ∑ i, ∑ j, A i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  have hTpos : 0 < Tv := by linarith
  refine ⟨fun v => match v with | .inl _ => 1 | .inr _ => Tv, 1, Tv, ?_, ?_, one_pos, ?_, ?_, ?_, ?_⟩
  · intro v; rcases v with i | j
    · exact one_pos
    · exact hTpos
  · intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · simp [phaseArc]
    · simp only [phaseArc, reduceCtorEq, if_false, one_mul]
      have h1 : A i j' ≤ ∑ j, A i j := Finset.single_le_sum (fun j _ => hA i j) (Finset.mem_univ j')
      have h2 : ∑ j, A i j ≤ ∑ i, ∑ j, A i j :=
        Finset.single_le_sum (f := fun i => ∑ j, A i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hA i j) (Finset.mem_univ i)
      linarith
    · simp only [phaseArc, reduceCtorEq, if_false, mul_zero]; exact zero_le_one
    · simp [phaseArc]; exact hTpos.le
  · intro i _; exact le_refl _
  · intro i h; exact absurd rfl h
  · intro j _; exact le_refl _
  · intro j h; exact absurd (fun i => by simp) h

theorem finalArc_nonneg (hA : ∀ i j, 0 ≤ A i j) (M : RowMate n) (u v : Vertex n) :
    0 ≤ finalArc A M u v := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp only [finalArc] <;> (try split_ifs) <;>
    first | exact le_refl _ | exact hA _ _ | exact div_nonneg zero_le_one (hA _ _)

theorem finalInit_nonneg (v : Vertex n) : 0 ≤ (finalInit : Vertex n → ℝ) v := by
  rcases v with i | j <;> simp [finalInit]

/-- Final duals from a perfect matching with feasible potentials. -/
theorem final_props (hA : ∀ i j, 0 ≤ A i j) {M : RowMate n} {π : Vertex n → ℝ} {S T : ℝ}
    (hV : Valid A M) (hF : Feas A M π S T) (hall : ∀ i, M i ≠ none) :
    (∀ i, 1 ≤ finalBF A M (.inl i)) ∧ (∀ j, 0 < finalBF A M (.inr j)) ∧
      (∀ i j, A i j * finalBF A M (.inl i) ≤ finalBF A M (.inr j)) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) * finalBF A M (.inl i) = finalBF A M (.inr (σ i)) := by
  have hf : ∀ i, M i = some ((M i).getD i) := by
    intro i; rcases hi : M i with _ | j
    · exact absurd hi (hall i)
    · rfl
  set σf : Fin n → Fin n := fun i => (M i).getD i with hσf
  have hinj : Function.Injective σf := fun i i' e => hV.2 i i' _ (hf i) ((hf i').trans (congrArg some e.symm))
  set σ := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hinj) with hσ
  have hσapp : ∀ i, σ i = σf i := fun i => rfl
  have hApos : ∀ i, 0 < A i (σf i) := fun i => hV.1 i _ (hf i)
  obtain ⟨hπpos, hfe, -⟩ := hF
  let π2 : Vertex n → ℝ := fun v => match v with
    | .inl i => π (.inr (σf i)) / A i (σf i)
    | .inr j => π (.inr j)
  have hπ2pos : ∀ v, 0 < π2 v := by
    intro v; rcases v with i | j
    · exact div_pos (hπpos _) (hApos i)
    · exact hπpos _
  have hfe2 : ∀ u v, π2 u * finalArc A M u v ≤ π2 v := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [finalArc, mul_zero]; exact (hπ2pos (.inl i')).le
    · simp only [finalArc, π2]
      by_cases hj : j' = σf i
      · subst hj; rw [div_mul_cancel₀ _ (hApos i).ne']
      · have hne : M i ≠ some j' := by
          rw [hf i]; intro e; exact hj (Option.some_injective _ e).symm
        have h1 := hfe (.inr (σf i)) (.inl i)
        rw [phaseArc_cr (hf i), mul_one_div] at h1
        have h2 := hfe (.inl i) (.inr j')
        rw [phaseArc_rc hne] at h2
        exact (mul_le_mul_of_nonneg_right h1 (hA i j')).trans h2
    · simp only [finalArc, π2]
      split_ifs with h
      · rw [hf i', Option.some.injEq] at h
        rw [← h, mul_one_div]
      · rw [mul_zero]; exact (div_pos (hπpos _) (hApos i')).le
    · simp only [finalArc, mul_zero]; exact (hπ2pos (.inr j')).le
  have hfix := fun u v => fixed (vlist n) (finalArc A M) finalInit mem_vlist (finalArc_nonneg hA M)
    finalInit_nonneg π2 hπ2pos hfe2 card_vertex_le u v
  have hrow : ∀ i, 1 ≤ finalBF A M (.inl i) := by
    intro i
    have := D_mono (vlist n) (finalArc A M) finalInit (Nat.zero_le (2 * n)) (.inl i)
    have e0 : D (vlist n) (finalArc A M) finalInit 0 (.inl i) = 1 := rfl
    rw [e0] at this; exact this
  have hcr : ∀ i j, A i j * finalBF A M (.inl i) ≤ finalBF A M (.inr j) := by
    intro i j
    have := hfix (.inl i) (.inr j)
    simp only [finalArc] at this
    unfold finalBF; linarith
  refine ⟨hrow, ?_, hcr, σ, ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [hσapp]
    exact (mul_pos (hApos i) (one_pos.trans_le (hrow i))).trans_le (hcr i _)
  · intro i
    rw [hσapp]
    apply le_antisymm (hcr i _)
    have := hfix (.inr (σf i)) (.inl i)
    simp only [finalArc] at this
    rw [if_pos (hf i)] at this
    unfold finalBF
    rw [mul_one_div, div_le_iff₀ (hApos i)] at this
    linarith

theorem ssp_correct (hA : ∀ i j, 0 ≤ A i j) :
    (ssp A = none → A.permanent = 0) ∧
      ∀ M, ssp A = some M → Valid A M ∧ (∃ π S T, Feas A M π S T) ∧ ∀ i, M i ≠ none := by
  have h0 : numMatched (n := n) (fun _ => none) = 0 := by
    unfold numMatched
    simp [colFree]
  have := sspLoop_correct hA n (fun _ => none) empty_valid (empty_feas hA) (by omega)
  refine ⟨this.1, fun M hM => ?_⟩
  obtain ⟨hV, hF, hnum⟩ := this.2 M hM
  refine ⟨hV, hF, ?_⟩
  rw [h0, zero_add] at hnum
  -- all columns matched
  have hcols : ∀ j, ¬ colFree M j := by
    intro j hj
    have hsub : Finset.univ.filter (fun j => ¬ colFree M j) ⊆ (Finset.univ.erase j) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.2 ⟨fun e => hx (e ▸ hj), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    unfold numMatched at hnum
    rw [hnum, Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    simp at this
    have : 0 < n := Fin.pos j
    omega
  have hg : ∀ j, ∃ i, M i = some j := by
    intro j; have := hcols j; unfold colFree at this; push Not at this; exact this
  choose g hg using hg
  have hginj : Function.Injective g := by
    intro j j' e
    have h1 := hg j; rw [e, hg j'] at h1
    exact (Option.some_injective _ h1).symm
  intro i
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hginj) i
  rw [hg j]; simp

/-- **Phase A scaling.** If `scaling A = none` then `per A = 0`; otherwise `X, Y > 0`, all
entries of `B = diag(X) A diag(Y)` are at most `1`, and some permutation has all its entries
equal to `1`. -/
theorem scaling_correct (hA : ∀ i j, 0 ≤ A i j) :
    (scaling A = none → A.permanent = 0) ∧
      ∀ X Y, scaling A = some (X, Y) →
        (∀ i, 0 < X i) ∧ (∀ j, 0 < Y j) ∧ (∀ i j, A i j * X i * Y j ≤ 1) ∧
          ∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) * X i * Y (σ i) = 1 := by
  obtain ⟨hnone, hsome⟩ := ssp_correct hA
  refine ⟨fun h => hnone (by simpa [scaling] using h), fun X Y h => ?_⟩
  unfold scaling at h
  obtain ⟨M, hM, e⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨hV, ⟨π, S, T, hF⟩, hall⟩ := hsome M hM
  obtain ⟨hrow, hcol, hcr, σ, hσ⟩ := final_props hA hV hF hall
  refine ⟨fun i => one_pos.trans_le (hrow i), fun j => one_div_pos.2 (hcol j), ?_, σ, ?_⟩
  · intro i j
    rw [mul_one_div, div_le_one (hcol j)]; exact hcr i j
  · intro i
    rw [mul_one_div, hσ i, div_self (hcol _).ne']

/-- **Phase A (Lemma 4.1 replacement).** Either `per A = 0` is certified, or the scalings `X, Y`
give a rounded matrix `C` admissible for phase B with
`per B ≤ per C ≤ (1 + α) per B` and `per B = (∏ X)(∏ Y) per A`. -/
theorem phaseA_correct (hA : ∀ i j, 0 ≤ A i j) (s : ℕ) :
    (scaling A = none → A.permanent = 0) ∧
      ∀ X Y, scaling A = some (X, Y) →
        (∀ i, 0 < X i) ∧ (∀ j, 0 < Y j) ∧
        (scaleMatrix A X Y).permanent = (∏ i, X i) * (∏ j, Y j) * A.permanent ∧
        RoundedData (roundUp (scaleMatrix A X Y) (precision n s)) (precision n s) ∧
        (∀ i j, 0 < roundUp (scaleMatrix A X Y) (precision n s) i j) ∧
        (scaleMatrix A X Y).permanent ≤
          (realMatrix (roundUp (scaleMatrix A X Y) (precision n s))).permanent ∧
        (realMatrix (roundUp (scaleMatrix A X Y) (precision n s))).permanent ≤
          (1 + (alpha s : ℝ)) * (scaleMatrix A X Y).permanent := by
  obtain ⟨h1, h2⟩ := scaling_correct hA
  refine ⟨h1, fun X Y h => ?_⟩
  obtain ⟨hX, hY, hle, σ, hσ⟩ := h2 X Y h
  have hB0 : ∀ i j, 0 ≤ scaleMatrix A X Y i j := fun i j => by
    unfold scaleMatrix; have := hA i j; have := hX i; have := hY j; positivity
  obtain ⟨r1, r2, r3, r4⟩ := roundUp_correct (scaleMatrix A X Y) s hB0 hle σ hσ
  exact ⟨hX, hY, permanent_scaleMatrix A X Y, r1, r2, r3, r4⟩

end DetPermanentApprox.Alg.ScaleProof

end


