-- Prove2me | solution 1 for Cycbp.adj_of_odd_path
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:17:22.41782+00:00
-- url     : https://prove2.me/submissions/449635aa-b383-4150-abfd-06cef086dc84

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Mathlib.Data.Finset.Card

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem exists_walk_of_list (G : SimpleGraph V) :
    ∀ (l : List V) (x : V), List.IsChain G.Adj (x :: l) →
      ∃ (y : V) (p : G.Walk x y), p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, .nil, rfl, rfl⟩
  | a :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hy⟩ := exists_walk_of_list G l a h.2
    refine ⟨y, .cons h.1 p, by simp [hp], ?_⟩
    rw [List.getLast?_cons_cons]
    exact hy

/-- A list `x :: l` without repetitions whose consecutive entries are adjacent in `G`, with last
entry `y` and `k` entries in all, is a path on `k` vertices from `x` to `y`. -/
theorem hasKPath_of_list {G : SimpleGraph V} {l : List V} {x y : V} {k : ℕ}
    (hc : List.IsChain G.Adj (x :: l)) (hn : (x :: l).Nodup)
    (hy : (x :: l).getLast? = some y) (hk : l.length + 1 = k) : HasKPath G k x y := by
  obtain ⟨y', p, hp, hy'⟩ := exists_walk_of_list G l x hc
  obtain rfl : y' = y := by
    rw [hy] at hy'
    exact (Option.some.inj hy').symm
  refine ⟨p, ?_, ?_⟩
  · rw [Walk.isPath_def, hp]
    exact hn
  · have := congrArg List.length hp
    simp only [Walk.length_support, List.length_cons] at this
    omega

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `Hops F u c i l`: there are indices `i = i₀ < i₁ < … < i_c = l` such that consecutive vertices
`u i_t`, `u i_{t+1}` are adjacent in `F`. -/
inductive Hops (F : SimpleGraph V) (u : ℕ → V) : ℕ → ℕ → ℕ → Prop
  | refl (i : ℕ) : Hops F u 0 i i
  | step {c i j l : ℕ} : i < j → F.Adj (u i) (u j) → Hops F u c j l → Hops F u (c + 1) i l

theorem Hops.le {F : SimpleGraph V} {u : ℕ → V} {c i l : ℕ} (h : Hops F u c i l) : i ≤ l := by
  induction h with
  | refl i => exact le_refl _
  | step hij _ _ ih => omega

theorem Hops.trans {F : SimpleGraph V} {u : ℕ → V} {c c' i j l : ℕ} (h₁ : Hops F u c i j)
    (h₂ : Hops F u c' j l) : Hops F u (c + c') i l := by
  induction h₁ with
  | refl i => simpa using h₂
  | step hij hadj _ ih =>
    rw [Nat.add_right_comm]
    exact Hops.step hij hadj (ih h₂)

theorem Hops.exists_list {F : SimpleGraph V} {u : ℕ → V} {N : ℕ}
    (hinj : ∀ a b, a ≤ N → b ≤ N → u a = u b → a = b) {c i l : ℕ} (h : Hops F u c i l)
    (hl : l ≤ N) :
    ∃ L : List V, List.IsChain F.Adj (u i :: L) ∧ (u i :: L).getLast? = some (u l) ∧
      L.length = c ∧ L.Nodup ∧ ∀ z ∈ L, ∃ t, i < t ∧ t ≤ l ∧ u t = z := by
  induction h with
  | refl i => exact ⟨[], List.isChain_singleton _, rfl, rfl, List.nodup_nil, by simp⟩
  | @step c i j l hij hadj hrest ih =>
    obtain ⟨L, hch, hlast, hlen, hnd, hmem⟩ := ih hl
    have hjl := hrest.le
    refine ⟨u j :: L, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨hadj, hch⟩
    · rw [List.getLast?_cons_cons]
      exact hlast
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      obtain ⟨t, ht1, ht2, ht3⟩ := hmem _ hm
      have := hinj t j (by omega) (by omega) ht3
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨j, hij, hjl, rfl⟩
      · obtain ⟨t, ht1, ht2, ht3⟩ := hmem z hz
        exact ⟨t, by omega, ht2, ht3⟩

/-- `c` forward hops along a path give a path on `c + 1` vertices. -/
theorem Hops.hasKPath {F G : SimpleGraph V} {u : ℕ → V} {N : ℕ} {x y : V}
    (hu : IsPathFn G (N + 1) u x y) {c i l : ℕ} (h : Hops F u c i l) (hl : l ≤ N) :
    HasKPath F (c + 1) (u i) (u l) := by
  have hinj : ∀ a b, a ≤ N → b ≤ N → u a = u b → a = b :=
    fun a b ha hb e => hu.inj a b (by omega) (by omega) e
  obtain ⟨L, hch, hlast, hlen, hnd, hmem⟩ := h.exists_list hinj hl
  refine hasKPath_of_list hch (List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩) hlast (by omega)
  obtain ⟨t, ht1, ht2, ht3⟩ := hmem _ hm
  have := hinj t i (by omega) (by have := h.le; omega) ht3
  omega

theorem hops_ones {F : SimpleGraph V} {u : ℕ → V} {N : ℕ}
    (hadj1 : ∀ a, a + 1 ≤ N → F.Adj (u a) (u (a + 1))) :
    ∀ j i, i + j ≤ N → Hops F u j i (i + j)
  | 0, i, _ => Hops.refl i
  | j + 1, i, hi => by
    have := hops_ones hadj1 j (i + 1) (by omega)
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    exact Hops.step (by omega) (hadj1 i (by omega)) this

/-- If every gap `b + 2t`, `t ≤ E`, gives an edge of `F`, then `c` such gaps reach every
`c·b + 2q` with `q ≤ c·E`. -/
theorem hops_big {F : SimpleGraph V} {u : ℕ → V} {b E N : ℕ}
    (hP : ∀ t, t ≤ E → ∀ i, i + (b + 2 * t) ≤ N → F.Adj (u i) (u (i + (b + 2 * t))))
    (hb : 1 ≤ b) :
    ∀ c q i, q ≤ c * E → i + (c * b + 2 * q) ≤ N → Hops F u c i (i + (c * b + 2 * q))
  | 0, q, i, hq, _ => by
    have hq0 : q = 0 := by simpa using hq
    subst hq0
    simpa using Hops.refl (F := F) (u := u) i
  | c + 1, q, i, hq, hi => by
    have e1 : (c + 1) * b = c * b + b := Nat.add_one_mul c b
    have e2 : (c + 1) * E = c * E + E := Nat.add_one_mul c E
    by_cases hqE : q ≤ E
    · have h1 := hP q hqE i (by omega)
      have h2 := hops_big hP hb c 0 (i + (b + 2 * q)) (Nat.zero_le _) (by omega)
      rw [show i + (b + 2 * q) + (c * b + 2 * 0) = i + ((c + 1) * b + 2 * q) by omega] at h2
      exact Hops.step (by omega) h1 h2
    · have h1 := hP E (le_refl _) i (by omega)
      have h2 := hops_big hP hb c (q - E) (i + (b + 2 * E)) (by omega) (by omega)
      rw [show i + (b + 2 * E) + (c * b + 2 * (q - E)) = i + ((c + 1) * b + 2 * q) by omega] at h2
      exact Hops.step (by omega) h1 h2

section Line

variable {G : SimpleGraph V} {u : ℕ → V} {x y : V} {N : ℕ}

/-- Round 1: a gap of `k - 1`. -/
theorem adj_one_of_gap {k : ℕ} (hk : 2 ≤ k) (hu : IsPathFn G (N + 1) u x y) {i : ℕ}
    (hi : i + (k - 1) ≤ N) : (proc k G 1).Adj (u i) (u (i + (k - 1))) := by
  have h1 : proc k G 1 = step k G := proc_succ k G 0
  rw [h1]
  refine Or.inr ⟨fun e => ?_, IsPathFn.hasKPath (f := fun t => u (i + t))
    ⟨by omega, rfl, rfl, fun t ht => hu.adj (i + t) (by omega), fun s t hs ht e => ?_⟩⟩
  · have := hu.inj _ _ (by omega) (by omega) e
    omega
  · have := hu.inj _ _ (by omega) (by omega) e
    omega

/-- The hop principle for an arbitrary sequence of `k` distinct positions on a path. -/
theorem adj_succ_of_idx {k r : ℕ} (hk : 2 ≤ k) (hu : IsPathFn G (N + 1) u x y) (idx : ℕ → ℕ)
    (hle : ∀ t, t < k → idx t ≤ N) (hinj : ∀ s t, s < k → t < k → idx s = idx t → s = t)
    (hadj : ∀ t, t + 1 < k → (proc k G r).Adj (u (idx t)) (u (idx (t + 1)))) :
    (proc k G (r + 1)).Adj (u (idx 0)) (u (idx (k - 1))) := by
  have hinj' : ∀ s t, s < k → t < k → u (idx s) = u (idx t) → s = t := fun s t hs ht e =>
    hinj s t hs ht (hu.inj _ _ (by have := hle s hs; omega) (by have := hle t ht; omega) e)
  refine adj_succ_of_hasKPath (IsPathFn.hasKPath (f := fun t => u (idx t))
    ⟨by omega, rfl, rfl, hadj, hinj'⟩) (fun e => ?_)
  have := hinj' 0 (k - 1) (by omega) (by omega) e
  omega

/-- The positions of the witness for round 2: `p` unit steps forwards, one jump of `b`, `s` unit
steps backwards, then jumps of `b`. -/
def hopFn (b p s τ : ℕ) : ℕ :=
  if τ ≤ p then τ else if τ ≤ p + s then p + b - (τ - (p + 1))
  else p + b - s + (τ - (p + 1 + s)) * b

theorem hopFn_lo {b p s τ : ℕ} (h : τ ≤ p) : hopFn b p s τ = τ := by
  unfold hopFn
  rw [if_pos h]

theorem hopFn_mid {b p s τ : ℕ} (h1 : p < τ) (h2 : τ ≤ p + s) :
    hopFn b p s τ = p + b - (τ - (p + 1)) := by
  unfold hopFn
  rw [if_neg (by omega), if_pos h2]

theorem hopFn_hi (b p s e : ℕ) : hopFn b p s (p + s + 1 + e) = p + b - s + e * b := by
  unfold hopFn
  rw [if_neg (by omega), if_neg (by omega), show p + s + 1 + e - (p + 1 + s) = e by omega]

theorem hopFn_spec (b p s τ : ℕ) :
    (τ ≤ p ∧ hopFn b p s τ = τ) ∨
    (p < τ ∧ τ ≤ p + s ∧ hopFn b p s τ = p + b - (τ - (p + 1))) ∨
    (∃ e, τ = p + s + 1 + e ∧ hopFn b p s τ = p + b - s + e * b ∧
      ((e = 0 ∧ e * b = 0) ∨ b ≤ e * b)) := by
  by_cases h1 : τ ≤ p
  · exact Or.inl ⟨h1, hopFn_lo h1⟩
  by_cases h2 : τ ≤ p + s
  · exact Or.inr (Or.inl ⟨by omega, h2, hopFn_mid (by omega) h2⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, τ = p + s + 1 + e := ⟨τ - (p + s + 1), by omega⟩
    refine Or.inr (Or.inr ⟨e, rfl, hopFn_hi b p s e, ?_⟩)
    rcases Nat.eq_zero_or_pos e with h | h
    · exact Or.inl ⟨h, by rw [h, Nat.zero_mul]⟩
    · exact Or.inr (Nat.le_mul_of_pos_left b h)

theorem hopFn_step (b p s τ : ℕ) (hsb : s < b) :
    hopFn b p s (τ + 1) = hopFn b p s τ + 1 ∨ hopFn b p s τ = hopFn b p s (τ + 1) + 1 ∨
      hopFn b p s (τ + 1) = hopFn b p s τ + b := by
  by_cases h1 : τ + 1 ≤ p
  · left
    rw [hopFn_lo h1, hopFn_lo (τ := τ) (by omega)]
  by_cases h2 : τ = p
  · right; right
    subst h2
    rw [hopFn_lo (le_refl τ)]
    by_cases hs : s = 0
    · subst hs
      have := hopFn_hi b τ 0 0
      simp only [Nat.add_zero, Nat.zero_mul, Nat.sub_zero] at this
      rw [this]
    · rw [hopFn_mid (τ := τ + 1) (by omega) (by omega)]
      omega
  by_cases h3 : τ + 1 ≤ p + s
  · right; left
    rw [hopFn_mid (τ := τ + 1) (by omega) h3, hopFn_mid (τ := τ) (by omega) (by omega)]
    omega
  by_cases h4 : τ = p + s
  · right; left
    subst h4
    have := hopFn_hi b p s 0
    simp only [Nat.add_zero, Nat.zero_mul] at this
    rw [this, hopFn_mid (τ := p + s) (by omega) (le_refl _)]
    omega
  · right; right
    obtain ⟨e, rfl⟩ : ∃ e, τ = p + s + 1 + e := ⟨τ - (p + s + 1), by omega⟩
    rw [show p + s + 1 + e + 1 = p + s + 1 + (e + 1) by omega, hopFn_hi, hopFn_hi,
      Nat.add_one_mul]
    omega

theorem cover_two (h : ℕ) : ∀ j, 2 ≤ j → j ≤ h + 2 → ∀ t, 1 ≤ t → t ≤ j * h →
    ∃ j', 2 ≤ j' ∧ j' ≤ j ∧ t ≤ j' * h ∧ j' * (h + 1) ≤ t + 2 * h + 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ t ht1 ht
    exact ⟨2, le_refl _, le_refl _, ht, by omega⟩
  | succ j hj ih =>
    intro hjh t ht1 ht
    by_cases hc : t ≤ j * h
    · obtain ⟨j', h1, h2, h3, h4⟩ := ih (by omega) t ht1 hc
      exact ⟨j', h1, by omega, h3, h4⟩
    · refine ⟨j + 1, by omega, le_refl _, ht, ?_⟩
      have : (j + 1) * (h + 1) = j * h + j + h + 1 := by ring
      omega

/-- Round 2: every gap `b + 2t` with `1 ≤ t ≤ h(h+2)`, where `k = 2h + 2` and `b = 2h + 1`
(that is, every odd gap from `b + 2` to `D_2`). -/
theorem adj_two_of_gap {h : ℕ} (hh : 1 ≤ h) (hu : IsPathFn G (N + 1) u x y) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ h * (h + 2)) {i : ℕ} (hi : i + (2 * h + 1 + 2 * t) ≤ N) :
    (proc (2 * h + 2) G 2).Adj (u i) (u (i + (2 * h + 1 + 2 * t))) := by
  obtain ⟨j, hj2, -, htj, hjt⟩ :=
    cover_two h (h + 2) (by omega) (le_refl _) t ht1 (by rw [Nat.mul_comm]; exact ht)
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 2 := ⟨j - 2, by omega⟩
  have e1 : (J + 2) * h = J * h + 2 * h := by ring
  have e2 : (J + 2) * (h + 1) = J * h + J + 2 * h + 2 := by ring
  have e3 : (J + 1) * (2 * h + 1) = 2 * (J * h) + J + 2 * h + 1 := by ring
  rw [e1] at htj
  rw [e2] at hjt
  obtain ⟨s, hs⟩ : ∃ s, s + t = J * h + 2 * h := ⟨J * h + 2 * h - t, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p + s + (J + 2) = 2 * h + 1 := ⟨2 * h + 1 - s - (J + 2), by omega⟩
  have hsb : s < 2 * h + 1 := by omega
  have hle : ∀ τ, τ < 2 * h + 2 → hopFn (2 * h + 1) p s τ ≤ 2 * h + 1 + 2 * t := by
    intro τ hτ
    rcases hopFn_spec (2 * h + 1) p s τ with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨e, a1, a2, a3⟩
    · omega
    · omega
    · have he' : e ≤ J + 1 := by omega
      have := Nat.mul_le_mul_right (2 * h + 1) he'
      rw [e3] at this
      omega
  have hend : hopFn (2 * h + 1) p s (2 * h + 1) = 2 * h + 1 + 2 * t := by
    have := hopFn_hi (2 * h + 1) p s (J + 1)
    rw [e3, show p + s + 1 + (J + 1) = 2 * h + 1 by omega] at this
    rw [this]
    omega
  have hinj : ∀ σ τ, σ < 2 * h + 2 → τ < 2 * h + 2 →
      hopFn (2 * h + 1) p s σ = hopFn (2 * h + 1) p s τ → σ = τ := by
    intro σ τ _ _ e
    rcases hopFn_spec (2 * h + 1) p s σ with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨e₁, a1, a2, a3⟩ <;>
      rcases hopFn_spec (2 * h + 1) p s τ with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨e₂, b1, b2, b3⟩
    all_goals first | omega | skip
    have h' : e₁ * (2 * h + 1) = e₂ * (2 * h + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega) h'
    omega
  have hHH1 : G ≤ proc (2 * h + 2) G 1 := le_proc _ G 1
  have hfw : ∀ a c, c = a + 1 → c ≤ N → (proc (2 * h + 2) G 1).Adj (u a) (u c) := by
    rintro a c rfl hc
    exact hHH1 (hu.adj a (by omega))
  have hjump : ∀ a c, c = a + (2 * h + 1) → c ≤ N →
      (proc (2 * h + 2) G 1).Adj (u a) (u c) := by
    rintro a c rfl hc
    have := adj_one_of_gap (k := 2 * h + 2) (by omega) hu (i := a) (by omega)
    rwa [show 2 * h + 2 - 1 = 2 * h + 1 by omega] at this
  have hadj : ∀ τ, τ + 1 < 2 * h + 2 → (proc (2 * h + 2) G 1).Adj
      (u (i + hopFn (2 * h + 1) p s τ)) (u (i + hopFn (2 * h + 1) p s (τ + 1))) := by
    intro τ hτ
    have l1 := hle τ (by omega)
    have l2 := hle (τ + 1) hτ
    rcases hopFn_step (2 * h + 1) p s τ hsb with e | e | e
    · exact hfw _ _ (by omega) (by omega)
    · exact (hfw _ _ (by omega) (by omega)).symm
    · exact hjump _ _ (by omega) (by omega)
  have key := adj_succ_of_idx (k := 2 * h + 2) (r := 1) (by omega) hu
    (fun τ => i + hopFn (2 * h + 1) p s τ)
    (fun τ hτ => by
      have := hle τ hτ
      show i + hopFn (2 * h + 1) p s τ ≤ N
      omega)
    (fun σ τ hσ hτ e => hinj σ τ hσ hτ (Nat.add_left_cancel e)) hadj
  rw [show 2 * h + 2 - 1 = 2 * h + 1 by omega] at key
  simp only [hopFn_lo (Nat.zero_le p), hend, Nat.add_zero] at key
  exact key

end Line

/-- `D_{n+2} = b + 2 · Ebd h n`, where `b = 2h + 1`. -/
def Ebd (h : ℕ) : ℕ → ℕ
  | 0 => h * (h + 2)
  | n + 1 => (2 * h + 1) * (Ebd h n + h)

theorem Ebd_ge (h : ℕ) : ∀ n, h ≤ Ebd h n
  | 0 => Nat.le_mul_of_pos_right h (by omega)
  | n + 1 =>
    calc h ≤ Ebd h n + h := Nat.le_add_left _ _
      _ ≤ (2 * h + 1) * (Ebd h n + h) := Nat.le_mul_of_pos_left _ (by omega)

theorem Dr_eq (h : ℕ) :
    ∀ n, (2 * h + 1) ^ n * (2 * h ^ 2 + 6 * h + 1) = 2 * h + 1 + 2 * Ebd h n
  | 0 => by
    show (2 * h + 1) ^ 0 * (2 * h ^ 2 + 6 * h + 1) = 2 * h + 1 + 2 * (h * (h + 2))
    ring
  | n + 1 => by
    show (2 * h + 1) ^ (n + 1) * (2 * h ^ 2 + 6 * h + 1) =
      2 * h + 1 + 2 * ((2 * h + 1) * (Ebd h n + h))
    rw [pow_succ, Nat.mul_right_comm, Dr_eq h n]
    ring

theorem cover_step (h E : ℕ) (hE : h ≤ E) : ∀ c, 1 ≤ c → ∀ t, h ≤ t → t ≤ c * (E + h) →
    ∃ c', 1 ≤ c' ∧ c' ≤ c ∧ c' * h ≤ t ∧ t ≤ c' * (E + h) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro t ht1 ht
    exact ⟨1, le_refl _, le_refl _, by omega, ht⟩
  | succ c hc ih =>
    intro t ht1 ht
    by_cases hcase : t ≤ c * (E + h)
    · obtain ⟨c', h1, h2, h3, h4⟩ := ih t ht1 hcase
      exact ⟨c', h1, by omega, h3, h4⟩
    · refine ⟨c + 1, by omega, le_refl _, ?_, ht⟩
      have e1 : c * (E + h) = c * E + c * h := Nat.mul_add _ _ _
      have e2 : (c + 1) * h = c * h + h := Nat.add_one_mul c h
      have e3 : E ≤ c * E := Nat.le_mul_of_pos_left E (by omega)
      omega

/-- Lemma H in the internal coordinates: with `k = 2h + 2`, every gap `b + 2t`, `t ≤ Ebd h n`,
along a path gives an edge after `n + 2` rounds. -/
theorem adj_of_gap {G : SimpleGraph V} {u : ℕ → V} {x y : V} {N : ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hu : IsPathFn G (N + 1) u x y) :
    ∀ n t, t ≤ Ebd h n → ∀ i, i + (2 * h + 1 + 2 * t) ≤ N →
      (proc (2 * h + 2) G (n + 2)).Adj (u i) (u (i + (2 * h + 1 + 2 * t)))
  | 0, t, ht, i, hi => by
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · have := adj_one_of_gap (k := 2 * h + 2) (by omega) hu (i := i) (by omega)
      rw [show 2 * h + 2 - 1 = 2 * h + 1 by omega] at this
      exact proc_mono _ G (by omega) this
    · exact adj_two_of_gap hh hu ht1 ht hi
  | n + 1, t, ht, i, hi => by
    have hE := Ebd_ge h n
    by_cases hc : t ≤ Ebd h n
    · exact proc_mono _ G (by omega) (adj_of_gap hh hu n t hc i hi)
    · have ht' : t ≤ (2 * h + 1) * (Ebd h n + h) := ht
      obtain ⟨c, hc1, hcb, hch, hct⟩ :=
        cover_step h (Ebd h n) hE (2 * h + 1) (by omega) t (by omega) ht'
      have e1 : c * (Ebd h n + h) = c * Ebd h n + c * h := Nat.mul_add _ _ _
      have e2 : c * (2 * h + 1) = 2 * (c * h) + c := by ring
      obtain ⟨j, hj⟩ : ∃ j, j + c = 2 * h + 1 := ⟨2 * h + 1 - c, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, q + c * h = t := ⟨t - c * h, by omega⟩
      have hones := hops_ones (F := proc (2 * h + 2) G (n + 2)) (u := u) (N := N)
        (fun a ha => le_proc _ G _ (hu.adj a (by omega))) j i (by omega)
      have hbig := hops_big (F := proc (2 * h + 2) G (n + 2)) (u := u) (b := 2 * h + 1)
        (E := Ebd h n) (N := N) (fun t' ht' i' hi' => adj_of_gap hh hu n t' ht' i' hi')
        (by omega) c q (i + j) (by omega) (by omega)
      have hpath := (hones.trans hbig).hasKPath hu (by omega)
      rw [show j + c + 1 = 2 * h + 2 by omega,
        show i + j + (c * (2 * h + 1) + 2 * q) = i + (2 * h + 1 + 2 * t) by omega] at hpath
      refine adj_succ_of_hasKPath hpath (fun e => ?_)
      have := hu.inj _ _ (by omega) (by omega) e
      omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Lemma H** (CT-EVEN, FINDINGS R3.2). Let `k ≥ 4` be even and `b = k - 1`. If `u_0 … u_d` is a
path of `G` with `d` odd, `r ≥ 2`, and `b ≤ d ≤ b^(r-2) · (b² + 4b - 3)/2`, then its ends are
adjacent in `G_r`. -/
theorem solution {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {G : SimpleGraph V} {u : ℕ → V}
    {x y : V} {d r : ℕ} (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : k - 1 ≤ d)
    (hr : 2 ≤ r) (hD : d ≤ (k - 1) ^ (r - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) :
    (proc k G r).Adj x y := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h + 2 := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, d = 2 * h + 1 + 2 * t := ⟨(d - (2 * h + 1)) / 2, by omega⟩
  have e1 : (2 * h + 1) ^ 2 + 4 * (2 * h + 1) = 2 * (2 * h ^ 2 + 6 * h + 1) + 3 := by ring
  rw [show 2 * h + 2 - 1 = 2 * h + 1 by omega, show n + 2 - 2 = n by omega,
    show ((2 * h + 1) ^ 2 + 4 * (2 * h + 1) - 3) / 2 = 2 * h ^ 2 + 6 * h + 1 by omega,
    Dr_eq] at hD
  have key := adj_of_gap (h := h) (by omega) hu n t (by omega) 0 (by omega)
  rw [← hu.start, ← hu.stop]
  simpa using key
