-- Prove2me | solution 3 for Cycbp.orderk_le
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:01:21.365363+00:00
-- url     : https://prove2.me/submissions/cdab384d-c94f-43c1-8275-b2d0054c9834

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj
import Theorems.hex_a4.hex_b3.Thm_Cycbp_stepE
import Theorems.hex_2b.hex_48.Thm_Cycbp_stepF
import Theorems.hex_f2.hex_5b.Thm_Cycbp_Cl_one_two
import Theorems.hex_d1.hex_4c.Thm_Cycbp_Arc_finish
import Theorems.hex_cb.hex_08.Thm_Cycbp_Arc_one_three
import Theorems.hex_97.hex_c3.Thm_Cycbp_Bip_one
import Theorems.hex_dc.hex_4d.Thm_Cycbp_stepP
import Theorems.hex_17.hex_1e.Thm_Cycbp_stepP_hub
import Theorems.hex_91.hex_f6.Thm_Cycbp_stepK_top
import Theorems.hex_f9.hex_4a.Thm_Cycbp_stepK_cl
import Theorems.hex_cf.hex_a1.Thm_Cycbp_cycle_path_ends

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

/-- τ_k(G) ≤ t as soon as `G_t` is complete. -/
theorem runTime_le_of_top {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = ⊤) : runTime k G ≤ t :=
  runTime_le <| le_antisymm (proc_mono k G (Nat.le_succ t)) (h ▸ le_top)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem step_le_step {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) : step k G ≤ step k H := by
  intro x y hxy
  rcases hxy with hG | ⟨hne, hp⟩
  · exact Or.inl (h hG)
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    exact Or.inr ⟨hne, (hf.mono h).hasKPath⟩

/-- **(Mono).** `G ≤ H` implies `G_i ≤ H_i` for every `i`. -/
theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [proc_succ, proc_succ]; exact step_le_step ih

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

theorem cv_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : cv hk x = cv hk y) : x = y :=
  emod_inj hk hx0 hx1 hy0 hy1 ((cv_eq_iff hk).mp h)

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

end J

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-- From `Cl(i₀)` (`j` even, `k` odd, `i₀ ≥ 1`), `J_{i₁+1}` is complete, `j + 2i₁ + 1 = k`. -/
theorem Cl_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    {i₀ : ℕ} (hi : 1 ≤ i₀) (hroom : j + 2 * i₀ + 1 ≤ k) (H : HoldsCl k j i₀ (by omega)) :
    JJ k j ((k - 1 - j) / 2 + 1) = ⊤ := by
  have chain : ∀ t, i₀ + t ≤ (k - 1 - j) / 2 → HoldsCl k j (i₀ + t) (by omega) := by
    intro t
    induction t with
    | zero => intro _; exact H
    | succ t ih =>
      intro ht
      exact stepE hk5 hj2 hje (i := i₀ + t) (by omega) (by omega) (ih (by omega))
  have h := chain ((k - 1 - j) / 2 - i₀) (by omega)
  rw [show i₀ + ((k - 1 - j) / 2 - i₀) = (k - 1 - j) / 2 by omega] at h
  exact stepF hk5 hj2 (by omega) (by omega) h

/-- **Chord theorem, `j = 2`:** `J(k,2)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 5`). -/
theorem chord_two (hk5 : 5 ≤ k) (hko : k % 2 = 1) : JJ k 2 ((k - 1) / 2) = ⊤ := by
  have := Cl_finish hk5 hko (j := 2) le_rfl rfl le_rfl (by omega) (Cl_one_two hk5)
  rwa [show (k - 1 - 2) / 2 + 1 = (k - 1) / 2 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- **Chord theorem, `j = 3`:** `J(k,3)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 7`). -/
theorem chord_three (hk7 : 7 ≤ k) (hko : k % 2 = 1) : JJ k 3 ((k - 1) / 2) = ⊤ := by
  have := Arc_finish (by omega) hko (j := 3) le_rfl rfl (i₀ := 1) (by omega) (by omega)
    (Arc_one_three (by omega))
  rwa [show (k - 2 - 3) / 2 + 2 = (k - 1) / 2 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `Bip(i₀) = Arc(i₀)` for odd `j = 2i₀ + 1` (the gap pair `c_{i₀} c_{i₀+1}` is a cycle edge). -/
theorem Bip_to_Arc (hk5 : 5 ≤ k) {j i : ℕ} (hi0 : 2 * i + 1 = j) (H : HoldsBip k j i (by omega)) :
    HoldsArc k j i (by omega) := by
  have hk2 : 2 ≤ k := by omega
  intro x y hA
  unfold Arc at hA
  by_cases hc : y = x + 1 ∨ x = y + 1
  · rcases hc with hc | hc
    · exact JJ_cyc' hk2 j i (Or.inl hc)
    · exact JJ_cyc' hk2 j i (Or.inr (Or.inl hc))
  exact H x y (by unfold Bip Wm BicP Gap; omega)

/-- The chain of Bip's: `Bip(1) → ⋯ → Bip(i)` while `|X| ≥ 2`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j + 1 ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

/-- **Chord theorem, odd `j ≥ 5`:** `J(k,j)` is complete after `h - (j-1)/2 + 1` rounds. -/
theorem chord_odd (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj5 : 5 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - (j - 1) / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) (by omega) hjh ((j - 1) / 2 - 1) (by omega)
  rw [show 1 + ((j - 1) / 2 - 1) = (j - 1) / 2 by omega] at hB
  have hA := Bip_to_Arc hk5 (i := (j - 1) / 2) (by omega) hB
  have := Arc_finish hk5 hko (by omega) hjo (i₀ := (j - 1) / 2) (by omega) (by omega) hA
  rwa [show (k - 2 - j) / 2 + 2 = (k - 1) / 2 - (j - 1) / 2 + 1 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

/-- **Chord theorem, even `j ≥ 4`.** -/
theorem chord_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) hj4 hjh (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hH := stepP_hub hk5 (i := j / 2 - 1) (by omega) (by omega) hjh hB
  rw [show j / 2 - 1 + 1 = j / 2 by omega] at hH
  rcases (by omega : k = 2 * j + 1 ∨ 2 * j + 3 ≤ k) with hk | hk
  · have := stepK_top hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    rwa [show j / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · have hC := stepK_cl hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    have := Cl_finish hk5 hko (by omega) hje (i₀ := j / 2 + 1) (by omega) (by omega) hC
    rwa [show (k - 1 - j) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this

/-- **Chord theorem (upper bound).** For odd `k ≥ 5`, `h = (k-1)/2` and `2 ≤ j ≤ h`, the graph after
`h - ⌊j/2⌋ + 1` rounds of the process on `J(k,j)` is complete. -/
theorem chord_theorem (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  rcases (by omega : j = 2 ∨ j = 3 ∨ (5 ≤ j ∧ j % 2 = 1) ∨ (4 ≤ j ∧ j % 2 = 0)) with h | h | h | h
  · subst h
    have := chord_two hk5 hko
    rwa [show (k - 1) / 2 - 2 / 2 + 1 = (k - 1) / 2 by omega]
  · subst h
    have := chord_three (by omega) hko
    rwa [show (k - 1) / 2 - 3 / 2 + 1 = (k - 1) / 2 by omega]
  · have := chord_odd hk5 hko h.1 h.2 (by omega)
    rwa [show (k - 1) / 2 - (j - 1) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · exact chord_even hk5 hko h.1 h.2 (by omega)

/-- In particular `J(k,j)` is complete after `h` rounds. -/
theorem chord_le_h (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2) = ⊤ := by
  have h := proc_mono k (Jg k j) (show (k - 1) / 2 - j / 2 + 1 ≤ (k - 1) / 2 by omega)
  have e := chord_theorem hk5 hko hj2 hjh
  unfold JJ at e ⊢
  rw [e] at h
  exact top_le_iff.mp h

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_self (hk : 0 < k) (u : Fin k) : cv hk (u.val : ℤ) = u := by
  apply Fin.ext
  have := cv_of_lt hk (x := (u.val : ℤ)) (by omega) (by omega)
  exact_mod_cast this

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

theorem dvd_of_emod_one (hk2 : 2 ≤ k) {a : ℤ} (h : a % k = 1) : (k : ℤ) ∣ a - 1 := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (1 : ℤ) % k = 1 from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

/-- Adjacency in `J(k,j)` by representatives. -/
theorem Jg_adj_cv (hk2 : 2 ≤ k) {j : ℕ} {x y : ℤ}
    (h : (Jg k j).Adj (cv (by omega) x) (cv (by omega) y)) :
    (y - x) % k = 1 ∨ (x - y) % k = 1 ∨ (x % k = 0 ∧ y % k = j) ∨ (x % k = j ∧ y % k = 0) := by
  have hk : 0 < k := by omega
  obtain ⟨-, h⟩ := h
  have ex := cv_val hk x
  have ey := cv_val hk y
  rw [ex, ey, ← Int.sub_emod, ← Int.sub_emod] at h
  rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> omega

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

theorem map_top_of_surj {V : Type u} {W : Type*} (φ : V ↪ W) (hφ : Function.Surjective φ) :
    (⊤ : SimpleGraph V).map φ = ⊤ := by
  ext a b
  rw [SimpleGraph.map_adj]
  simp only [top_adj]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact φ.injective.ne h
  · intro hab
    obtain ⟨a', rfl⟩ := hφ a
    obtain ⟨b', rfl⟩ := hφ b
    exact ⟨a', b', fun e => hab (by rw [e]), rfl, rfl⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {k : ℕ}

/-- **Proposition (order k).** For odd `k ≥ 5` and any graph `G` on exactly `k` vertices,
`τ_k(G) ≤ (k+1)/2`. -/
theorem solution {V : Type u} [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ (k + 1) / 2 := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  by_cases hst : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨hne, hp⟩)
        · exact h
        · exact hst x y hne hp
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  push Not at hst
  obtain ⟨x, y, hne, hp, hnadj⟩ := hst
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  -- the Hamiltonian path as a bijection `E : Fin k → V`
  let E : Fin k → V := fun t => f t.val
  have hEi : Function.Injective E := fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e)
  have hEb : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hEi, by simp [hV]⟩
  set G1 := proc k G 1 with hG1
  have hG1s : G1 = step k G := by rw [hG1, proc_succ, proc_zero]
  -- the Hamiltonian cycle E(0) E(1) ⋯ E(k-1) E(0) in G_1
  have hstep : ∀ p q : Fin k, ((q.val : ℤ) - p.val) % k = 1 → G1.Adj (E p) (E q) := by
    intro p q h
    have hpl := p.isLt
    have hql := q.isLt
    rw [hG1s]
    by_cases hpq : p.val < q.val
    · have e := emod_inj hk (lo := 0) (x := (q.val : ℤ) - p.val) (y := 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [h, Int.emod_eq_of_lt (by omega) (by omega)])
      apply le_step
      have := hf.adj p.val (by omega)
      simp only [E]
      rwa [show q.val = p.val + 1 by omega]
    · have e := emod_inj hk (lo := -(k : ℤ) + 1) (x := (q.val : ℤ) - p.val) (y := 1 - k) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [h, show (1 : ℤ) - k = 1 + k * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)])
      have hp' : p.val = k - 1 := by omega
      have hq' : q.val = 0 := by omega
      simp only [E, hp', hq']
      rw [hf.start, hf.stop]
      exact Or.inr ⟨hne.symm, hp.symm⟩
  have hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q) := by
    intro p q h
    rw [← cv_self hk p, ← cv_self hk q] at h
    rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hstep p q h
    · exact (hstep q p h).symm
    · apply hstep p q
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (q.val : ℤ) - p.val = 1 by push_cast at h2; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · apply (hstep q p _).symm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (p.val : ℤ) - q.val = 1 by push_cast at h1; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hch : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ ¬ (Jg k 1).Adj p q
  · -- a chord of the cycle: a rotated J(k,j) inside G_1
    obtain ⟨p, q, hpq, hnc⟩ := hch
    have hp := p.isLt
    have hq := q.isLt
    have hne' : p ≠ q := fun e => G1.ne_of_adj hpq (by rw [e])
    have hpv : p.val ≠ q.val := fun e => hne' (Fin.ext e)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (q.val + k - p.val) % k := ⟨_, rfl⟩
    have hdk : d < k := hd ▸ Nat.mod_lt _ hk
    have hdq : (k : ℤ) ∣ (q.val : ℤ) - (p.val + d) := by
      obtain ⟨m, hm⟩ : ∃ m, m = (q.val + k - p.val) / k := ⟨_, rfl⟩
      have h1 := Nat.mod_add_div (q.val + k - p.val) k
      rw [← hd, ← hm] at h1
      have h2 : ((d + k * m : ℕ) : ℤ) = ((q.val + k - p.val : ℕ) : ℤ) := by rw [h1]
      push_cast [show p.val ≤ q.val + k by omega] at h2
      exact ⟨(m : ℤ) - 1, by linarith⟩
    -- the cyclic distance d is not 0, 1, k-1
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at hdq
      apply hpv
      have := cv_eq_of_dvd hk hdq
      rw [Nat.cast_zero, add_zero, cv_self, cv_self] at this
      exact congrArg Fin.val this.symm
    have hd1 : d ≠ 1 ∧ d ≠ k - 1 := by
      constructor
      · intro h1; apply hnc
        have e : cv hk (q.val : ℤ) = cv hk ((p.val : ℤ) + 1) := by
          rw [h1] at hdq; exact cv_eq_of_dvd hk (by push_cast at hdq; exact hdq)
        rw [cv_self] at e
        rw [e]
        have := Jg_cyc hk2 1 (p.val : ℤ)
        rwa [cv_self] at this
      · intro h1; apply hnc
        have e : cv hk (p.val : ℤ) = cv hk ((q.val : ℤ) + 1) := by
          rw [h1] at hdq
          apply cv_eq_of_dvd hk
          obtain ⟨m, hm⟩ := hdq
          exact ⟨-m - 1, by push_cast [show 1 ≤ k by omega] at hm ⊢; linarith⟩
        rw [cv_self] at e
        rw [e]
        have := (Jg_cyc hk2 1 (q.val : ℤ)).symm
        rwa [cv_self] at this
    -- choose the shorter arc: start s, chord length j ≤ h, other end t ≡ s + j
    obtain ⟨s, t, j, hj2, hjh, hst, hadj⟩ : ∃ s t : Fin k, ∃ j : ℕ, 2 ≤ j ∧ j ≤ (k - 1) / 2 ∧
        (k : ℤ) ∣ (t.val : ℤ) - (s.val + j) ∧ G1.Adj (E s) (E t) := by
      by_cases hdh : d ≤ (k - 1) / 2
      · exact ⟨p, q, d, by omega, hdh, hdq, hpq⟩
      · refine ⟨q, p, k - d, by omega, by omega, ?_, hpq.symm⟩
        obtain ⟨m, hm⟩ := hdq
        exact ⟨-m - 1, by push_cast [show d ≤ k by omega]; linarith⟩
    -- the rotation φ(c_x) = E(c_{s+x})
    let φf : Fin k → V := fun z => E (cv hk ((s.val : ℤ) + z.val))
    have hφi : Function.Injective φf := by
      intro z w e
      have e' := hEi e
      have := cv_inj hk (lo := (s.val : ℤ)) (by omega) (by omega) (by omega) (by omega) e'
      exact Fin.ext (by omega)
    let φ : Fin k ↪ V := ⟨φf, hφi⟩
    have hφs : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φf).mpr ⟨hφi, by simp [hV]⟩).2
    have hJ : (Jg k j).map φ ≤ G1 := by
      intro a b hab
      rw [SimpleGraph.map_adj] at hab
      obtain ⟨z, w, hzw, rfl, rfl⟩ := hab
      have hz := z.isLt
      have hw := w.isLt
      rw [← cv_self hk z, ← cv_self hk w] at hzw
      change G1.Adj (E (cv hk ((s.val : ℤ) + z.val))) (E (cv hk ((s.val : ℤ) + w.val)))
      rcases Jg_adj_cv hk2 hzw with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e : cv hk ((s.val : ℤ) + w.val) = cv hk ((s.val : ℤ) + z.val + 1) := by
          apply cv_eq_of_dvd hk
          have := dvd_of_emod_one hk2 h
          rwa [show (s.val : ℤ) + w.val - ((s.val : ℤ) + z.val + 1) = (w.val : ℤ) - z.val - 1 by ring]
        rw [e]; exact hcyc _ _ (Jg_cyc hk2 1 _)
      · have e : cv hk ((s.val : ℤ) + z.val) = cv hk ((s.val : ℤ) + w.val + 1) := by
          apply cv_eq_of_dvd hk
          have := dvd_of_emod_one hk2 h
          rwa [show (s.val : ℤ) + z.val - ((s.val : ℤ) + w.val + 1) = (z.val : ℤ) - w.val - 1 by ring]
        rw [e]; exact (hcyc _ _ (Jg_cyc hk2 1 _)).symm
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        have ez : cv hk ((s.val : ℤ) + z.val) = s := by rw [h1, add_zero, cv_self]
        have ew : cv hk ((s.val : ℤ) + w.val) = t := by
          rw [h2, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
        rw [ez, ew]; exact hadj
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        have ez : cv hk ((s.val : ℤ) + w.val) = s := by rw [h2, add_zero, cv_self]
        have ew : cv hk ((s.val : ℤ) + z.val) = t := by
          rw [h1, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
        rw [ez, ew]; exact hadj.symm
    have htop : proc k G ((k - 1) / 2 + 1) = ⊤ := by
      apply top_le_iff.mp
      have h1 := proc_le_proc (k := k) hJ ((k - 1) / 2)
      rw [proc_map, show proc k (Jg k j) ((k - 1) / 2) = ⊤ from chord_le_h hk5 hko hj2 hjh,
        map_top_of_surj φ hφs, hG1, proc_proc] at h1
      exact h1
    have := runTime_le_of_top htop
    omega
  · -- G_1 is the cycle: stable
    push Not at hch
    let Eq := Equiv.ofBijective E hEb
    have hs : step k G1 = G1 := by
      ext a b
      constructor
      · rintro (h | ⟨hab, hp⟩)
        · exact h
        obtain ⟨g, hg⟩ := hp.exists_isPathFn
        have hg' : IsPathFn (Jg k 1) k (fun t => Eq.symm (g t)) (Eq.symm a) (Eq.symm b) :=
          { pos := hg.pos
            start := by rw [hg.start]
            stop := by rw [hg.stop]
            adj := fun t ht => hch _ _ (by
              change G1.Adj (Eq (Eq.symm (g t))) (Eq (Eq.symm (g (t + 1))))
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg.adj t ht)
            inj := fun t₁ t₂ h₁ h₂ e => hg.inj t₁ t₂ h₁ h₂ (Eq.symm.injective e) }
        have := hcyc _ _ (cycle_path_ends (by omega) hg')
        change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b)) at this
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      · exact Or.inl
    have : runTime k G ≤ 1 := runTime_le (by rw [proc_succ k G 1, ← hG1, hs])
    omega
