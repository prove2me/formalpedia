-- Prove2me | solution 1 for Cycbp.pd_kpath_ends
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:27:11.522274+00:00
-- url     : https://prove2.me/submissions/9bc2263e-2364-444b-8ee8-940d645e8164

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pidx_le (ℓ : ℕ) (x : Fin (ℓ + 3)) : pidx ℓ x ≤ ℓ := by
  unfold pidx; split_ifs <;> omega

end Cycbp

namespace Cycbp

theorem pidx_spec' (ℓ : ℕ) (x : Fin (ℓ + 3)) :
    (x.val ≤ ℓ ∧ pidx ℓ x = x.val) ∨ (x.val = ℓ + 1 ∧ pidx ℓ x = 0) ∨
      (x.val = ℓ + 2 ∧ pidx ℓ x = ℓ) := by
  have := x.isLt
  unfold pidx; split_ifs <;> omega

end Cycbp

open Cycbp

/-- The ends of a `k`-vertex path in `P^Δ`. -/
theorem solution {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : k - 1 ≤ ℓ) {f : ℕ → Fin (ℓ + 3)}
    {x y : Fin (ℓ + 3)} (hf : IsPathFn (PD ℓ) k f x y) :
    (pidx ℓ x + (k - 1) = pidx ℓ y ∨ pidx ℓ y + (k - 1) = pidx ℓ x) ∨
    ((x.val = 0 ∨ x.val = ℓ + 1 ∨ x.val = k - 2) ∧
      (y.val = 0 ∨ y.val = ℓ + 1 ∨ y.val = k - 2)) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, ∀ t, j t = pidx ℓ (f t) := ⟨_, fun _ => rfl⟩
  have sp : ∀ t, ((f t).val ≤ ℓ ∧ j t = (f t).val) ∨ ((f t).val = ℓ + 1 ∧ j t = 0) ∨
      ((f t).val = ℓ + 2 ∧ j t = ℓ) := fun t => by rw [hj]; exact pidx_spec' ℓ (f t)
  have st : ∀ a b, b = a + 1 → b < k →
      (j b = j a + 1 ∨ j a = j b + 1 ∨ (j a = 0 ∧ j b = 0)) := by
    intro a b hab hb
    subst hab
    obtain ⟨-, h⟩ := hf.adj a hb
    rw [hj, hj]; omega
  have ne : ∀ a b, a < k → b < k → a ≠ b → (f a).val ≠ (f b).val := fun a b ha hb hab e =>
    hab (hf.inj a b ha hb (Fin.ext e))
  have le : ∀ t, j t ≤ ℓ := fun t => by rw [hj]; exact pidx_le ℓ (f t)
  -- an up-step from a positive index runs to the end
  have up : ∀ s, j (s + 1) = j s + 1 → 1 ≤ j s → ∀ t, s ≤ t → t < k → j t = j s + (t - s) := by
    intro s h1 h2 t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hst htk
      rcases (by omega : t = s ∨ t = s + 1 ∨ s + 2 ≤ t) with e | e | e
      · subst e; omega
      · subst e; omega
      · have a := ih (t - 1) (by omega) (by omega) (by omega)
        have b := ih (t - 2) (by omega) (by omega) (by omega)
        have c := st (t - 1) t (by omega) htk
        have d := ne (t - 2) t (by omega) htk (by omega)
        have := sp (t - 2); have := sp t; have := le (t - 1)
        omega
  -- a down-step below `ℓ` runs down to index `0`
  have down : ∀ s, j (s + 1) + 1 = j s → j s < ℓ →
      ∀ t, s ≤ t → t < k → t ≤ s + j s → j t + (t - s) = j s := by
    intro s h1 h2 t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hst htk hts
      rcases (by omega : t = s ∨ t = s + 1 ∨ s + 2 ≤ t) with e | e | e
      · subst e; omega
      · subst e; omega
      · have a := ih (t - 1) (by omega) (by omega) (by omega) (by omega)
        have b := ih (t - 2) (by omega) (by omega) (by omega) (by omega)
        have c := st (t - 1) t (by omega) htk
        have d := ne (t - 2) t (by omega) htk (by omega)
        have := sp (t - 2); have := sp t
        omega
  -- indices `1, …, ℓ − 1` carry one vertex, index `0` two
  have uniq : ∀ a b, a < k → b < k → a ≠ b → j a = j b → 0 < j a → j a < ℓ → False := by
    intro a b ha hb hab e h1 h2
    have := ne a b ha hb hab; have := sp a; have := sp b; omega
  have three : ∀ a b c, a < k → b < k → c < k → a ≠ b → a ≠ c → b ≠ c →
      j a = 0 → j b = 0 → j c = 0 → False := by
    intro a b c ha hb hc hab hac hbc ea eb ec
    have := ne a b ha hb hab; have := ne a c ha hc hac; have := ne b c hb hc hbc
    have := sp a; have := sp b; have := sp c; omega
  have v0 : ∀ t, j t = 0 → (f t).val = 0 ∨ (f t).val = ℓ + 1 := fun t h => by
    have := sp t; omega
  have vm : ∀ t, 0 < j t → j t < ℓ → (f t).val = j t := fun t h0 h => by have := sp t; omega
  rw [← hf.start, ← hf.stop, ← hj 0, ← hj (k - 1)]
  have s0 := st 0 1 rfl (by omega)
  have s1 := st 1 2 rfl (by omega)
  have s2 := st 2 3 rfl (by omega)
  have l3 := le 3
  have l0 := le 0
  rcases s0 with h0 | h0 | h0
  · -- first step up
    by_cases hj0 : 1 ≤ j 0
    · have := up 0 h0 hj0 (k - 1) (by omega) (by omega); left; omega
    · rcases s1 with h1 | h1 | h1
      · have := up 1 h1 (by omega) (k - 1) (by omega) (by omega); left; omega
      · exfalso
        rcases s2 with h2 | h2 | h2
        · exact uniq 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · omega
        · exact three 0 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) h2.2
      · exfalso; omega
  · -- first step down
    by_cases hl : j 0 < ℓ
    · by_cases hlong : k - 1 ≤ j 0
      · have := down 0 h0.symm hl (k - 1) (by omega) (by omega) (by omega); left; omega
      · obtain ⟨u, hu⟩ : ∃ u, u = j 0 := ⟨_, rfl⟩
        have du := down 0 h0.symm hl u (by omega) (by omega) (by omega)
        have du' := down 0 h0.symm hl (u - 1) (by omega) (by omega) (by omega)
        have su := st u (u + 1) rfl (by omega)
        rcases su with h | h | h
        · exact (uniq (u - 1) (u + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)).elim
        · exfalso; omega
        · by_cases hend : u + 1 = k - 1
          · rw [hend] at h
            right
            have := vm 0 (by omega) hl; have := v0 (k - 1) h.2; omega
          · have sv := st (u + 1) (u + 2) rfl (by omega)
            rcases sv with h' | h' | h'
            · exact (uniq (u - 1) (u + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)).elim
            · exfalso; omega
            · exact (three u (u + 1) (u + 2) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) h.2 h'.2).elim
    · -- `j 0 = ℓ`
      rcases s1 with h1 | h1 | h1
      · exfalso
        rcases s2 with h2 | h2 | h2
        · omega
        · exact uniq 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · omega
      · have := down 1 h1.symm (by omega) (k - 1) (by omega) (by omega) (by omega); left; omega
      · exfalso; omega
  · -- first step `v_0 w_0`
    rcases s1 with h1 | h1 | h1
    · rcases s2 with h2 | h2 | h2
      · have := up 2 h2 (by omega) (k - 1) (by omega) (by omega)
        right
        have := v0 0 h0.1; have := vm (k - 1) (by omega) (by omega); omega
      · exact (three 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          h0.1 h0.2 (by omega)).elim
      · exfalso; omega
    · exfalso; omega
    · exact (three 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h0.1 h0.2 h1.2).elim
