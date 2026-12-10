-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.slotCount_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:39:57.24939+00:00
-- url     : https://prove2.me/submissions/18572fc0-3ab7-49fe-9c71-b865aff14b1d

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution : ∀ {N : Nat} {s1 s2 : Fin N → Bool},
    (∀ i, s1 i = true → s2 i = true) →
    (∃ k, s1 k = false ∧ s2 k = true) →
    slotCount N s1 < slotCount N s2
  | 0, _, _, _, ⟨k, _⟩ => Fin.elim0 k
  | n + 1, s1, s2, hsub, ⟨k, hk1, hk2⟩ => by
      simp only [slotCount]
      have hle_prefix : ∀ (m : Nat) (a b : Fin m → Bool),
          (∀ i, a i = true → b i = true) → slotCount m a ≤ slotCount m b := by
        intro m
        induction m with
        | zero => intro _ _ _; exact Nat.le_refl 0
        | succ m ihm =>
            intro a b hs
            simp only [slotCount]
            have h1 := ihm (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => hs i.castSucc)
            have hlast := hs ⟨m, Nat.lt_succ_self m⟩
            cases ha : a ⟨m, Nat.lt_succ_self m⟩ <;> cases hb : b ⟨m, Nat.lt_succ_self m⟩
            · simp; omega
            · simp; omega
            · exfalso; have := hlast ha; rw [hb] at this; cases this
            · simp; omega
      by_cases hkn : k.val = n
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
        rw [hkeq] at hk1 hk2
        have hpre := hle_prefix n (fun i => s1 i.castSucc) (fun i => s2 i.castSucc) (fun i => hsub i.castSucc)
        rw [hk1, hk2]; simp; omega
      · have hklt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn
        let k' : Fin n := ⟨k.val, hklt⟩
        have hkeq : k'.castSucc = k := Fin.ext rfl
        have hlt := solution (s1 := fun i => s1 i.castSucc) (s2 := fun i => s2 i.castSucc)
          (fun i => hsub i.castSucc) ⟨k', by rw [hkeq]; exact hk1, by rw [hkeq]; exact hk2⟩
        have hlast := hsub ⟨n, Nat.lt_succ_self n⟩
        cases ha : s1 ⟨n, Nat.lt_succ_self n⟩ <;> cases hb : s2 ⟨n, Nat.lt_succ_self n⟩
        · simp; omega
        · simp; omega
        · exfalso; have := hlast ha; rw [hb] at this; cases this
        · simp; omega
