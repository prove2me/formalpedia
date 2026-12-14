-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.renumbering_legs
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:22:13.676356+00:00
-- url     : https://prove2.me/submissions/090138e5-d1ac-401d-b192-e0845e0dea0f

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

namespace P2M_37c372ff

open MatMulPolyBarrier.Operational

noncomputable def G (θ D : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  Acoord θ D i ^ (1 - pExp θ i) * (θ j * Acoord θ D i + (1 - θ j) * Acoord θ D j) ^ pExp θ i

theorem Fstar_eq_G (θ D : Fin 3 → ℝ) : FstarTriple θ D = G θ D (idxI θ D) (idxJ θ D) := rfl

def Valid (θ D : Fin 3 → ℝ) (k i j : Fin 3) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D i ≤ D k ∧ D j ≤ D k ∧ Acoord θ D i ≤ Acoord θ D j

theorem maxIdx_ge (D : Fin 3 → ℝ) (s : Fin 3) : D s ≤ D (maxIdx D) := by
  unfold maxIdx
  split_ifs with h1 h2
  · fin_cases s <;> simp [h1.1, h1.2]
  · rw [not_and_or, not_le, not_le] at h1
    fin_cases s <;> simp <;> rcases h1 with h | h <;> linarith
  · rw [not_and_or, not_le, not_le] at h1
    rw [not_le] at h2
    fin_cases s <;> simp <;> rcases h1 with h | h <;> linarith

theorem plus_distinct : ∀ k : Fin 3, k + 1 ≠ k + 2 ∧ k + 1 ≠ k ∧ k + 2 ≠ k := by decide

theorem alg_valid (θ D : Fin 3 → ℝ) : Valid θ D (maxIdx D) (idxI θ D) (idxJ θ D) := by
  obtain ⟨h12, h1, h2⟩ := plus_distinct (maxIdx D)
  unfold Valid idxI idxJ
  split_ifs with h
  · exact ⟨h12, h1, h2, maxIdx_ge D _, maxIdx_ge D _, h⟩
  · exact ⟨h12.symm, h2, h1, maxIdx_ge D _, maxIdx_ge D _, le_of_lt (not_le.mp h)⟩

theorem three_aux : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide

theorem perm_plus (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (π (i + 1) = π i + 1 ∧ π (i + 2) = π i + 2) ∨
      (π (i + 1) = π i + 2 ∧ π (i + 2) = π i + 1) := by
  obtain ⟨h12, h1, h2⟩ := plus_distinct i
  exact three_aux (π i) (π (i + 1)) (π (i + 2))
    (fun h => h1 (π.injective h).symm) (fun h => h2 (π.injective h).symm)
    (fun h => h12 (π.injective h))

theorem pExp_perm (θ : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    pExp θ (π i) = pExp (fun s => θ (π s)) i := by
  show θ (π i) / ((1 - θ (π i + 1)) * (1 - θ (π i + 2)))
    = θ (π i) / ((1 - θ (π (i + 1))) * (1 - θ (π (i + 2))))
  rcases perm_plus π i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm (1 - θ (π i + 2))]

theorem Acoord_perm (θ D : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (s : Fin 3) :
    Acoord θ (fun t => D (π.symm t)) (π s) = Acoord (fun s => θ (π s)) D s := by
  simp [Acoord, Equiv.symm_apply_apply]

theorem G_perm (θ D : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    G θ (fun t => D (π.symm t)) (π i) (π j) = G (fun s => θ (π s)) D i j := by
  unfold G
  rw [Acoord_perm, Acoord_perm, pExp_perm]

theorem A_pos (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (hD : ∀ s, 1 ≤ D s)
    (s : Fin 3) : 0 < Acoord θ D s := by
  unfold Acoord
  have h1 := hθ s
  have h2 := hD s
  apply div_pos <;> linarith

theorem A_ge_one (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (hD : ∀ s, 1 ≤ D s)
    (s : Fin 3) : 1 ≤ Acoord θ D s := by
  unfold Acoord
  have h1 := hθ s
  have h2 := hD s
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem G_tie (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (hD : ∀ s, 1 ≤ D s)
    (a b : Fin 3) (h : Acoord θ D a = Acoord θ D b) : G θ D a b = Acoord θ D a := by
  unfold G
  rw [← h]
  have e : θ b * Acoord θ D a + (1 - θ b) * Acoord θ D a = Acoord θ D a := by ring
  rw [e, ← Real.rpow_add (A_pos θ D hθ hD a)]
  simp

theorem G_side (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (l b : Fin 3) (hl : D l = 1) :
    G θ D l b = D b ^ pExp θ l := by
  unfold G
  have hAl : Acoord θ D l = 1 := by
    unfold Acoord
    rw [hl, div_self (sub_pos.mpr (hθ l).2).ne']
  have hb : (1 - θ b) * Acoord θ D b = D b - θ b := by
    unfold Acoord
    have := (sub_pos.mpr (hθ b).2).ne'
    field_simp
  rw [hAl, hb, Real.one_rpow, one_mul]
  congr 1
  ring

theorem fin3_other : ∀ k i j x : Fin 3, i ≠ j → i ≠ k → j ≠ k → x ≠ k → x = i ∨ x = j := by
  decide

theorem fin3_third : ∀ a b : Fin 3, a ≠ b →
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ x, x ≠ a → x ≠ b → x = c := by
  decide

theorem fin3_sum (D : Fin 3 → ℝ) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    D 0 + D 1 + D 2 = D a + D b + D c := by
  rcases three_aux a b c hab hac hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases a <;> simp <;> ring

theorem val_tie (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (hD : ∀ s, 1 ≤ D s)
    (i j l k' : Fin 3) (hA : Acoord θ D i ≤ Acoord θ D j) (hl : D l = 1)
    (hij : (i = k' ∧ j = l) ∨ (i = l ∧ j = k')) :
    G θ D i j = D k' ^ pExp θ l := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hAl : Acoord θ D j = 1 := by
      unfold Acoord
      rw [hl, div_self (sub_pos.mpr (hθ j).2).ne']
    have h1 := A_ge_one θ D hθ hD i
    have hAi : Acoord θ D i = 1 := le_antisymm (hAl ▸ hA) h1
    have hDi : D i = 1 := by
      unfold Acoord at hAi
      have := (sub_pos.mpr (hθ i).2).ne'
      rw [div_eq_one_iff_eq this] at hAi
      linarith
    rw [G_tie θ D hθ hD i j (hAi.trans hAl.symm), hAi, hDi, Real.one_rpow]
  · exact G_side θ D hθ i j hl

theorem uniq (θ D : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (hD : ∀ s, 1 ≤ D s)
    (hsum : D 0 + D 1 + D 2 = 2 * max (max (D 0) (D 1)) (D 2) + 1)
    (k i j k0 i0 j0 : Fin 3) (h : Valid θ D k i j) (h0 : Valid θ D k0 i0 j0) :
    G θ D i j = G θ D i0 j0 := by
  obtain ⟨hij, hik, hjk, hDi, hDj, hA⟩ := h
  obtain ⟨hij0, hik0, hjk0, hDi0, hDj0, hA0⟩ := h0
  have hmaxk : ∀ s, D s ≤ D k := by
    intro s
    by_cases hs : s = k
    · rw [hs]
    · rcases fin3_other k i j s hij hik hjk hs with h1 | h1 <;> rw [h1] <;> assumption
  have hmaxk0 : ∀ s, D s ≤ D k0 := by
    intro s
    by_cases hs : s = k0
    · rw [hs]
    · rcases fin3_other k0 i0 j0 s hij0 hik0 hjk0 hs with h1 | h1 <;> rw [h1] <;> assumption
  by_cases hkk : k = k0
  · subst hkk
    rcases fin3_other k i j i0 hij hik hjk hik0 with h1 | h1
    · rcases fin3_other k i j j0 hij hik hjk hjk0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hij0
      · rw [h1, h2]
    · rcases fin3_other k i j j0 hij hik hjk hjk0 with h2 | h2
      · rw [h1, h2] at hA0
        have he : Acoord θ D i = Acoord θ D j := le_antisymm hA hA0
        rw [h1, h2, G_tie θ D hθ hD i j he, G_tie θ D hθ hD j i he.symm, he]
      · exact absurd (h1.trans h2.symm) hij0
  · have hDeq : D k = D k0 := le_antisymm (hmaxk0 k) (hmaxk k0)
    obtain ⟨l, hlk, hlk0, hlu⟩ := fin3_third k k0 hkk
    have hmaxval : max (max (D 0) (D 1)) (D 2) = D k := by
      apply le_antisymm (max_le (max_le (hmaxk 0) (hmaxk 1)) (hmaxk 2))
      fin_cases k <;> simp
    have hs3 := fin3_sum D k k0 l hkk (Ne.symm hlk) (Ne.symm hlk0)
    have hl1 : D l = 1 := by
      rw [hmaxval] at hsum
      linarith
    have hk0ij := fin3_other k i j k0 hij hik hjk (Ne.symm hkk)
    have hkij0 := fin3_other k0 i0 j0 k hij0 hik0 hjk0 hkk
    have hc1 : (i = k0 ∧ j = l) ∨ (i = l ∧ j = k0) := by
      by_cases hi : i = k0
      · rcases hk0ij with h' | h'
        · left; exact ⟨hi, hlu j hjk (fun h'' => hij (hi.trans h''.symm))⟩
        · exact absurd (hi.trans h') hij
      · right
        refine ⟨hlu i hik hi, ?_⟩
        rcases hk0ij with h' | h'
        · exact absurd h'.symm hi
        · exact h'.symm
    have hc2 : (i0 = k ∧ j0 = l) ∨ (i0 = l ∧ j0 = k) := by
      by_cases hi : i0 = k
      · rcases hkij0 with h' | h'
        · left; exact ⟨hi, hlu j0 (fun h'' => hij0 (hi.trans h''.symm)) hjk0⟩
        · exact absurd (hi.trans h') hij0
      · right
        refine ⟨hlu i0 hi hik0, ?_⟩
        rcases hkij0 with h' | h'
        · exact absurd h'.symm hi
        · exact h'.symm
    rw [val_tie θ D hθ hD i j l k0 hA hl1 hc1, val_tie θ D hθ hD i0 j0 l k hA0 hl1 hc2, hDeq]

theorem core (θ : Fin 3 → ℝ) (hθ : ∀ s, 0 < θ s ∧ θ s < 1) (D : Fin 3 → ℝ)
    (hD : ∀ s, 1 ≤ D s) (hsum : D 0 + D 1 + D 2 = 2 * max (max (D 0) (D 1)) (D 2) + 1)
    (π : Equiv.Perm (Fin 3)) :
    FstarTriple θ (fun t => D (π.symm t)) = FstarTriple (fun s => θ (π s)) D := by
  have hθ' : ∀ s, 0 < (fun s => θ (π s)) s ∧ (fun s => θ (π s)) s < 1 := fun s => hθ (π s)
  obtain ⟨hij, hik, hjk, hDi, hDj, hA⟩ := alg_valid θ (fun t => D (π.symm t))
  have hval : Valid (fun s => θ (π s)) D (π.symm (maxIdx (fun t => D (π.symm t))))
      (π.symm (idxI θ (fun t => D (π.symm t)))) (π.symm (idxJ θ (fun t => D (π.symm t)))) := by
    refine ⟨fun h => hij (π.symm.injective h), fun h => hik (π.symm.injective h),
      fun h => hjk (π.symm.injective h), hDi, hDj, ?_⟩
    have e1 := Acoord_perm θ D π (π.symm (idxI θ (fun t => D (π.symm t))))
    have e2 := Acoord_perm θ D π (π.symm (idxJ θ (fun t => D (π.symm t))))
    rw [Equiv.apply_symm_apply] at e1 e2
    rw [← e1, ← e2]
    exact hA
  rw [Fstar_eq_G θ, Fstar_eq_G (fun s => θ (π s))]
  have e : G θ (fun t => D (π.symm t)) (idxI θ (fun t => D (π.symm t)))
      (idxJ θ (fun t => D (π.symm t)))
      = G (fun s => θ (π s)) D (π.symm (idxI θ (fun t => D (π.symm t))))
          (π.symm (idxJ θ (fun t => D (π.symm t)))) := by
    rw [← G_perm θ D π, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [e]
  exact uniq _ D hθ' hD hsum _ _ _ _ _ _ hval (alg_valid _ D)

end P2M_37c372ff

open MatMulPolyBarrier MatMulPolyBarrier.Operational

/-- §5.7, proof of Proposition 5.9, p. 42: renumbering the legs of an expression `E ∈ F` by `π`
(leg `s` becomes leg `π(s)`) changes `F⋆_θ` into `F⋆_{θ'}`, where `θ'` is `θ` with its entries
renumbered in the same way: `θ'_s = θ_{π(s)}`, the entry of `θ` that now faces the old leg `s`. -/
theorem solution (θ : Fin 3 → ℝ) (hθ : InTheta θ) (π : Equiv.Perm (Fin 3)) (E : FExpr)
    (hE : E.WF) :
    Fstar θ (E.perm π) = Fstar (fun s => θ (π s)) E := by
  have hθ01 : ∀ s, 0 < θ s ∧ θ s < 1 := by
    intro s
    obtain ⟨hpos, hs⟩ := hθ
    refine ⟨hpos s, ?_⟩
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    fin_cases s <;> simp <;> linarith
  induction E with
  | P x y z =>
    obtain ⟨hx, hy, hz, hs⟩ := hE
    have hD : ∀ s, 1 ≤ (![(x : ℝ), (y : ℝ), (z : ℝ)] : Fin 3 → ℝ) s := by
      intro s
      fin_cases s
      · exact hx
      · exact hy
      · exact hz
    have hsum : (![(x : ℝ), (y : ℝ), (z : ℝ)] : Fin 3 → ℝ) 0 + ![(x : ℝ), (y : ℝ), (z : ℝ)] 1
        + ![(x : ℝ), (y : ℝ), (z : ℝ)] 2 = 2 * max (max (![(x : ℝ), (y : ℝ), (z : ℝ)] 0)
          (![(x : ℝ), (y : ℝ), (z : ℝ)] 1)) (![(x : ℝ), (y : ℝ), (z : ℝ)] 2) + 1 := by
      simpa using hs
    have key := P2M_37c372ff.core θ hθ01 _ hD hsum π
    have hc : ∀ u : Fin 3, (((![x, y, z] : Fin 3 → ℕ) u : ℕ) : ℝ)
        = (![(x : ℝ), (y : ℝ), (z : ℝ)] : Fin 3 → ℝ) u := by
      intro u; fin_cases u <;> rfl
    have hvec : (![(((![x, y, z] : Fin 3 → ℕ) (π.symm 0) : ℕ) : ℝ),
        (((![x, y, z] : Fin 3 → ℕ) (π.symm 1) : ℕ) : ℝ),
        (((![x, y, z] : Fin 3 → ℕ) (π.symm 2) : ℕ) : ℝ)] : Fin 3 → ℝ)
        = fun t => (![(x : ℝ), (y : ℝ), (z : ℝ)] : Fin 3 → ℝ) (π.symm t) := by
      funext t; fin_cases t <;> simp only [hc] <;> rfl
    show FstarTriple θ _ = FstarTriple _ _
    rw [hvec]
    exact key
  | dsum S T ihS ihT =>
    show Fstar θ (S.perm π) + Fstar θ (T.perm π) = Fstar _ S + Fstar _ T
    rw [ihS hE.1, ihT hE.2]
  | tens S T ihS ihT =>
    show Fstar θ (S.perm π) * Fstar θ (T.perm π) = Fstar _ S * Fstar _ T
    rw [ihS hE.1, ihT hE.2]
  | psum i S T ihS ihT =>
    show (Fstar θ (S.perm π) ^ (1 / pExp θ (π i)) + Fstar θ (T.perm π) ^ (1 / pExp θ (π i)))
        ^ pExp θ (π i) = (Fstar _ S ^ (1 / pExp _ i) + Fstar _ T ^ (1 / pExp _ i)) ^ pExp _ i
    rw [ihS hE.1, ihT hE.2.1, P2M_37c372ff.pExp_perm]
