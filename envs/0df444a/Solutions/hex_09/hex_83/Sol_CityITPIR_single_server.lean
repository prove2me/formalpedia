-- Prove2me | solution 1 for CityITPIR.single_server
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T04:04:21.239201+00:00
-- url     : https://prove2.me/submissions/bf505ff8-bc54-480a-babd-1e515c05e225

import Mathlib
import Definitions.hex_3c.hex_3b.Def_CityITPIR


namespace CityITPIR

open Finset

theorem single_server' {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Unit → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)]
    (hn : 0 < n) (P : Scheme Unit (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    2 ^ n ≤ Fintype.card (A ()) ∧ n ≤ P.commBits := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let ω0 : Ω := Classical.arbitrary Ω
  let q : Q () := P.query i0 ω0 ()
  have hex : ∀ i : Fin n, ∃ ω, P.query i ω () = q := by
    intro i
    have h1 : 0 < (univ.filter fun ω => P.query i0 ω () = q).card :=
      Finset.card_pos.mpr ⟨ω0, by simp [q]⟩
    rw [hp () i0 i q] at h1
    obtain ⟨ω, hω⟩ := Finset.card_pos.mp h1
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩
  choose w hw using hex
  have hinj : Function.Injective fun x : Fin n → Bool => P.answer () q x := by
    intro x y hxy
    funext i
    have hx := hc x i (w i)
    have hy := hc y i (w i)
    simp only [Scheme.output] at hx hy
    rw [← hx, ← hy]
    have : (fun s : Unit => P.answer s (P.query i (w i) s) x) =
        fun s => P.answer s (P.query i (w i) s) y := by
      funext s; cases s; rw [hw i]; exact hxy
    rw [this]
  have hcard : 2 ^ n ≤ Fintype.card (A ()) := by
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact this
  refine ⟨hcard, ?_⟩
  unfold Scheme.commBits
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have : n ≤ Nat.clog 2 (Fintype.card (A ())) := by
    calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by norm_num)).symm
      _ ≤ _ := Nat.clog_mono_right 2 hcard
  exact le_add_left this

end CityITPIR

open CityITPIR

theorem solution {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Unit → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)]
    (hn : 0 < n) (P : Scheme Unit (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    2 ^ n ≤ Fintype.card (A ()) ∧ n ≤ P.commBits :=
  single_server' hn P hc hp
