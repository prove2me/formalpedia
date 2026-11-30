-- Prove2me | Definitions.hex_89.hex_8c.Def_EvenCycleListing723_RAM_Ctx
-- name    : EvenCycleListing723_RAM_Ctx
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:26:06.705806+00:00
-- url     : https://prove2.me/theorems/898cb2de-d0b9-555c-be61-fb6e0106e859
-- title:
--   Standing context of a run of the listing program
-- statement:
--   Parameters $k,n$, limits, and a value bound $B$ dominating $n^2$, all program constants and the color table size; memory frame predicates and tactics for constant and cost side conditions.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_6f.hex_15.Def_EvenCycleListing723_RAM_Rules

set_option autoImplicit false

namespace ECL
open Light

/-- A bound for every constant occurring in the program. -/
def KC (kk : ℕ) : ℕ := nDig kk + 4 * kk + 100 + 2 ^ (sC kk - 1)

/-- The standing context of a run. -/
structure Ctx where
  kk : ℕ
  n : ℕ
  lim : Limits
  B : ℤ
  hk : 2 ≤ kk
  hl : LimOK lim B
  hKC : (KC kk : ℤ) ≤ B
  hnB : (n : ℤ) * n + 100 ≤ B
  /-- room for the color table: `NF·(n+1)` (NF = L^(s-1) s^(2^(s-1)), L = ⌈log₂ n⌉) -/
  hNF : ((Nat.clog 2 n) ^ (sC kk - 1) * sC kk ^ (2 ^ (sC kk - 1)) : ℤ) * (n + 1) + 1000 ≤ B

/-- Memory values in `[0, B]`. -/
def MB (B : ℤ) (m : ℕ → ℤ) : Prop := ∀ a, 0 ≤ m a ∧ m a ≤ B

/-- `m'` agrees with `m` on the input region and on every array not listed in `rs`. -/
def Same (n : ℕ) (rs : List ℕ) (m m' : ℕ → ℤ) : Prop :=
  (∀ a, a < 1 + n * n → m' a = m a) ∧ ∀ r, r < 20 → r ∉ rs → ∀ i, m' (cell n r i) = m (cell n r i)

theorem Same.refl (n : ℕ) (rs : List ℕ) (m : ℕ → ℤ) : Same n rs m m := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Same.trans {n : ℕ} {rs : List ℕ} {m m' m'' : ℕ → ℤ} (h1 : Same n rs m m') (h2 : Same n rs m' m'') :
    Same n rs m m'' :=
  ⟨fun a ha => (h2.1 a ha).trans (h1.1 a ha), fun r hr hn i => (h2.2 r hr hn i).trans (h1.2 r hr hn i)⟩

theorem Same.mono {n : ℕ} {rs rs' : List ℕ} {m m' : ℕ → ℤ} (h : Same n rs m m') (hs : rs ⊆ rs') :
    Same n rs' m m' :=
  ⟨h.1, fun r hr hn i => h.2 r hr (fun h' => hn (hs h')) i⟩

theorem Same.store {n r i : ℕ} {rs : List ℕ} (hr : r ∈ rs) (hr20 : r < 20) (m : ℕ → ℤ) (v : ℤ) :
    Same n rs m (Function.update m (cell n r i) v) := by
  refine ⟨fun a ha => ?_, fun r' hr' hn j => ?_⟩
  · rw [Function.update_of_ne (cell_ne_input ha).symm]
  · rw [Function.update_of_ne]
    intro h
    unfold cell at h
    have : r' = r := by omega
    exact hn (this ▸ hr)

theorem PB.mk' {B : ℤ} {σ : State} (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ B) (hm : MB B σ.mem) : PB B σ :=
  ⟨hl, hm⟩

theorem frame_bnd {B : ℤ} (args : List ℤ) (h : ∀ a ∈ args, 0 ≤ a ∧ a ≤ B) (hB : 0 ≤ B) :
    ∀ x, 0 ≤ frame args x ∧ frame args x ≤ B := by
  intro x
  simp only [frame]
  by_cases hx : x < args.length
  · rw [List.getD_eq_getElem _ _ hx]; exact h _ (List.getElem_mem hx)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, hB⟩

namespace Ctx
variable (c : Ctx)

theorem B_ge : (100 : ℤ) ≤ c.B := by have := c.hnB; nlinarith
theorem B_nonneg : (0 : ℤ) ≤ c.B := by have := c.B_ge; omega
theorem nn_le : (c.n : ℤ) * c.n ≤ c.B := by have := c.hnB; omega
theorem n_le : (c.n : ℤ) ≤ c.B := by have := c.hnB; nlinarith

theorem B4 : 1000 * c.B ≤ c.lim.word := by
  have h1 := c.B_ge
  have hw := c.hl.word
  have : c.B ≤ c.B ^ 4 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 4 := pow_le_pow_right₀ (by omega) (by norm_num)
  nlinarith

theorem addr {r i : ℕ} (hr : r < 20) (hi : (i : ℤ) ≤ c.B) : c.lim.Addr (cell c.n r i : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have hs := c.hl.space
  have h1 := c.B_ge
  have hnn := c.nn_le
  have : c.B ≤ c.B ^ 3 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 3 := pow_le_pow_right₀ (by omega) (by norm_num)
  simp only [cell]; push_cast
  nlinarith

theorem addr_lt {a : ℕ} (ha : (a : ℤ) ≤ c.B) : c.lim.Addr (a : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have hs := c.hl.space
  have h1 := c.B_ge
  have : c.B ≤ c.B ^ 3 := by
    calc c.B = c.B ^ 1 := by ring
      _ ≤ c.B ^ 3 := pow_le_pow_right₀ (by omega) (by norm_num)
  nlinarith

end Ctx

end ECL


