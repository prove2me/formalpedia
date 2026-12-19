-- Prove2me | solution 1 for FairFlows.claim_5_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-18T21:44:06.253589+00:00
-- url     : https://prove2.me/submissions/73bd986b-c2df-42d0-8e7c-f0b1ca38078b

import Mathlib
import Definitions.hex_c2.hex_ea.Def_FairFlows_Section5

set_option autoImplicit false

open FairFlows

namespace P2MHole01_312f6b56
theorem solution {V A : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype A]
  [inst_3 : DecidableEq A] (D : FairFlows.Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ)
  (F : Finset A) (hS : Setting51 D f g m F) (hQ : (intFlows D f g m).Nonempty) :
  ∃ z ∈ intFlows D f g m, IsPreDecMin D f g m F z := by
  let obj (z : A → ℤ) : ℕ := ((Lset g F).filter (fun e => z e = beta g F)).card
  have hvals_nonempty : ((fun z : A → ℤ => obj z) '' (intFlows D f g m)).Nonempty := by
    obtain ⟨z, hz⟩ := hQ
    exact ⟨obj z, ⟨z, hz, rfl⟩⟩
  have hmin : sInf ((fun z : A → ℤ => obj z) '' (intFlows D f g m))
      ∈ (fun z : A → ℤ => obj z) '' (intFlows D f g m) :=
    Nat.sInf_mem hvals_nonempty
  obtain ⟨z0, hz0, hobj0⟩ := hmin
  refine ⟨z0, hz0, ⟨hz0, fun y hy => ?_⟩⟩
  have hobj_y : obj y ∈ (fun z : A → ℤ => obj z) '' (intFlows D f g m) := ⟨y, hy, rfl⟩
  change obj z0 ≤ obj y
  have h0 : obj z0 = sInf ((fun z : A → ℤ => obj z) '' (intFlows D f g m)) := hobj0
  rw [h0]
  exact Nat.sInf_le hobj_y
end P2MHole01_312f6b56

/-- Claim 5.4, step 1 (pigeonhole): when `Q⃛(f,g;m)` is non-empty, a pre-dec-min flow on `F`
exists: it minimizes the number of edges of `L` carrying the value `β` (that number ranges over
`{0, …, |L|}`, so a minimum value is attained by some member of `Q⃛(f,g;m)`). -/
theorem lema_predecmin_exists {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (hS : Setting51 D f g m F)
    (hQ : (intFlows D f g m).Nonempty) :
    ∃ z ∈ intFlows D f g m, IsPreDecMin D f g m F z := by
  (first | exact P2MHole01_312f6b56.solution D f g m F hS hQ | (apply P2MHole01_312f6b56.solution <;> assumption))

namespace P2MHole02_29a3489b
theorem solution {V A : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype A]
  [inst_3 : DecidableEq A] (D : FairFlows.Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ)
  (F : Finset A) (z : A → ℤ) (e : A) (hS : Setting51 D f g m F) (he : e ∈ Lset g F) (hO1 : ↑(z e) = f e) :
  z e ≤ beta g F - (1 : ℤ) := by
  rcases hS with ⟨_, hBound, _, _, hNotTight, _, _⟩
  have hLF : e ∈ F ∧ g e = (beta g F : WithTop ℤ) := by
    dsimp [Lset] at he
    rw [Finset.mem_filter] at he
    exact he
  have hle : z e ≤ beta g F := hBound e (z e) (beta g F) hO1.symm hLF.2
  have hne : z e ≠ beta g F := by
    intro hzbe
    have ht : IsTight f g e := by
      refine ⟨beta g F, ?_, ?_⟩
      · simpa [hzbe] using hO1.symm
      · simpa using hLF.2
    exact (hNotTight e hLF.1) ht
  exact Int.le_sub_one_of_lt (lt_of_le_of_ne hle hne)
end P2MHole02_29a3489b

-- riskiest
/-- Claim 5.4, step 2a: the leaving case. An `e ∈ L` with (O1) in force, i.e.
`((z e : ℤ) : WithBot ℤ) = f e`, carries a value strictly below `β`: `f` is finite on `F` (here
`e ∈ F ⊆ L`), `f ≤ g` and `g(e) = (β : WithTop)` give `z e ≤ β`, while `(f,g)`-tightness is
forbidden on `F` and rules out `z e = β`. -/
theorem lema_z_leaves_below_beta {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (z : A → ℤ) (e : A) (hS : Setting51 D f g m F) (he : e ∈ Lset g F)
    (hO1 : ((z e : ℤ) : WithBot ℤ) = f e) :
    z e ≤ beta g F - 1 := by
  (first | exact P2MHole02_29a3489b.solution D f g m F z e hS he hO1 | (apply P2MHole02_29a3489b.solution <;> assumption))

/-- Claim 5.4, step 2b: the neither case (this covers loops: a loop has `tail e = head e`, so
it enters and leaves no set). An `e ∈ L` entering no member and leaving no member is bounded
above by `β − 1` by (O5) of `PreDecMinCriteria` itself. -/
theorem lema_z_neither_below_beta {V A : Type} [DecidableEq V] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (C : Finset (Finset V)) (z : A → ℤ) (e : A)
    (hO : PreDecMinCriteria D f g F C z) (he : e ∈ Lset g F)
    (hE : ¬ ∃ Z ∈ C, D.Enters e Z) (hL : ¬ ∃ Z ∈ C, D.Leaves e Z) :
    z e ≤ beta g F - 1 := by
  exact (hO.2.2.2.2 e he hE hL).2

/-- Claim 5.4, step 2: under (5.1), if `z ∈ Q⃛(f,g;m)` satisfies (O1)–(O5) for the dual optimal
chain `C′` and no edge of `L` enters a member of `C′` (`L′ = ∅`), then every edge of `L` carries
at most `β − 1`: an `e` leaving a member has `z(e) = f(e)` by (O1) and `z(e) = β` would make it
`(f,g)`-tight (forbidden on `F`); otherwise (O5) applies directly. -/
theorem lema_z_le_beta_minus_1 {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (C : Finset (Finset V)) (hC : IsDualOptimalChain D f g m F C) (z : A → ℤ)
    (hS : Setting51 D f g m F)
    (hz : z ∈ intFlows D f g m)
    (hO : PreDecMinCriteria D f g F C z)
    (hL' : ¬ (Lprime D g F C).Nonempty) :
    ∀ e ∈ Lset g F, z e ≤ beta g F - 1 := by
  intro e he
  -- `L′ = ∅` means no edge of `L` enters a member of `C′`
  have hE : ¬ ∃ Z ∈ C, D.Enters e Z := by
    intro h
    refine hL' ⟨e, ?_⟩
    rw [Lprime, Finset.mem_filter]
    exact ⟨he, h⟩
  by_cases hLeaves : ∃ Z ∈ C, D.Leaves e Z
  · -- `e` leaves a member: (O1) puts `z e` at `f e`, strictly below `β`
    exact lema_z_leaves_below_beta D f g m F z e hS he (hO.1 e hLeaves)
  · -- `e` enters no member and leaves none (the loop case is here): (O5)
    exact lema_z_neither_below_beta D f g m F C z e hO he hE hLeaves

namespace P2MHole03_4a9efc7e
open scoped Classical

theorem solution {V A : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype A]
  [inst_3 : DecidableEq A] (D : FairFlows.Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ)
  (F : Finset A) (hS : Setting51 D f g m F) (z : A → ℤ) (hz : z ∈ intFlows D f g m)
  (hbound : ∀ e ∈ Lset g F, z e ≤ beta g F - (1 : ℤ)) : z ∈ intFlows D f (shiftOn g (Lset g F) (-1 : ℤ)) m := by
  simp only [intFlows, feasFlows, Set.mem_setOf_eq] at hz ⊢
  constructor
  · exact hz.1
  intro e
  constructor
  · exact (hz.2 e).1
  by_cases he : e ∈ Lset g F
  · have hge : g e = ((beta g F : ℤ) : WithTop ℤ) := by
      simp only [Lset, Finset.mem_filter] at he
      exact he.2
    have hshift : (shiftOn g (Lset g F) (-1 : ℤ)) e = ((beta g F - 1 : ℤ) : WithTop ℤ) := by
      simp only [shiftOn]
      rw [if_pos he, hge, ← WithTop.coe_add, sub_eq_add_neg]
    rw [hshift]
    simp only [IsBounded, LeUpper] at ⊢
    intro k hk
    have hko : k = beta g F - 1 := (WithTop.coe_inj.1 hk).symm
    subst k
    exact (Int.cast_le).mpr (hbound e he)
  · simp only [shiftOn, if_neg he] at ⊢
    exact (hz.2 e).2
end P2MHole03_4a9efc7e

/-- Claim 5.4, step 3 (re-bounding): a `z ∈ Q⃛(f,g;m)` whose `L`-edges carry at most `β − 1`
belongs to `Q⃛(f, g⁻; m)` with `g⁻ := g − χ_L`: conservation is unchanged, the lower bound `f`
is unchanged, and on `L` the new upper bound is `g(e) − 1` (with `g(e) = (β : WithTop ℤ)`). -/
theorem lema_z_in_intFlows_gminus {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (hS : Setting51 D f g m F)
    (z : A → ℤ)
    (hz : z ∈ intFlows D f g m)
    (hbound : ∀ e ∈ Lset g F, z e ≤ beta g F - 1) :
    z ∈ intFlows D f (shiftOn g (Lset g F) (-1)) m := by
  (first | exact P2MHole03_4a9efc7e.solution D f g m F hS z hz hbound | (apply P2MHole03_4a9efc7e.solution <;> assumption))

/-- Claim 5.4 (Frank, Murota, *Fair integral network flows*, arXiv:1907.02673v5, p.14, in the proof of Theorem 5.3). Given (5.1) and a dual optimal
chain `C′`, the set `L′` of those elements of `L` that enter at least one member of `C′` is
non-empty.

**Formalization Note** Stated for every dual optimal chain. -/
theorem solution {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (hS : Setting51 D f g m F) (C : Finset (Finset V)) (hC : IsDualOptimalChain D f g m F C) :
    (Lprime D g F C).Nonempty := by
  -- a pre-dec-min flow `z` exists: `Q⃛(f,g;m)` is non-empty by (5.1)
  obtain ⟨z, hz, hpre⟩ := lema_predecmin_exists D f g m F hS hS.2.2.2.2.2.1
  -- by Theorem 5.1 (the characterization in the definition of dual optimal chain),
  -- the pre-dec-min `z` satisfies (O1)–(O5)
  have hO : PreDecMinCriteria D f g F C z := (hC.2.2 z hz).1 hpre
  by_contra hL'
  -- if `L′ = ∅`, every edge of `L` carries at most `β − 1` in `z`
  have hbound : ∀ e ∈ Lset g F, z e ≤ beta g F - 1 :=
    lema_z_le_beta_minus_1 D f g m F C hC z hS hz hO hL'
  -- hence `z` is also bounded by `g⁻ = g − χ_L`
  have hz' : z ∈ intFlows D f (shiftOn g (Lset g F) (-1)) m :=
    lema_z_in_intFlows_gminus D f g m F hS z hz hbound
  -- but (5.1) says `Q⃛(f, g⁻; m) = ∅`
  rw [hS.2.2.2.2.2.2] at hz'
  exact hz'
