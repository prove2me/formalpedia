-- Prove2me | Definitions.hex_6f.hex_15.Def_EvenCycleListing723_RAM_Rules
-- name    : EvenCycleListing723_RAM_Rules
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:22:15.325856+00:00
-- url     : https://prove2.me/theorems/6f15eee4-04e8-45fd-babe-4ed0fead9150
-- title:
--   A counted for-loop rule for the light language
-- statement:
--   Loop rule for `forL x lo hi body`: from an invariant indexed by the loop counter and per-iteration cost bounds, the loop ends within the summed cost.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_0d.hex_db.Def_EvenCycleListing723_RAM_Program
import Mathlib

set_option autoImplicit false

namespace ECL
open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Generic counted for-loop rule for `forL x lo hi body` running j = a, …, b-1.
`I j σ` is the invariant before iteration j (with `σ.loc x = j`). The body must keep `loc x`. -/
theorem Ends.forL' {σ : State} {x : ℕ} {lo hi : Expr} {body : Stmt} {Q : State → Prop} {T : ℕ}
    (a b : ℕ) (hab : a ≤ b) (I : ℕ → State → Prop) (cb : ℕ → ℕ)
    (hlo : lo.Safe lim σ) (hloval : lo.val σ = a)
    (hinit : I a { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hcond : ∀ j σ', a ≤ j → j ≤ b → I j σ' → σ'.loc x = j ∧ hi.Safe lim σ' ∧ hi.val σ' = b)
    (hincr : ∀ j σ', a ≤ j → j < b → I j σ' → ((j : ℤ) + 1) ≤ lim.word)
    (hbody : ∀ j σ', a ≤ j → j < b → I j σ' →
      Ends lim P d body σ' (cb j) (fun σ'' => σ''.loc x = j ∧
        I (j + 1) { σ'' with loc := Function.update σ''.loc x ((j : ℤ) + 1) }))
    (hQ : ∀ σ', I b σ' → Q σ')
    (hT : lo.cost + 1 + (∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4))) + (hi.cost + 3) ≤ T) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  unfold forL
  refine Ends.seq' (lo.cost + 1)
    ((∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4))) + (hi.cost + 3))
    (Ends.set' hlo le_rfl ?_) (by omega)
  rw [hloval]
  -- the while loop, indexed by the number of completed rounds
  let J : ℕ → State → Prop := fun i σ' => I (a + i) σ'
  have key := Ends.while (lim := lim) (P := P) (d := d)
    (c := .lt (V x) hi) (s := .seq body (.set x (addE (V x) (C 1)))) (Q := Q)
    J (b - a) (fun i => cb (a + i) + 4) (by simpa [J] using hinit) ?_ ?_
  · refine Ends.mono' key ?_ (fun _ h => h)
    simp only [Cond.cost, Expr.cost, V]
    have : ∑ i ∈ Finset.range (b - a), (1 + hi.cost + 1 + 1 + (cb (a + i) + 4)) =
        ∑ j ∈ Finset.Ico a b, (hi.cost + 3 + (cb j + 4)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; omega
  · intro i σ' hi' hJ
    obtain ⟨hx, hs, hv⟩ := hcond (a + i) σ' (by omega) (by omega) hJ
    refine ⟨⟨trivial, hs⟩, ?_, ?_⟩
    · show (V x).val σ' < hi.val σ'
      rw [val_V, hx, hv]; push_cast; omega
    · refine Ends.seq' (cb (a + i)) 4 ?_ (le_refl _)
      refine Ends.mono' (hbody (a + i) σ' (by omega) (by omega) hJ) le_rfl ?_
      rintro σ'' ⟨hx'', hI''⟩
      refine Ends.set' ⟨trivial, ?_, ?_⟩ (by simp [Expr.cost, addE, V, C]) ?_
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have := hincr (a + i) σ' (by omega) (by omega) hJ
        push_cast; omega
      · show |σ''.loc x + 1| ≤ lim.word
        have := hincr (a + i) σ' (by omega) (by omega) hJ
        rw [hx'', abs_of_nonneg (by positivity)]; push_cast at this ⊢; omega
      · show J (i + 1) _
        simp only [J, addE, Expr.val, Op.eval, val_V, val_C, hx'']
        rw [show a + (i + 1) = a + i + 1 by ring]
        push_cast at hI'' ⊢
        exact hI''
  · intro σ' hJ
    obtain ⟨hx, hs, hv⟩ := hcond (a + (b - a)) σ' (by omega) (by omega) hJ
    refine ⟨⟨trivial, hs⟩, ?_, hQ σ' (by simpa [J, show a + (b - a) = b by omega] using hJ)⟩
    show ¬ (V x).val σ' < hi.val σ'
    rw [val_V, hx, hv]; push_cast; omega

end

end ECL


