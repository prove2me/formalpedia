-- Prove2me | Definitions.hex_7b.hex_fd.Def_EvenCycleListing723_RAM_Call
-- name    : EvenCycleListing723_RAM_Call
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:31:46.095741+00:00
-- url     : https://prove2.me/theorems/7bfd7e40-1431-5546-a82e-4062b59ded16
-- title:
--   Using procedure specifications at call sites
-- statement:
--   A call rule: a procedure satisfying its specification can be called with argument expressions evaluating to the specified arguments; lookup of the procedure bodies.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_ea.hex_de.Def_EvenCycleListing723_RAM_Specs

set_option autoImplicit false

namespace ECL
open Light

/-- Use a procedure specification at a call site `.call p (C 0 :: argsE) x`. -/
theorem SpecP.call {c : Ctx} {h : ℕ} {body : Stmt} {args : List ℤ} {Pre : (ℕ → ℤ) → Prop}
    {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP c h body args Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {argsE : List Expr} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : (prog c.kk)[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hsafe : ∀ e ∈ argsE, e.Safe c.lim σ) (hvals : argsE.map (·.val σ) = args)
    (hargs : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) (hstd : Std c σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ m' r, Std c m' → 0 ≤ r → r ≤ c.B → Post σ.mem m' r →
      Q ⟨Function.update σ.loc x r, m'⟩)
    (hT : (argsE.map Expr.cost).sum + 3 + T σ.mem ≤ TT) :
    Ends c.lim (prog c.kk) d (.call p (C 0 :: argsE) x) σ TT Q := by
  have := hs hargs (d + 1) σ.mem hd hstd hpre
  have hv : (C 0 :: argsE).map (·.val σ) = 0 :: args := by simp [hvals, C, Expr.val]
  rw [← hv] at this
  have hsafe' : ∀ e ∈ C 0 :: argsE, e.Safe c.lim σ := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · show ((0 : ℕ) : ℤ) ≤ c.lim.word
      have := c.B4; have := c.B_ge; push_cast; omega
    · exact hsafe e he
  refine Ends.call' (T σ.mem) hsafe' hp hd' (Ends.mono' this le_rfl ?_) ?_
  · rintro σ' ⟨h1, h2, h3, h4⟩
    exact hQ _ _ h1 h2 h3 h4
  · simp only [List.map_cons, List.sum_cons, C, Expr.cost]; omega

/-- The procedures of `prog`, by number. -/
theorem prog_get (kk : ℕ) :
    (prog kk)[0]? = some (mainB kk) ∧ (prog kk)[1]? = some (initLB kk) ∧
    (prog kk)[2]? = some initBitsB ∧ (prog kk)[3]? = some initFamB ∧
    (prog kk)[4]? = some (enumB kk) ∧ (prog kk)[5]? = some initAdjB ∧
    (prog kk)[6]? = some findRootB ∧ (prog kk)[7]? = some roundsB ∧
    (prog kk)[8]? = some processB ∧ (prog kk)[9]? = some (bfsB kk) ∧
    (prog kk)[11]? = some oneColB ∧ (prog kk)[12]? = some deleteB ∧
    (prog kk)[13]? = some (assignB kk) ∧ (prog kk)[14]? = some (pruneB kk) ∧
    (prog kk)[15]? = some clearBallB ∧ (prog kk)[16]? = some (buildOutB kk) ∧
    (prog kk)[17]? = some runDfsB ∧ (prog kk)[18]? = some clearColB ∧
    (prog kk)[19]? = some (dfsB kk) ∧ (prog kk)[20]? = some (completeB kk) ∧
    (prog kk)[21]? = some (emitB kk) := by
  simp [prog]

end ECL


