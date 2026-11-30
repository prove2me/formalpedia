-- Prove2me | Definitions.hex_1e.hex_5a.Def_ChapterA1e
-- name    : ChapterA1e
-- status  : Definition
-- author  : @leonardopedro
-- created : 2026-10-10T06:51:14.828978+00:00
-- url     : https://prove2.me/theorems/1e5a5137-d194-4648-baa1-75511175b3ff
-- title:
--   Chapter A1e
-- statement:
--   Formal definitions for the timepiece Lean 4 formalization (source chapter `BookProof/ChapterA1e.lean`): generated def bundle for ChapterA1e. See BookProof/ChapterA1e.lean for full context.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterA1e.lean

import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_3e.hex_64.Def_ChapterA1
import Definitions.hex_ea.hex_92.Def_ChapterA1b
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Definitions.hex_e2.hex_cc.Def_ChapterA1d
import Definitions.hex_99.hex_bf.Def_Complexification
import Mathlib


/-!
# Chapter A, §A.1 — the `V ⊕ V̄` splitting of a realified irreducible system (work-package N1)

This file continues work-package **N1** of `FORMALIZATION_ROADMAP.md` (§A.1,
Props 11/12).  Building on the realification correspondence of
`BookProof/ChapterA1d.lean` (the canonical R-imaginary operator `Jmap : u ↦ i·u`
and the criterion `complex_irreducible_iff_no_Jinvariant_subsystem`), we
establish the *structural dichotomy* underlying the R-pseudoreal / R-complex
cases of Prop 11/12:

> **`realification_splits`.**  If a complex system `(M, V)` is irreducible and
> `Y` is a real subsystem of its realification `(M, V^r)`, then either `Y` is
> trivial (`⊥` or `⊤`), or `V` splits as the (closure of the) internal direct
> sum `Y ⊕ J Y` — i.e. `Y ⊓ J Y = ⊥` and `(Y ⊔ J Y)‾ = ⊤`.

Here `J Y := Jmap '' Y` is the image of `Y` under the R-imaginary operator.
Both `Y ⊓ J Y` and the topological closure `(Y ⊔ J Y)‾` are `J`-invariant
subsystems, hence trivial by complex irreducibility (via
`complex_irreducible_iff_no_Jinvariant_subsystem`); the three cases of the
dichotomy are the resulting possibilities.  This is exactly the `V ⊕ V̄`
conjugate-space decomposition of a reducible realification that the roadmap
flags as the remaining ingredient of the R-pseudoreal / R-complex classification.

Everything here is intended to be `sorry`-free and `axiom`-free (only `propext`,
`Classical.choice`, `Quot.sound`).
-/

open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace BookProof.ChapterA

attribute [local instance] InnerProductSpace.rclikeToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **The image `J Y := Jmap '' Y`** of a real subspace under the R-imaginary
operator `Jmap : u ↦ i·u`. -/
noncomputable def JY (Y : Submodule ℝ V) : Submodule ℝ V :=
  Y.map (Jmap.toLinearIsometry.toLinearMap)











/-
**`J Y` is a subsystem** of the realification whenever `Y` is: `Jmap`
commutes with every realified (`ℂ`-linear) operator.
-/


/-! ## The `J`-invariant subsystems `Y ⊓ J Y` and `(Y ⊔ J Y)‾` -/



/-
`Y ⊓ J Y` is a subsystem of the realification whenever `Y` is.
-/






/-
The topological closure `(Y ⊔ J Y)‾` is a subsystem of the realification
whenever `Y` is (a closed `M`-invariant subspace containing the `M`-invariant
algebraic sum `Y ⊔ J Y`).
-/


/-! ## Headline: the `V ⊕ V̄` dichotomy -/

/-
**`realification_splits` (§A.1, the `V ⊕ V̄` decomposition).**  If a complex
system `(M, V)` is irreducible and `Y` is a real subsystem of its realification
`(M, V^r)`, then either `Y` is trivial, or `V` is the closure of the internal
direct sum `Y ⊕ J Y`: `Y ⊓ J Y = ⊥` and `(Y ⊔ J Y)‾ = ⊤`.

The two `J`-invariant subsystems `Y ⊓ J Y` and `(Y ⊔ J Y)‾` are each `⊥` or `⊤`
by `complex_irreducible_iff_no_Jinvariant_subsystem`; the possible combinations
give exactly the three cases (the `Y ⊓ J Y = ⊤` case forces `Y = ⊤`, the
`(Y ⊔ J Y)‾ = ⊥` case forces `Y = ⊥`, and the remaining case is the direct-sum
splitting).
-/




end BookProof.ChapterA


