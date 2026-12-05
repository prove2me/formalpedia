-- Prove2me | Definitions.hex_1d.hex_40.Def_WeilConjectures_GaloisCohomology_Cyclic
-- name    : WeilConjectures_GaloisCohomology_Cyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:28.320419+00:00
-- url     : https://prove2.me/theorems/1d40e9c8-d14c-5524-b64d-9460a965324f
-- title:
--   Cohomology of a finite cyclic group vanishes in positive degrees when H¹ and H² vanish
-- statement:
--   For a finite cyclic group $G$ and a representation $A$ of $G$ over a commutative ring $k$: if $H^1(G,A)=0$ and $H^2(G,A)=0$, then $H^{n+1}(G,A)=0$ for all $n\in\mathbb N$ (by the $2$-periodicity of the cohomology of cyclic groups).
-- source:
--   Standard (periodicity of the cohomology of finite cyclic groups). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a finite cyclic group vanishes in positive degrees when H¹ and H² vanish -/

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [IsCyclic G]

theorem isZero_of_isCyclic (A : Rep k G) (h1 : IsZero (groupCohomology A 1))
    (h2 : IsZero (groupCohomology A 2)) (n : ℕ) : IsZero (groupCohomology A (n + 1)) := by
  let : CommGroup G := IsCyclic.commGroup
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rcases Nat.even_or_odd (n + 1) with he | ho
  · have e1 := Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg (n + 1) he
    have e2 := Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg 2 even_two
    exact h2.of_iso (e1 ≪≫ e2.symm)
  · have e1 := Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg (n + 1) ho
    have e2 := Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 odd_one
    exact h1.of_iso (e1 ≪≫ e2.symm)

end WeilConjectures.GaloisCohomology


