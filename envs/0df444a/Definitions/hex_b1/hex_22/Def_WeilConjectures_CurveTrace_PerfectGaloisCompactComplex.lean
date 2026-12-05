-- Prove2me | Definitions.hex_b1.hex_22.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplex
-- name    : WeilConjectures_CurveTrace_PerfectGaloisCompactComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:36.921696+00:00
-- url     : https://prove2.me/theorems/b1223f5c-d048-5782-aa4c-d53216e96fe0
-- title:
--   The regular sheaf is killed by $n$
-- statement:
--   For an étale $P$ over $X$ and $A$ killed by $n$, $\pi_*\underline A$ is killed by $n$; in particular so is $\pi_*\underline{\mathbb Z/n}$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The regular sheaf is killed by $n$ -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (P : X.Etale) (A : Ab.{1})

theorem nsmul_regularSheaf {n : ℕ} (hn : ∀ a : A, n • a = 0) :
    n • 𝟙 (regularSheaf P A) = 0 := by
  apply Sheaf.hom_ext
  ext V s
  change LocallyConstant (pullback V.unop.hom P.hom : Scheme) A at s
  apply LocallyConstant.ext
  intro x
  exact hn (s x)

theorem nsmul_regularZMod (n : ℕ) : n • 𝟙 (regularSheaf P (zmodAb.{0} n)) = 0 :=
  nsmul_regularSheaf P _ (fun ⟨a⟩ => by
    apply ULift.ext
    change n • a = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

end WeilConjectures.CurveTrace.GaloisPush


