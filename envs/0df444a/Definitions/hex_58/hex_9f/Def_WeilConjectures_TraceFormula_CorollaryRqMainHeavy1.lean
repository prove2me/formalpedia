-- Prove2me | Definitions.hex_58.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy1
-- name    : WeilConjectures_TraceFormula_CorollaryRqMainHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:01:48.645339+00:00
-- url     : https://prove2.me/theorems/589f0a8c-cc45-5411-88e7-ccab95e0e48d
-- title:
--   Vanishing of higher direct images along the projection to projective space
-- statement:
--   `rqVanishHyp ℓ` proves `RqVanishHyp ℓ`: for $\Omega$ algebraically closed with $\ell\ne0$ and a constructible torsion sheaf $F$ killed by $\ell$ on $\mathbb P^N_\Omega\times\mathbb P^1_\Omega$, $R^bp_{1*}F=0$ for $b>2$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a8.hex_ad.Thm_WeilConjectures_TraceFormula_Rq_isZero_higherDirectImage_P1W
import Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of higher direct images along the projection to projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false

section General

variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T)
  (he : e.hom ≫ P1W.π T = f) {F : SmallEtaleAbelianSheaf Y} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)

end General

open ModEll

theorem rqVanishHyp (ℓ : ℕ) : RqVanishHyp ℓ := by
  intro Ω _ _ hℓ N F hF hℓF b hb
  exact WeilConjectures.TraceFormula.Rq.isZero_higherDirectImage_P1W Ω (ProjSpace.π Ω N) (eSP Ω N) (eSP_hom_π Ω N) hF ℓ hℓ hℓF b hb

end WeilConjectures.TraceFormula.Rq


