-- Prove2me | Definitions.hex_86.hex_b8.Def_WeilConjectures_Etale_TsenEtaleHeavy
-- name    : WeilConjectures_Etale_TsenEtaleHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:56.047999+00:00
-- url     : https://prove2.me/theorems/86b8479f-611a-5ffd-badd-890d0c7c42db
-- title:
--   Tsen's theorem: $\mathbb G_m$ has no higher cohomology on a function field of a curve
-- statement:
--   Let $k$ be algebraically closed and $K$ finite over $k(T)$. For every finite separable $L/K$ and every $p$, $\operatorname{Ext}^{p+1}(\mathbb Z[\operatorname{Spec}L],\mathbb G_m)=0$ on $(\operatorname{Spec}K)_{ét}$ (`ext_Gm_subsingleton_of_finite_ratFunc`), and $H^{p+1}(\operatorname{Spec}K,\mathbb G_m)=0$ (`H_Gm_subsingleton`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG): $H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$ when $K$ has transcendence degree $1$ over an algebraically closed field (Tsen), p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fc.hex_8f.Def_WeilConjectures_Etale_GaloisCartanHeavy2
import Definitions.hex_52.hex_f7.Def_WeilConjectures_Tsen_C1Heavy
import Definitions.hex_9b.hex_33.Def_WeilConjectures_Tsen_TsenHeavy2
import Definitions.hex_5a.hex_ee.Def_WeilConjectures_Etale_TsenEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tsen's theorem: $\mathbb G_m$ has no higher cohomology on a function field of a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian

namespace WeilConjectures.Etale.GaloisCech

theorem ext_Gm_subsingleton_of_finite_ratFunc (k K : Type) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (p : ℕ) :
    Subsingleton (Ext (freeSheaf (AlgebraicGeometry.Scheme.smallEtaleTopology (SpecK K))
      (etaleObj K L)) (Gm (SpecK K)) (p + 1)) :=
  ext_Gm_subsingleton Tsen.normClass_isC1 (Tsen.isC1_of_finite_ratFunc k K) L p

theorem H_Gm_subsingleton (k K : Type) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (p : ℕ) :
    Subsingleton ((Gm (SpecK K)).H (p + 1)) :=
  subsingleton_H_of_ext _ (etaleObjSelfIsTerminal K) _ _
    (ext_Gm_subsingleton_of_finite_ratFunc k K K p)

end WeilConjectures.Etale.GaloisCech


