-- Prove2me | Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
-- name    : WeilConjectures_Etale_MayerVietorisEtaleComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:15.251086+00:00
-- url     : https://prove2.me/theorems/dd121cce-3d2a-5bc0-a1fa-81e8fcc36a7d
-- title:
--   Exactness of the étale Mayer–Vietoris sequence of free sheaves
-- statement:
--   Let $U,V\to X$ be étale monomorphisms whose images cover $X$. The sequence $0\to\mathbb Z[U\times_XV]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free abelian sheaves on $X_{ét}$ (`etaleMVShortComplex U V`) is short exact (`etaleMV_shortExact`). This complements the published bundle on the étale Mayer–Vietoris sequence.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50): Mayer-Vietoris for étale cohomology, p. 73. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_45.hex_ef.Def_WeilConjectures_Etale_MayerVietorisEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of the étale Mayer–Vietoris sequence of free sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}}

section

variable (U V : X.Etale)

variable [Mono U.hom] [Mono V.hom] (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)

include hUV

theorem etaleMV_shortExact : (etaleMVShortComplex U V).ShortExact :=
  mvShortComplex_shortExact _ (etaleInter_isPullback U V) (ofTwoArrows_toTermObj_mem U V hUV)

variable (G : SmallEtaleAbelianSheaf X)

end

end WeilConjectures.Etale


