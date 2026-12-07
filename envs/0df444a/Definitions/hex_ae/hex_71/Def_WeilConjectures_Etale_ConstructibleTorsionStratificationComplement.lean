-- Prove2me | Definitions.hex_ae.hex_71.Def_WeilConjectures_Etale_ConstructibleTorsionStratificationComplement
-- name    : WeilConjectures_Etale_ConstructibleTorsionStratificationComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:55:04.282309+00:00
-- url     : https://prove2.me/theorems/ae71f38b-5f46-5b56-ba9a-2b9740fbb345
-- title:
--   Extension by zero from a quasi-compact open is constructible
-- statement:
--   Let $X$ be a scheme whose underlying space is quasi-separated, $j:V\hookrightarrow X$ the inclusion of an open subscheme with $V$ quasi-compact, and $G$ a finite locally constant abelian sheaf on the small étale site of $V$. Then the extension by zero $j_!G$ is a constructible torsion abelian sheaf on $X_{\text{ét}}$ (`isConstructibleTorsion_shriek_opens`).
--
--   The proof uses the partition of $X$ into $V$ and its closed complement $X\setminus V$, both constructible since $V$ is a quasi-compact open of a quasi-separated space. On $X\setminus V$ the pullback of $j_!G$ is zero, and on $V$ it is isomorphic to $G$; both are finite locally constant.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.4 (tag 0F70): $j_!F$ restricts to $F$ on $U$ and has zero stalks off $U$, pp. 114–115; Lemma 71.2 (tag 095E): constructibility is detected on a partition into constructible locally closed subschemes, p. 117. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero from a quasi-compact open is constructible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

variable (V : X.Opens)

variable [QuasiSeparatedSpace X]

/-- The extension by zero of a finite locally constant sheaf along a quasi-compact open is a constructible torsion sheaf. -/
theorem isConstructibleTorsion_shriek_opens (hV : IsCompact (V : Set X))
    {G : SmallEtaleAbelianSheaf V.toScheme} (hG : IsFiniteLocallyConstant G) :
    IsConstructibleTorsion ((shriek V.ι).obj G) := by
  refine isConstructibleTorsion_of_stratification (openComplStratification V hV) ?_
  rintro ⟨_ | _⟩
  · change IsFiniteLocallyConstant ((smallEtalePullback (complι V)).obj ((shriek V.ι).obj G))
    exact (isFiniteLocallyConstant_iso (isZero_pullback_shriek V.ι (complι V) G).isoZero).mpr
      (isFiniteLocallyConstant_zero _)
  · change IsFiniteLocallyConstant ((smallEtalePullback V.ι).obj ((shriek V.ι).obj G))
    have e : (smallEtalePullback V.ι).obj ((shriek V.ι).obj G) ≅ G :=
      ((restrIsoPullback V.ι).app _).symm ≪≫ (asIso ((shriekAdj V.ι).unit.app G)).symm
    exact (isFiniteLocallyConstant_iso e).mpr hG

end WeilConjectures.Etale


