-- Prove2me | Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
-- name    : FiniteFields_Etale_StratificationComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:45:19.525381+00:00
-- url     : https://prove2.me/theorems/15446c6e-722f-5e93-9c55-e3057193b75d
-- title:
--   Strata of a constructible étale stratification are locally closed
-- statement:
--   A constructible étale stratification of a scheme $X$ is a finite family of immersions $Z_i\to X$ whose images are constructible, pairwise disjoint and cover $X$. This file proves that the image of each stratum is a locally closed subset of $X$ (`ConstructibleEtaleStratification.range_locallyClosed`), since the image of an immersion is locally closed.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.5 (tag 095G), partitions adapted to a constructible sheaf, p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strata of a constructible étale stratification are locally closed -/

open CategoryTheory Limits

namespace FiniteFields.Etale

open AlgebraicGeometry Topology

universe u

noncomputable section

namespace ConstructibleEtaleStratification

variable {X Y : Scheme.{u}}

theorem range_locallyClosed (S : ConstructibleEtaleStratification X) (i : S.ι) :
    IsLocallyClosed (Set.range (S.map i)) :=
  (S.map i).isLocallyClosed_range

end ConstructibleEtaleStratification

end

end FiniteFields.Etale


