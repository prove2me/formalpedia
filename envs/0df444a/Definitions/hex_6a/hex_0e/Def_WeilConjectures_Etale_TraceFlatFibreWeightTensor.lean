-- Prove2me | Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor
-- name    : WeilConjectures_Etale_TraceFlatFibreWeightTensor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:09.688174+00:00
-- url     : https://prove2.me/theorems/6a0e4ec2-15f4-57e9-b849-a714963fc93f
-- title:
--   The geometric fibre of $\operatorname{Spec}S\to\operatorname{Spec}R$ is $\operatorname{Spec}(K\otimes_RS)$
-- statement:
--   For $R\to S$ and $R\to K$, the square formed by $\operatorname{Spec}(K\otimes_RS)$, $\operatorname{Spec}K$, $\operatorname{Spec}S$, $\operatorname{Spec}R$ is cartesian (`isPullback_fibreTensor`); `weightOfAlgebra` is the length of a local ring of a $k$-algebra at a prime (private).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric fibre of $\operatorname{Spec}S\to\operatorname{Spec}R$ is $\operatorname{Spec}(K\otimes_RS)$ -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat

variable (R S K : Type) [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K]

local notation "φ" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "ιK" => Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[R] S))
local notation "ιS" => Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeRight.toRingHom : S →+* K ⊗[R] S))

theorem isPullback_fibreTensor : IsPullback ιK ιS b φ :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K S)

/-- The `k`-dimension of the localization of an algebra at a prime. -/
private def weightOfAlgebra {k B : Type} [Field k] [CommRing B]
    (a : Algebra k B) (q : PrimeSpectrum B) : ℕ :=
  letI := a
  Module.finrank k (Localization.AtPrime q.asIdeal)

variable [IsAlgClosed K] [Module.Finite R S]

end WeilConjectures.Etale.TraceFlat


