-- Prove2me | Definitions.hex_9f.hex_82.Def_WeilConjectures_Etale_GeomFrobH1
-- name    : WeilConjectures_Etale_GeomFrobH1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:35.216479+00:00
-- url     : https://prove2.me/theorems/9f82ae7a-fb30-5c0a-a9d2-50b255808a30
-- title:
--   Restricting a degree-preserving map of divisor class groups to degree zero
-- statement:
--   Let $F/K$ and $F'/K'$ be function fields with principal divisors (`HasPrincipalDivisors`), and $T:\operatorname{Pic}(F/K)\to\operatorname{Pic}(F'/K')$ an additive map preserving degrees. `pic0Map T hT` is the induced additive map $\operatorname{Pic}^0(F/K)\to\operatorname{Pic}^0(F'/K')$ on classes of degree zero.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f4.hex_86.Def_WeilConjectures_Etale_GeomFrobH2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restricting a degree-preserving map of divisor class groups to degree zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures
namespace Curve

open AlgebraicCurve

variable {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
  [HasPrincipalDivisors K F] [HasPrincipalDivisors K' F']

/-- The map on degree-zero classes induced by a degree-preserving map of divisor class groups. -/
def pic0Map (T : Pic K F →+ Pic K' F') (hT : ∀ P, picDeg K' F' (T P) = picDeg K F P) :
    Pic0 K F →+ Pic0 K' F' :=
  (AddMonoidHom.ofInjective (toPic_injective (K := K') (F := F'))).symm.toAddMonoidHom.comp
    ((T.comp (toPic K F)).codRestrict _ fun x ↦ (mem_range_toPic _).2 (by
      rw [AddMonoidHom.comp_apply, hT, picDeg_toPic]))

end Curve

namespace Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyIntegral f] (e : ℕ) (he : Nat.card k = p ^ e)

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : AlgebraicClosure k) ≠ 0)
  {ζ : ℕ → AlgebraicClosure k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))
  (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)
  (hdiv : letI := ffAlg (geomToSpec f);
    ∀ y : AlgebraicCurve.Pic0 (AlgebraicClosure k) (geom f).functionField, ∃ x, ℓ • x = y)
  {r : ℕ} (hcard : letI := ffAlg (geomToSpec f); ∀ ν,
    Nat.card (tors (AlgebraicCurve.Pic0 (AlgebraicClosure k) (geom f).functionField) (ℓ ^ (ν + 1))) =
      ℓ ^ (r * (ν + 1)))

end Etale

end WeilConjectures


