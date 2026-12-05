-- Prove2me | Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion
-- name    : WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:05:06.243153+00:00
-- url     : https://prove2.me/theorems/f34bc3d4-c1b0-565a-b03c-11ac63350d20
-- title:
--   The Kummer sequences across levels
-- statement:
--   `kummerInclusion`: the map from the Kummer sequence at level $\ell^{\nu+1}$ to that at level $\ell^{\nu+2}$, given by $\mu_{\ell^{\nu+1}}\subset\mu_{\ell^{\nu+2}}$, the identity and multiplication by $\ell$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_31.Def_WeilConjectures_HigherDirectImage_CurveH2Gen
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer sequences across levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

/-- The level `ℓ^{ν+1}`. -/
private abbrev n : ℕ := ℓ ^ (ν + 1)

/-- The inclusion `μ_{ℓ^{ν+1}} ⟶ μ_{ℓ^{ν+2}}`. -/
private def muInclusion :
    mu X (n ℓ ν) ⟶ mu X (n ℓ (ν + 1)) :=
  kernel.lift _ (kernel.ι (n ℓ ν • 𝟙 (Gm X))) (by
    change kernel.ι (n ℓ ν • 𝟙 (Gm X)) ≫ ((n ℓ ν * ℓ) • 𝟙 (Gm X)) = 0
    rw [mul_comm (n ℓ ν) ℓ, ← smul_smul, Preadditive.comp_nsmul, kernel.condition, nsmul_zero])

omit [Fact ℓ.Prime] in
@[reassoc]
private lemma muInclusion_ι :
    muInclusion (X := X) ℓ ν ≫ kernel.ι (n ℓ (ν + 1) • 𝟙 (Gm X)) =
      kernel.ι (n ℓ ν • 𝟙 (Gm X)) :=
  kernel.lift_ι _ _ _

/-- The map of Kummer sequences from level `ℓ^{ν+1}` to level `ℓ^{ν+2}`. -/
def kummerInclusion :
    Kummer.shortComplex X (n ℓ ν) ⟶ Kummer.shortComplex X (n ℓ (ν + 1)) where
  τ₁ := muInclusion ℓ ν
  τ₂ := 𝟙 _
  τ₃ := ℓ • 𝟙 _
  comm₁₂ := (muInclusion_ι ℓ ν).trans (Category.comp_id _).symm
  comm₂₃ := by
    change (𝟙 (Gm X)) ≫ ((n ℓ ν * ℓ) • 𝟙 (Gm X)) =
      (n ℓ ν • 𝟙 (Gm X)) ≫ (ℓ • 𝟙 (Gm X))
    rw [Category.id_comp, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
      smul_smul]

variable {R : Type} [CommRing R] (s : X ⟶ Spec (.of R))
  {ζ η : R} (hζ : ζ ^ n ℓ ν = 1) (hη : η ^ n ℓ (ν + 1) = 1)

set_option backward.isDefEq.respectTransparency.types false in
private lemma psiR_iotaLam (h : η ^ ℓ = ζ) :
    psiR s (n ℓ ν) hζ =
      (Functor.const X.Etaleᵒᵖ).map (iotaLam.{0} ℓ ν) ≫ psiR s (n ℓ (ν + 1)) hη := by
  ext U k
  rcases k with ⟨k⟩
  apply Gm.unit_injective
  apply Units.ext
  change (Gm.unit X (psiAppR s (n ℓ ν) hζ U.unop ⟨k⟩)).val =
    (Gm.unit X (psiAppR s (n ℓ (ν + 1)) hη U.unop ⟨mulEll ℓ ν k⟩)).val
  apply congrArg (toGammaR s U.unop)
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective k
  change ((Additive.toMul (zetaHomR (n ℓ ν) hζ k) : Rˣ) : R) =
    ((Additive.toMul (zetaHomR (n ℓ (ν + 1)) hη (mulEll ℓ ν k)) : Rˣ) : R)
  rw [← hj, mulEll_intCast]
  have hroot :
      (zetaUnitR (n ℓ (ν + 1)) hη) ^ ℓ = zetaUnitR (n ℓ ν) hζ :=
    Units.ext (by simpa [zetaUnitR, IsUnit.unit_spec] using h)
  have hpow (N : ℕ) [NeZero N] {z : R} (hz : z ^ N = 1) (i : ℤ) :
      zetaHomR N hz (i : ZMod N) = Additive.ofMul ((zetaUnitR N hz) ^ i) := by
    rw [zetaHomR, ZMod.lift_coe]
    rfl
  rw [← Int.cast_natCast, ← Int.cast_mul, hpow, hpow]
  change ((zetaUnitR (n ℓ ν) hζ ^ j : Rˣ) : R) =
    ((zetaUnitR (n ℓ (ν + 1)) hη ^ ((ℓ : ℤ) * j) : Rˣ) : R)
  rw [← hroot, ← zpow_natCast, ← zpow_mul]

end WeilConjectures.PoincareDuality.TraceFK


