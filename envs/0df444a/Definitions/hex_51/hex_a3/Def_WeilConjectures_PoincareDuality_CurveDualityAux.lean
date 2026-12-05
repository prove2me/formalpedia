-- Prove2me | Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux
-- name    : WeilConjectures_PoincareDuality_CurveDualityAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:59:43.921207+00:00
-- url     : https://prove2.me/theorems/51a3cebe-9a7f-57db-8c27-525619a20dc8
-- title:
--   Torsion of the coefficient group and constant sheaves
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. `torsEquiv ν`: $\mathbb Z/\ell^{\nu+1}$ is the $\ell^{\nu+1}$-torsion of $\mathbb Q_\ell/\mathbb Z_\ell$; `ιX`: the inclusion of constant sheaves $\Lambda_\nu\to\mathbb Q_\ell/\mathbb Z_\ell$; `lcEquiv`: locally constant functions on a connected space are constants; `eUA`: $j_!$ of a constant sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion of the coefficient group and constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `ZMod (ℓ^{ν+1})` is the `ℓ^{ν+1}`-torsion of `ℚ_ℓ/ℤ_ℓ`. -/
def torsEquiv (ν : ℕ) : ZMod (ℓ ^ (ν + 1)) ≃ {q : QlZl ℓ // ℓ ^ (ν + 1) • q = 0} :=
  Equiv.ofBijective
    (fun a ↦ ⟨iotaQ0 ℓ ν a, by
      rw [iotaQ0_eq ℓ ν a (a.val : ℤ_[ℓ]) (by rw [map_natCast, ZMod.natCast_zmod_val]),
        ← map_nsmul, Padic.phi_eq_zero_iff, map_nsmul, map_natCast, ZMod.natCast_zmod_val,
        nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩)
    ⟨fun a b h ↦ by
      have h' : iotaQ0 ℓ ν a = iotaQ0 ℓ ν b := congrArg Subtype.val h
      have hi : Function.Injective (iotaQ ℓ ν) :=
        (AddCommGrpCat.mono_iff_injective _).1 (SQ_mono ℓ ν)
      exact congrArg ULift.down
        (hi (show iotaQ ℓ ν (ULift.up a) = iotaQ ℓ ν (ULift.up b) from ULift.ext _ _ h')),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨b, hb⟩ := Padic.exists_phi ℓ ν q hq
        exact ⟨PadicInt.toZModPow (ν + 1) b, Subtype.ext ((iotaQ0_eq ℓ ν _ b rfl).trans hb)⟩⟩

/-- Locally constant functions on a nonempty preconnected space are constants. -/
def lcEquiv (X : Type*) [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] (M : Type*) :
    LocallyConstant X M ≃ M where
  toFun f := f (Classical.arbitrary X)
  invFun m := LocallyConstant.const X m
  left_inv f := by
    ext x
    exact f.apply_eq_of_preconnectedSpace _ _
  right_inv _ := rfl

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

/-- The inclusion of the constant sheaf `Λ_ν` into the constant sheaf `ℚ_ℓ/ℤ_ℓ`. -/
abbrev ιX (X : Scheme.{0}) (ν : ℕ) : const X (Lam.{0} ℓ ν) ⟶ qSh ℓ X :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaQ ℓ ν)

/-- `j_!` of the constant sheaf on the complement, as `j_!` of the restricted constant sheaf. -/
def eUA (A : Ab.{1}) :
    (shriek (jCompl i)).obj (const (openCompl i).toScheme A) ≅
      (shriek (jCompl i)).obj ((restr (jCompl i)).obj (const Cb A)) :=
  (shriek (jCompl i)).mapIso
    (((restrIsoPullback (jCompl i)).app _) ≪≫ constIso (jCompl i) A).symm

end WeilConjectures.PoincareDuality.CurveDu


