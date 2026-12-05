-- Prove2me | Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
-- name    : WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:31.978364+00:00
-- url     : https://prove2.me/theorems/4db237a1-0a8b-5313-86bd-85ad6fc962cd
-- title:
--   The geometric group complex and its Frobenius over a finite field
-- statement:
--   For $c:X\to\operatorname{Spec}k$, $k$ finite of characteristic $p$, $F$ killed by $n$ with a $G$-action $\rho$: `descendedCoefficient c F`: the pullback of $F$ to $X_{\bar k}$; `descendedCoefficientKilled`, `descendedCoefficientAction`: its torsion and action; `descendedGroupComplex`: its normalized Godement complex of $\mathbb Z/n[G]$-modules on $X_{\bar k}$; `descendedGroupFrobenius p`: the endomorphism induced by the Frobenius of $X_{\bar k}$ over $X$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric group complex and its Frobenius over a finite field -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  (F : SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

/-- The pullback of a sheaf to the base change to the algebraic closure. -/
abbrev descendedCoefficient := (smallEtalePullback (pullback.fst c (toBase k))).obj F

/-- The pulled-back sheaf is killed by `n`. -/
def descendedCoefficientKilled : n • 𝟙 (descendedCoefficient c F) = 0 :=
  TorsionActions.mapKilled (smallEtalePullback (pullback.fst c (toBase k))) n F hF

/-- The group action on the pulled-back sheaf. -/
def descendedCoefficientAction : G →* End (descendedCoefficient c F) :=
  TorsionActions.mappedAction (smallEtalePullback (pullback.fst c (toBase k))) F ρ

/-- The normalized Godement complex over the algebraic closure, as group-ring modules. -/
def descendedGroupComplex : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ :=
  Godement.Normalized.groupComplex (geom c) (descendedCoefficient c F) n
    (descendedCoefficientKilled c F n hF) (descendedCoefficientAction c F ρ)

/-- The Frobenius endomorphism of the geometric group complex. -/
def descendedGroupFrobenius : End (descendedGroupComplex c F n hF ρ) :=
  Godement.groupPullback (inv (tauSigma p c)) (descendedCoefficient c F) n
      (descendedCoefficientKilled c F n hF) (descendedCoefficientAction c F ρ) ≫
    Godement.Normalized.groupCoefficientMap n
      (TorsionActions.mapKilled (smallEtalePullback (inv (tauSigma p c))) n
        (descendedCoefficient c F) (descendedCoefficientKilled c F n hF))
      (descendedCoefficientKilled c F n hF)
      (TorsionActions.mappedAction (smallEtalePullback (inv (tauSigma p c)))
        (descendedCoefficient c F) (descendedCoefficientAction c F ρ))
      (descendedCoefficientAction c F ρ) ((descendedFrobeniusIso p c).hom.app F)
      (fun g => ((descendedFrobeniusIso p c).hom.naturality (ρ g)).symm)

end WeilConjectures.CurveTrace


