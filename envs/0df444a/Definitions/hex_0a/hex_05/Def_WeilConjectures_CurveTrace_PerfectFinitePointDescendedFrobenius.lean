-- Prove2me | Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:06.258492+00:00
-- url     : https://prove2.me/theorems/0a05b841-2467-5ceb-9190-4ecce651504b
-- title:
--   The Frobenius permutation of the points of a finite scheme
-- statement:
--   For $X\to\operatorname{Spec}k$, $k$ finite with $p^e$ elements: `descendedPointFieldIso`: the automorphism of $\operatorname{Spec}\bar k$ given by the inverse of the arithmetic Frobenius; it is compatible with the base change of $X$; `descendedPointFrobeniusPermutation`: the induced permutation of the $\bar k$-points of $X_{\bar k}$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Frobenius permutation of the points of a finite scheme -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k)) (e : ℕ) (he : Nat.card k = p ^ e)

/-- The automorphism of `Spec k̄` given by the Frobenius of `k̄` over `k`. -/
def descendedPointFieldIso : Spec (.of (AlgebraicClosure k)) ≅ Spec (.of (AlgebraicClosure k)) :=
  Scheme.Spec.mapIso (sigmaK (k := k) p e).symm.toCommRingCatIso.op

theorem descendedPointFieldIso_hom : (descendedPointFieldIso (k := k) p e).hom =
    Spec.map (CommRingCat.ofHom (sigmaK (k := k) p e).symm.toRingHom) := by rfl

include he in
theorem descendedPointFrobenius_base :
    (asIso (inv (tauSigma p c))).hom ≫ geomToSpec c =
      geomToSpec c ≫ (descendedPointFieldIso (k := k) p e).hom :=
  inv_tauSigma_comp p c e he

/-- The Frobenius permutation of the geometric points of the base change. -/
def descendedPointFrobeniusPermutation :
    FibPt (geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k)))) ≃
      FibPt (geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k)))) :=
  finitePointPermutation (geomToSpec c) (asIso (inv (tauSigma p c)))
    (descendedPointFieldIso (k := k) p e) (descendedPointFrobenius_base p c e he)

variable (F : SmallEtaleAbelianSheaf X)

variable [IsFinite c]

end WeilConjectures.CurveTrace


