-- Prove2me | Definitions.hex_b5.hex_ba.Def_WeilConjectures_HigherDirectImage_CurveLcc
-- name    : WeilConjectures_HigherDirectImage_CurveLcc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:39:46.609473+00:00
-- url     : https://prove2.me/theorems/b5bae934-31b3-5461-b4d8-ae6a3d3b4283
-- title:
--   The finiteness hypothesis on closed fibres
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. `FiniteFibreHyp q`: $H^q(X_{0,\bar s},\mathbb Z/n)$ is finite at every geometric point; `SpFibreHyp q`: `closedSp α` is bijective on $H^q(-,\mathbb Z/n)$ for every specialization $\alpha$. The file introduces `FiniteFibreHyp` and proves that constant sheaves $\mathbb Z/n$ are torsion.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e8.hex_76.Def_WeilConjectures_HigherDirectImage_CurveClosed
import Definitions.hex_ab.hex_cf.Def_WeilConjectures_HigherDirectImage_CurveRq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The finiteness hypothesis on closed fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

theorem isTorsionSheaf_const_zmod (X : Scheme.{0}) (n : ℕ) [NeZero n] :
    HenselPair.IsTorsionSheaf (const X (zmodAb.{0} n)) := by
  have hA : ∀ y : ULift.{1} (ZMod n), n • y = 0 := fun ⟨y⟩ ↦ by
    apply ULift.ext
    change n • y = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h0 : (n • 𝟙 (zmodAb.{0} n) : zmodAb.{0} n ⟶ zmodAb.{0} n) = 0 := by
    ext x
    exact congrArg ULift.down (hA x)
  have hc : (n • 𝟙 (const X (zmodAb.{0} n)) : const X (zmodAb.{0} n) ⟶ _) = 0 := by
    have := (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map_nsmul (f := 𝟙 (zmodAb.{0} n))
      (n := n)
    rw [h0, Functor.map_zero, CategoryTheory.Functor.map_id] at this
    exact this.symm
  have key : ∀ (V : X.Etale) (x : ToType ((const X (zmodAb.{0} n)).obj.obj (op V))), n • x = 0 := by
    intro V x
    let E : SmallEtaleAbelianSheaf X ⥤ Ab.{1} :=
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)
    have hE := E.map_nsmul (f := 𝟙 (const X (zmodAb.{0} n))) (n := n)
    rw [hc, Functor.map_zero, CategoryTheory.Functor.map_id] at hE
    have := congrArg (fun φ : E.obj (const X (zmodAb.{0} n)) ⟶ _ ↦ φ.hom x) hE
    exact this.symm
  intro U s
  exact ⟨⊤, (Scheme.smallEtaleTopology X).top_mem U, fun V f _ ↦
    ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), key V _⟩⟩

variable {A : Type} [CommRing A] (D : ElemFibData A) (n : ℕ) [NeZero n]

/-- `H^q(X_0, ℤ/n)` is finite at every geometric point. -/
def FiniteFibreHyp (q : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)),
    Finite (Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
      ((smallEtalePullback (i0 D s)).obj
        ((smallEtalePullback (pO D s)).obj (const D.X (zmodAb.{0} n)))) q)

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

end WeilConjectures.HigherDirectImage.Curve


