-- Prove2me | Definitions.hex_6f.hex_eb.Def_HodgeComputerFormal_CechDeRham_PurityKunnethAPI
-- name    : HodgeComputerFormal_CechDeRham_PurityKunnethAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:03.582675+00:00
-- url     : https://prove2.me/theorems/6feb6859-08d2-53b3-86b1-dee819e03126
-- title:
--   PurityKunnethAPI: Thin Re-Exports of Product Support Vanishing & Below-Degree-2 Vanishing
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityKunnethAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityKunneth.lean

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
import Theorems.hex_cb.hex_74.Thm_HodgeComputer_Formal_CechDeRham_purityKunneth_prod
import Theorems.hex_9b.hex_86.Thm_HodgeComputer_Formal_CechDeRham_purityKunneth_below_two

/-!
# PurityKunnethAPI: Thin Re-Exports of Product Support Vanishing & Below-Degree-2 Vanishing
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

theorem H_dR_support_vanish_prod {K : Type u} [Field K] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme))
    (a b : ℤ)
    (hUa : ∀ p : ℤ, p < a → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p))
    (hVb : ∀ q : ℤ, q < b → Subsingleton (H_dR_support (j := V.ι) (sX := sY) rfl hY hV q)) :
    ∀ n : ℤ, n < a + b →
      Subsingleton (H_dR_support (j := (prodComplementOpen D.π₁ D.π₂ U V).ι) (sX := sP) rfl hP hW n) :=
  HodgeComputer.Formal.CechDeRham.purityKunneth_prod.{u} D U V hX hY hP hU hV hW a b hUa hVb

theorem H_dR_support_vanish_below_two {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (h0 : Function.Bijective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 0))
    (h1 : Function.Injective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 1)) :
    ∀ p : ℤ, p < 2 → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p) :=
  HodgeComputer.Formal.CechDeRham.purityKunneth_below_two.{u} sX U hX hU h0 h1

end HodgeComputer.CechDeRham


