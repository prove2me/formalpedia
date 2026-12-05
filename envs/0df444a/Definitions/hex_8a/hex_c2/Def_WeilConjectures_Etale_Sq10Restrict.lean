-- Prove2me | Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
-- name    : WeilConjectures_Etale_Sq10Restrict
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:07.406158+00:00
-- url     : https://prove2.me/theorems/8ac2f5d4-94c7-5d75-b77b-303edb61d078
-- title:
--   The open–finite exchange of sheaves for a cartesian square
-- statement:
--   For a cartesian square $(t,r,p,k)$ with $t$, $k$ open immersions and an open $i:U\to M$: `sq10Restrict` is the isomorphism $R^0r_*i_!\cong k^*p_*(it)_!$ (through $R^0r_*\cong r_*$, the unit $\mathrm{id}\cong t^*t_!$ and the base change of the pushforward); `sq10Exchange` is the transposed map $k_!R^0r_*i_!\to p_*(it)_!$ (counit of $k_!\dashv k^*$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The open–finite exchange of sheaves for a cartesian square -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The isomorphism `i_! ⋙ R⁰ r_* ≅ (i ≫ t)_! ⋙ p_* ⋙ k^*` of a cartesian square with open immersions `t`, `k`. -/
def sq10Restrict {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) (p : P ⟶ Q) (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) :
    shriek i ⋙ higherDirectImage r 0 ≅ shriek (i ≫ t) ⋙ smallEtalePushforward p ⋙ restr k :=
  Functor.isoWhiskerLeft (shriek i) (higherDirectImageZeroIso r) ≪≫
    Functor.isoWhiskerRight ((Functor.rightUnitor (shriek i)).symm ≪≫
      Functor.isoWhiskerLeft (shriek i) (asIso (shriekAdj t).unit) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shriekCompIso i t).symm (restr t)) (smallEtalePushforward r) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (shriek (i ≫ t))
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso k p r t H.flip).symm

/-- The exchange `k_! R⁰ r_* i_! ⟶ p_* (i ≫ t)_!`, adjoint to `sq10Restrict`. -/
def sq10Exchange {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) (p : P ⟶ Q) (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) :
    shriek i ⋙ higherDirectImage r 0 ⋙ shriek k ⟶ shriek (i ≫ t) ⋙ smallEtalePushforward p :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (sq10Restrict i t r p k H).hom (shriek k) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (shriek (i ≫ t))
      ((Functor.associator (smallEtalePushforward p) (restr k) (shriek k)).hom ≫
        Functor.whiskerLeft (smallEtalePushforward p) (shriekAdj k).counit ≫
        (Functor.rightUnitor (smallEtalePushforward p)).hom)

end WeilConjectures.Etale


