-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.universalHomeo_pullbackCoeff_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:29:00.327251+00:00
-- url     : https://prove2.me/submissions/46d7cec3-3452-4534-8a87-907a8892e366

import Mathlib
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
import Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.universalHomeo_pullbackCoeff_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

theorem res_freeTerminal_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) (y : SmallEtaleCohomology X F q) :
    GabberAffine.res f F q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) F q y) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) ((smallEtalePullback f).obj F) q
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).unit.app F) q y) := by
  have h := res_freeTerminal_coefficient f F ((smallEtalePullback f).obj F) (𝟙 _) q y
  rw [Ext.comp_mk₀_id, Adjunction.homEquiv_id] at h
  exact h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Universal homeomorphisms do not change cohomology -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).unit.app F) q) := by
  let a := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
    (termIsTerminal X)) F q
  let b := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
    (termIsTerminal Y)) ((smallEtalePullback f).obj F) q
  have hr := HigherDirectImage.Res.bijective_res_of_universalHomeo f F q
  refine ⟨?_, ?_⟩
  · intro x y h
    apply a.injective
    apply hr.1
    rw [res_freeTerminal_unit, res_freeTerminal_unit, h]
  · intro z
    obtain ⟨v, hv⟩ := hr.2 (b z)
    obtain ⟨x, hx⟩ := a.surjective v
    refine ⟨x, b.injective ?_⟩
    apply (res_freeTerminal_unit f F q x).symm.trans
    change GabberAffine.res f F q (a x) = b z
    rw [hx]
    exact hv

end WeilConjectures.PoincareDuality.TraceFK
end

end
