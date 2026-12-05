-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSuccOneNbhd.sf_map_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:34.655255+00:00
-- url     : https://prove2.me/submissions/6c322aef-a7d6-4ae5-ac72-b9f2dcb36993

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSuccOneNbhd.sf_map_eq_zero_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace

namespace WeilConjectures.PoincareDuality.FundSuccOneNbhd

/-- A map vanishes on a stalk iff its image does -/
theorem _root_.solution {T : Scheme.{0}} (Φ : (smallEtaleSiteTopology T).Point.{0})
    {N M : SmallEtaleAbelianSheaf T} (u : N ⟶ M) :
    (sf Φ).map u = 0 ↔ IsZero ((sf Φ).obj (Limits.image u)) := by
  constructor
  · intro h
    have h1 : (sf Φ).map (factorThruImage u) ≫ (sf Φ).map (image.ι u) = 0 := by
      rw [← Functor.map_comp, image.fac, h]
    have h2 : (sf Φ).map (factorThruImage u) = 0 :=
      (cancel_mono ((sf Φ).map (image.ι u))).1 (by rw [h1, zero_comp])
    exact IsZero.of_epi_eq_zero _ h2
  · intro h
    rw [← image.fac u, Functor.map_comp, h.eq_of_tgt ((sf Φ).map (factorThruImage u)) 0,
      zero_comp]

end WeilConjectures.PoincareDuality.FundSuccOneNbhd
end

end
