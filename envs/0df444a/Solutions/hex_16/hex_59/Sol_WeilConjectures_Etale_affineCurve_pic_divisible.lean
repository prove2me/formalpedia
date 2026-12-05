-- Prove2me | solution 1 for WeilConjectures.Etale.affineCurve_pic_divisible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:33:24.361271+00:00
-- url     : https://prove2.me/submissions/34ffb0d6-06fe-4538-8061-6a235d00d914

import Mathlib
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic
import Theorems.hex_7e.hex_a4.Thm_WeilConjectures_PoincareDuality_exists_smooth_compactification
import Theorems.hex_ff.hex_24.Thm_WeilConjectures_Etale_affineCurve_pic_restriction_of_excision
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineCurve_pic_divisible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- The Picard group of an affine smooth curve is $n$-divisible -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) (hn0 : n ≠ 0) (hn : (n : k) ≠ 0) :
    ∀ x : (Gm X).H 1, ∃ y, n • y = x := by
  obtain ⟨C, d, hd, hs, hC, ι, hι, hfac, -⟩ := WeilConjectures.PoincareDuality.exists_smooth_compactification c
  have h3 := (WeilConjectures.Etale.affineCurve_pic_restriction_of_excision d ι).2.2.1
  have hdiv := WeilConjectures.HigherDirectImage.Curve.pic0_divisible_of_natCast_ne_zero d n hn0 hn
  intro x
  obtain ⟨z, hz⟩ := h3 x
  obtain ⟨w, hw⟩ := hdiv z
  refine ⟨WeilConjectures.Etale.affineCurvePicRestriction ι (picEquivH1Gm d
    (@WeilConjectures.Curve.toPic k C.functionField _ _ (ffAlg d) w)), ?_⟩
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hw, hz]
end

end
