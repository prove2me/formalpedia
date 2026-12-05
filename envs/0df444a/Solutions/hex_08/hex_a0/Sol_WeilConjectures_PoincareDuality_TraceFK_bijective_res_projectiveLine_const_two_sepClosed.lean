-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:02:17.364959+00:00
-- url     : https://prove2.me/submissions/4ff88414-4524-410d-aff6-b9023858fc36

import Mathlib
import Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Theorems.hex_d3.hex_95.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_bcMap_of_isAlgebraic
import Theorems.hex_36.hex_9b.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_res_projectiveLine_const_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two_sepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.TraceFormula.Proj (bijective_res_bcMap_of_isAlgebraic)
open WeilConjectures.Etale.ProperBaseChange (bijective_res_of_iso)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- H² of the projective line under separably closed extension -/
theorem _root_.solution (K L : Type) [Field K] [Field L]
    [IsSepClosed K] [IsSepClosed L] [Algebra K L] (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0) :
    Function.Bijective (res (P1.bcMap K L) (constZN (P1 K) m) 2) := by
  let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := φ.toRingHom.toAlgebra
  have e₁ : P1.bcMap L (AlgebraicClosure L) ≫ P1.bcMap K L =
      P1.bcMap K (AlgebraicClosure L) :=
    bcMap_comp' (IsScalarTower.algebraMap_eq K L (AlgebraicClosure L)).symm
  have e₂ : P1.bcMap (AlgebraicClosure K) (AlgebraicClosure L) ≫ P1.bcMap K (AlgebraicClosure K) =
      P1.bcMap K (AlgebraicClosure L) :=
    bcMap_comp' (RingHom.ext fun x ↦ φ.commutes x)
  rw [bijective_res_iff_comp_left (P1.bcMap L (AlgebraicClosure L)) _ _ 2
      (bijective_res_bcMap_of_isAlgebraic L (AlgebraicClosure L) _ 2), e₁, ← e₂,
    ← bijective_res_iff_comp_right _ _ _ 2 (bijective_res_bcMap_of_isAlgebraic K (AlgebraicClosure K) _ 2)]
  have hm' : (m : AlgebraicClosure K) ≠ 0 := by
    simpa using ((map_ne_zero (algebraMap K (AlgebraicClosure K))).2 hm)
  haveI : NeZero (m : AlgebraicClosure K) := ⟨hm'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  exact bijective_res_of_iso _ (constIso (P1.bcMap K (AlgebraicClosure K)) (ZN.{0} m)).symm 2
    (bijective_res_projectiveLine_const_two (P1.isPullback_bcMap _ _) m hm' hζ)

end WeilConjectures.PoincareDuality.TraceFK
end

end
