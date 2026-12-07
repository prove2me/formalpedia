-- Prove2me | Definitions.hex_4d.hex_d8.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficientsHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficientsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:14:00.447972+00:00
-- url     : https://prove2.me/theorems/4dd83a72-99a7-585c-a421-746d4744596d
-- title:
--   Forgetting coefficients in compactly supported pushforward, derived
-- statement:
--   Forgetting $\mathbb Z/n$-coefficients commutes with $Rp_*\circ j_!$ (`forgetLerayShriek`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b4.hex_cd.Thm_WeilConjectures_TraceFormula_Glue_exists_forget_rightDerived_iso
import Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients

attribute [local instance] WeilConjectures.PoincareDuality.FundSucc.LC.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Forgetting coefficients in compactly supported pushforward, derived -/

open private WeilConjectures.PoincareDuality.FundSucc.LC.forgetD from Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.FundSucc.LC
open private forgetD from Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
private theorem forgetPushIso (n : ℕ) [NeZero n] {P S : Scheme.{0}} (p : P ⟶ S)
    (E : DerivedCategory.Plus (Sheaves P n)) :
    Nonempty ((forgetD S n).obj ((RΛ n p).obj E) ≅ (derivedPush p).obj ((forgetD P n).obj E)) := by
  obtain ⟨E', ⟨a⟩, ⟨b⟩⟩ := WeilConjectures.TraceFormula.Glue.exists_forget_rightDerived_iso n p E
  let e : E' ≅ (forgetD P n).obj E := DerivedCategory.Plus.ι.preimageIso
    (a ≪≫ (exactDerivedPlusFactors (forgetFunctor P n)).symm.app E)
  exact ⟨DerivedCategory.Plus.ι.preimageIso ((exactDerivedPlusFactors (forgetFunctor S n)).app _ ≪≫ b) ≪≫
    (derivedPush p).mapIso e⟩

set_option backward.isDefEq.respectTransparency.types false in

theorem forgetLerayShriek (n : ℕ) [NeZero n] {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ S) (E : DerivedCategory.Plus (Sheaves X n)) :
    Nonempty ((forgetD S n).obj ((RfShriekΛ n j p).obj E) ≅
      (lerayShriekAb j p).obj ((forgetD X n).obj E)) := by
  obtain ⟨b⟩ := forgetPushIso n p ((nativeDerivedShriekPlus j n).obj E)
  exact ⟨b ≪≫ (derivedPush p).mapIso (forgetLerayOpenShriekIso n j E)⟩

end WeilConjectures.PoincareDuality.FundSucc.LC


