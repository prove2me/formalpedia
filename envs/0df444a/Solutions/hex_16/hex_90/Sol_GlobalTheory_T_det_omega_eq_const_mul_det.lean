-- Prove2me | solution 1 for GlobalTheory.T.det_omega_eq_const_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:26:10.537735+00:00
-- url     : https://prove2.me/submissions/85846be0-4ca0-4fcc-9cf9-5f077b33ecf2

import Mathlib
import Definitions.hex_b1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetOmegaEqConstMulDet
import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_62.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFderivEqZero
import Definitions.hex_fb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetOmegaEqConstMulDetStatement
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_UnifDet_detOmega_eq_const_mul_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} (X : Obj F 𝔠 (Sp ℂ)) (L : LB X.A.left)
    (u : HolUnif X.A L (Module.finrank ℚ F)) (δ : X.DetOmega), ∃ C : ℂ,
    ∀ (v : Fin (Module.finrank ℚ F) → X.Lie) (W : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ),
      (∀ j, u.IsDiff (W j) (v j).hom) → δ v = C * W.det := by
  first | exact @GlobalTheory.UnifDet.detOmega_eq_const_mul_det | exact GlobalTheory.UnifDet.detOmega_eq_const_mul_det | (intros; apply GlobalTheory.UnifDet.detOmega_eq_const_mul_det <;> assumption)
end _root_.GlobalTheory.T
