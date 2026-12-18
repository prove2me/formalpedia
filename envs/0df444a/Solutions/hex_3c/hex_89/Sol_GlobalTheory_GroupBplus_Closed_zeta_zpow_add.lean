-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Closed.zeta_zpow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:51:15.411773+00:00
-- url     : https://prove2.me/submissions/416ac19c-66bf-4f08-b228-e10211220117

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEq
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_41.hex_33.Thm_GlobalTheory_ShFam_Pad_HTBound_pow_eq_one
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {k : Type} [Field k]
  {Dw : Datum H} {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k}
  (tw : GG.TorsionTower t.G) (I : GeomTate Dw t)
omit [Fact p.Prime]
namespace GlobalTheory.GroupBplus.Closed
theorem _root_.solution (hp : 0 < p) (n : ℕ) (x y : ℤ) :
    I.ζ (p ^ n) ^ (x + p ^ n • y) = I.ζ (p ^ n) ^ x := by
  rw [zpow_add, nsmul_eq_mul, zpow_mul, zpow_natCast, (I.ζ_prim (p ^ n) (pow_pos hp n)).pow_eq_one,
    one_zpow, _root_.mul_one]
end GlobalTheory.GroupBplus.Closed
