-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.tauCls_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:10:04.654802+00:00
-- url     : https://prove2.me/submissions/9b966067-467b-41be-9852-d6ea4a9475fe

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_7b.hex_61.Thm_GlobalTheory_LocM_Bdy_tauCls_add
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_LocM_Bdy_psiCls_neg
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution (a : Dg.toPre.X) : tauCls Dg a a = psiCls Dg a ^ 2 := by
  have h0 := congrArg Additive.ofMul (tauCls_add Dg 0 0 0)
  have h1 := congrArg Additive.ofMul (tauCls_add Dg a (-a) a)
  apply Additive.ofMul.injective
  simp only [tauCls, ofMul_mul, ofMul_inv, add_zero, zero_add, add_neg_cancel, neg_add_cancel, psiCls_neg, ofMul_pow] at h0 h1 ⊢
  rw [← sub_eq_zero] at h0 h1 ⊢
  have : ∀ {x y z : Additive (Cls R)}, x = 0 → y = 0 → z = -y - x - x → z = 0 := fun hx hy hz => by rw [hz, hx, hy]; simp
  refine this h0 h1 ?_
  rw [two_nsmul]
  abel
end GlobalTheory.LocM.Bdy
