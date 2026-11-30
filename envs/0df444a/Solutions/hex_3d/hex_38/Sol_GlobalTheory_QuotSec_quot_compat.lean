-- Prove2me | solution 1 for GlobalTheory.QuotSec.quot_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:48:09.160494+00:00
-- url     : https://prove2.me/submissions/18ac2b48-df64-4564-8977-940d8b8f35a9

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_QuotSec_rs_rs
import Theorems.hex_89.hex_36.Thm_GlobalTheory_QuotSec_coe_res
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_QuotSec_rs_coe_inv
import Theorems.hex_5f.hex_2b.Thm_GlobalTheory_QuotSec_res_g_self
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.QuotSec
variable {X : Scheme.{0}}
namespace GlobalTheory.QuotSec
theorem _root_.solution (P Q : LB X) (hQ : Q.IsLB) (a : ∀ p₁ q, Γ(X, P.U p₁ ⊓ Q.U q)ˣ) (ha : GenRel P Q a)
    (σ : LB.Sec P) (q : Q.ι) (p₁ p₁' : P.ι) :
    rs (inf_le_left : (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q) ≤ P.U p₁ ⊓ Q.U q)
      ((((a p₁ q)⁻¹ : Γ(X, P.U p₁ ⊓ Q.U q)ˣ) : Γ(X, P.U p₁ ⊓ Q.U q)) *
        rs (inf_le_left : P.U p₁ ⊓ Q.U q ≤ P.U p₁) (σ.f p₁)) =
    rs (inf_le_right : (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q) ≤ P.U p₁' ⊓ Q.U q)
      ((((a p₁' q)⁻¹ : Γ(X, P.U p₁' ⊓ Q.U q)ˣ) : Γ(X, P.U p₁' ⊓ Q.U q)) *
        rs (inf_le_left : P.U p₁' ⊓ Q.U q ≤ P.U p₁') (σ.f p₁')) := by
  have e := ha p₁ q p₁' q
  rw [res_g_self Q hQ q, inv_one, _root_.mul_one] at e
  have hσ := congrArg (rs (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
        (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q) ≤ P.U p₁ ⊓ P.U p₁')) (σ.compat p₁ p₁')
  simp only [map_mul, rs_rs] at hσ ⊢
  rw [rs_coe_inv, rs_coe_inv, e, hσ, ← coe_res, mul_inv_rev, Units.val_mul, _root_.mul_assoc,
    Units.inv_mul_cancel_left]
end GlobalTheory.QuotSec
