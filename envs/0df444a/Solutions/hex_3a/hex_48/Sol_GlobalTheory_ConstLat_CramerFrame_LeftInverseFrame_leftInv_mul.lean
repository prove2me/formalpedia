-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame.leftInv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:36.137484+00:00
-- url     : https://prove2.me/submissions/a5f7207f-3fec-46e9-b1ef-5cb3c6342b66

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_e0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegular
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_ConstLat_CramerFrame_LeftInverseFrame_leftInv_eq
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {R : Type} [CommRing R] {g : ℕ}
namespace GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame
theorem _root_.solution (M : Matrix (Fin (g + g)) (Fin g) R) (τ : Fin g → Fin (g + g))
    (hdet : ((rowSel τ : Matrix (Fin g) (Fin (g + g)) R) ⬝ₘ M).det = 1) : leftInv M τ ⬝ₘ M = 1 := by
  rw [leftInv_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)]
end GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame
