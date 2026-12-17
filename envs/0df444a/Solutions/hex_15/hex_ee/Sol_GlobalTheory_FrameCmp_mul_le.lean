-- Prove2me | solution 1 for GlobalTheory.FrameCmp.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:43.818154+00:00
-- url     : https://prove2.me/submissions/d3dfb149-4f16-439b-a991-9fb52f3372c9

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
import Theorems.hex_24.hex_6f.Thm_GlobalTheory_FrameCmp_sum_le
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
namespace GlobalTheory.FrameCmp
theorem _root_.solution (hw : IsNonarchimedean w) {m n o : Type} [Fintype n] (A : Matrix m n K) (B : Matrix n o K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ i j, w (A i j) ≤ a) (hB : ∀ i j, w (B i j) ≤ b) (i : m) (k : o) :
    w ((A * B) i k) ≤ a * b := by
  rw [Matrix.mul_apply]
  exact sum_le w hw _ _ (mul_nonneg ha hb) fun j _ => by
    rw [map_mul]; exact mul_le_mul (hA i j) (hB j k) (w.nonneg _) ha
end GlobalTheory.FrameCmp
