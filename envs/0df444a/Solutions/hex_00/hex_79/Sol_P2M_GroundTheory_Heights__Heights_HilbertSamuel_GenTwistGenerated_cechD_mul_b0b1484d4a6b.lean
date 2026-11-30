-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:30:26.888127+00:00
-- url     : https://prove2.me/submissions/e0804128-a974-4df7-b00d-8151663b72a4

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Theorems.hex_17.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mul_b7512eab2e06
import Theorems.hex_c9.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917
import Theorems.hex_6f.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_res_eq_of_cechD_51c1bf112f18

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {z z' : KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : KH.cechD S ι _ 0 z = 0) (hz' : KH.cechD S ι _ 0 z' = 0) :
    KH.cechD S ι (MRingOver S ι ⧸ V) 0 (fun J => z J * z' J) = 0 := by
  funext I
  obtain ⟨J₁, J₂, -, -, σ, hσ, hd⟩ := cechD_zero_apply (S := S) (M := MRingOver S ι ⧸ V) I
  rw [hd]
  rw [cellRes_mul, cellRes_mul, res_eq_of_cechD hσ (hd z) hz, res_eq_of_cechD hσ (hd z') hz']
  exact (congrArg (σ • ·) (sub_self _)).trans (zsmul_zero σ)
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
