-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.residual_pairing_congr_on_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:32:45.740608+00:00
-- url     : https://prove2.me/submissions/75a21495-138a-4015-9af3-63a3312873f4

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Theorems.hex_6b.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_good_positioned_of_cut
import Theorems.hex_11.hex_be.Thm_Formalism_FourierDecayAlt_P_CutBP_foldCV_congr
import Theorems.hex_08.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_congr_right
import Theorems.hex_e4.hex_50.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_beta_congr
import Theorems.hex_7d.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBG_beta_congr_right
import Theorems.hex_11.hex_ac.Thm_Formalism_FourierDecayAlt_P_level_zero_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq)
    {F F₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (hF₂ : B.CkOn ⊤ (B.GV P.k P.r) F₂)
    (h : ∀ g ∈ B.GV P.k P.r, F g = F₂ g) {w : List C.Letter} (hw : KB.CutWord P p.l0 w) :
    p.RR F 0 w [] [] = p.RR F₂ 0 w [] [] := by
  unfold KB.Pl.RR
  rw [Formalism.FourierDecayAlt.P.level_zero_holds _ _ _ _ _ _ _ _ _ _ _ hF (good_positioned_of_cut hw),
    Formalism.FourierDecayAlt.P.level_zero_holds _ _ _ _ _ _ _ _ _ _ _ hF₂ (good_positioned_of_cut hw)]
  unfold C7.principalHermitianLattice
  rw [Formalism.FourierDecayAlt.P.JCx2.sq_beta_congr _ (foldCV_congr _ w F F₂ h), beta_congr_right _ h]
end Formalism.FourierDecayAlt.P.CutBP
