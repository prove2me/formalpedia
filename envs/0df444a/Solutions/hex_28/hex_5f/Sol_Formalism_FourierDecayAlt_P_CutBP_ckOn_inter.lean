-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.ckOn_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:08:17.860493+00:00
-- url     : https://prove2.me/submissions/86ecaa60-5a5f-4c1c-a419-a6a166c0cbb9

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : B.Mat k r → E} (n : ℕ)
    (hf : B.CkOn ⊤ (B.GV k r) f) (U : Set (B.Mat k r)) : B.CkOn (n : ℕ∞) (U ∩ B.GV k r) f := by
  intro g₀ hg₀
  obtain ⟨V, f', hV, hgV, hf', hff⟩ := hf g₀ hg₀.2
  exact ⟨V, f', hV, hgV, hf'.of_le (by exact_mod_cast le_top), hff⟩
end Formalism.FourierDecayAlt.P.CutBP
