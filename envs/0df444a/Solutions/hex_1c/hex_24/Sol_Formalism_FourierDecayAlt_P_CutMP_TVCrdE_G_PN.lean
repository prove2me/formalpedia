-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVCrdE.G_PN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:25:47.540729+00:00
-- url     : https://prove2.me/submissions/abbf15ff-70f0-4b2c-b6fd-7db4c78ea332

import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
import Definitions.hex_c7.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdGerm
import Definitions.hex_b7.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrd
import Theorems.hex_eb.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_P_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdE
open TVCrdAlg TVCrdLoc TVCrdGerm
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TVCrdE
theorem _root_.solution (k : ℕ) {i : ℕ} (hi : i < r) :
    Gop k r X * PN r X i = (PN r X i - sG k r ⟨i, hi⟩ • 1) * Gop k r X := by
  have h := P_G (X := X) k ⟨i, hi⟩
  have hP : PN r X i = opE ⟨i, hi⟩ 3 := dif_pos hi
  rw [hP, sub_mul, smul_mul_assoc, one_mul, h]
  abel
end Formalism.FourierDecayAlt.P.CutMP.TVCrdE
