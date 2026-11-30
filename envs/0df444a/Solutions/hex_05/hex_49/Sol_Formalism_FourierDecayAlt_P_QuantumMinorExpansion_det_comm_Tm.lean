-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorExpansion.det_comm_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T17:52:06.01852+00:00
-- url     : https://prove2.me/submissions/705f3dc0-48f3-44fd-8e8e-e0cebaad397d

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_dc.hex_50.Thm_Formalism_REAL_qDetCentral_of
import Theorems.hex_6c.hex_f0.Thm_Formalism_REAL_quantumMinorColSkew_holds
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorExpansion
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.Qx6
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorExpansion
theorem _root_.solution (hE : GlRel E) (w v : ℂ) (c d : Fin n) : Commute (qdet E w) (Tm E v c d) := by
  unfold Tm
  refine Commute.add_right ?_ (qDetCentral_of quantumMinorRowSkew_holds quantumMinorColSkew_holds A n E hE w c d)
  split_ifs
  · exact (Algebra.commutes v (qdet E w)).symm
  · exact Commute.zero_right _
end Formalism.FourierDecayAlt.P.QuantumMinorExpansion
