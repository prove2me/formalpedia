-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:47.316902+00:00
-- url     : https://prove2.me/submissions/1e355c26-5b31-4871-b277-7f1b753a5ba9

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_10.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_inv
import Theorems.hex_f3.hex_97.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_smul
import Theorems.hex_51.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_det
import Theorems.hex_cb.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
variable [DecidableEq m]
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {f : E → Matrix m m ℂ} (hf : MS f x) (h0 : (f x).det ≠ 0) : MS (fun y => (f y)⁻¹) x := by
  have h : (fun y => (f y)⁻¹) = fun y => ((f y).det)⁻¹ • (f y).adjugate :=
    funext fun y => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ms_smul (cd_inv (cd_det hf) h0) (ms_adj hf)
end Formalism.FourierDecayAlt.P.PBI.Sm
