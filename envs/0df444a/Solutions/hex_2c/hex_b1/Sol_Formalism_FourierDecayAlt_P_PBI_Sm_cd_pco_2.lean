-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_pco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:55.467319+00:00
-- url     : https://prove2.me/submissions/758214af-9e97-42d3-8a43-4b78fc1d5ed0

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_8b.hex_68.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_hco
import Theorems.hex_a5.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_xco
import Theorems.hex_5c.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ysco
import Theorems.hex_de.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_cofco
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_aa.hex_27.Thm_Formalism_FourierDecayAlt_P_Mx6_generic
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
section generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
variable [DecidableEq m]
end generic
section specific
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
end specific
section co
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
private theorem contDiffAt_smul_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : E → ℂ}
    {v : E → F} (hc : ContDiffAt ℝ ∞' c x) (hv : ContDiffAt ℝ ∞' v x) :
    ContDiffAt ℝ ∞' (fun y => c y • v y) x := by
  have h : ContDiff ℝ ∞' (fun p : ℂ × F => p.1 • p.2) :=
    (contDiff_smul (𝕜 := ℂ) (F := F)).restrict_scalars ℝ
  exact h.contDiffAt.comp x (hc.prodMk hv)
end co
section coSpecific
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
end coSpecific
end
end Formalism.FourierDecayAlt.P.PBI.Sm
namespace Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBI.Sm
end Formalism.FourierDecayAlt.P.PBI
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => pco T T' (Matrix.of Z)) Z0 := by
  have hc := cd_cofco T T' Z0 hT hT' hU
  have hx := cd_xco T T' Z0 hT hT' hU
  have hy := cd_ysco T T' Z0 hT hT' hU
  unfold pco
  exact ((hc.sub (ContDiffAt.sum fun c _ => contDiffAt_smul_of_contDiffAt (cd_hco T' hc (hy c)) (hx c.castSucc))).sub
    (ContDiffAt.sum fun b _ => contDiffAt_smul_of_contDiffAt (cd_hco T' hc (hx b.castSucc)) (hy b))).add
    (contDiffAt_smul_of_contDiffAt ((cd_hco T' hc (hx (Fin.last r))).div_const _) (hx (Fin.last r)))
end Formalism.FourierDecayAlt.P.PBI.Sm
