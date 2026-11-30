-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.cas_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:03.890125+00:00
-- url     : https://prove2.me/submissions/8868f66c-177c-4f83-a10a-65ece7f50d4a

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_c3.hex_52.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_inG
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution (hC : Calc ε σ D) {u v : H} (hu : u ∈ D) (hv : v ∈ D) :
    ⟪Cas ε σ u, v⟫_ℂ = ⟪u, Cas ε σ v⟫_ℂ := by
  unfold Cas
  rw [inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hg := gen_inG ε p
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  rw [hC.skew _ hg _ (hC.mem _ hg u hu) v hv, hC.skew _ hg u hu _ (hC.mem _ hg v hv), neg_neg]
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
