-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.U_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:51:59.141483+00:00
-- url     : https://prove2.me/submissions/59bd3196-534e-4cff-ba0c-3841f9939a2e

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_b5.hex_24.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
  (p : Fin n × Fin n) (hp : ε p.1 = ε p.2)
include hσ hp
namespace Formalism.L2.SG.Pf.admitted.SkewDerivative
theorem _root_.solution (s t : ℝ) (v : H) : σ (NormedSpace.exp (((s + t : ℝ) : ℂ) • gen ε p)) v =
    σ (NormedSpace.exp ((s : ℂ) • gen ε p)) (σ (NormedSpace.exp ((t : ℂ) • gen ε p)) v) := by
  have e : (((s + t : ℝ) : ℂ) • gen ε p) = (s : ℂ) • gen ε p + (t : ℂ) • gen ε p := by
    push_cast
    rw [add_smul]
  rw [e, Matrix.exp_add_of_commute _ _ (((Commute.refl (gen ε p)).smul_left (s : ℂ)).smul_right (t : ℂ)),
    hσ.1.2 _ (U_mem σ hσ p hp s) _ (U_mem σ hσ p hp t)]
  rfl
end Formalism.L2.SG.Pf.admitted.SkewDerivative
