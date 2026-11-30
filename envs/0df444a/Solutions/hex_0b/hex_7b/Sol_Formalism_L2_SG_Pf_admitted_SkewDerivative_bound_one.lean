-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.bound_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:47.529396+00:00
-- url     : https://prove2.me/submissions/05ed3586-4eee-421b-9e86-f82e33d06d2b

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_00.hex_29.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_bound_on_sup
import Theorems.hex_ef.hex_0a.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_isoK_le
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
theorem _root_.solution (S : Submodule ℂ H) (hfd : FiniteDimensional ℂ S) (hst : IsKStableOn ε σ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ isoK ε σ S, ‖dS σ (gen ε p) v‖ ≤ C * ‖v‖ := by
  obtain ⟨Λ, hΛ⟩ := isoK_le σ hσ p hp S hfd hst
  exact ⟨∑ μ ∈ Λ, |μ|, Finset.sum_nonneg fun μ _ => abs_nonneg μ,
    fun v hv => bound_on_sup σ hσ p hp Λ v (hΛ hv)⟩
end Formalism.L2.SG.Pf.admitted.SkewDerivative
