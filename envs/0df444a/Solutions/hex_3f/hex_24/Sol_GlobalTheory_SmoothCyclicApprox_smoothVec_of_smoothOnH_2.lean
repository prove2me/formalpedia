-- Prove2me | solution 2 for GlobalTheory.SmoothCyclicApprox.smoothVec_of_smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:46.183301+00:00
-- url     : https://prove2.me/submissions/3abcbd64-70ac-408e-a4ad-b56410d5ade4

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Theorems.hex_80.hex_17.Thm_GlobalTheory_SmoothCyclicApprox_contDiff_expProd_entry
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a9.hex_f7.Thm_GlobalTheory_GardingVec_exp_mem
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothCyclicApprox
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.SmoothCyclic
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.SmoothCyclicApprox
theorem _root_.solution {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G) {v : H}
    (hv : PI.UpqRep.SmoothOnH G fun g => σ g v) : SmoothVec {X | Xᴴ * G + G * X = 0} σ v := by
  intro k Xs hX
  have hp : ContDiff ℝ ∞ fun t : Fin k → ℝ => (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun b => contDiff_expProd_entry Xs a b
  have hm : ∀ t : Fin k → ℝ, PI.UpqRep.inUH G (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod := fun t =>
    list_prod_mem (G := G) _ fun g hg => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hg
      exact exp_mem hG (hX i) _
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  obtain ⟨U, F, hU, htU, hF, hfF⟩ := hv _ (hm t)
  refine ((hF.contDiffAt (hU.mem_nhds htU)).comp t hp.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with s hs
  exact hfF _ hs (hm s)
end GlobalTheory.SmoothCyclicApprox
