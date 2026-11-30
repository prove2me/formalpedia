-- Prove2me | solution 1 for CompanionTheory.CapEig.capelli_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:01:16.403002+00:00
-- url     : https://prove2.me/submissions/85a5ae6a-bab6-4053-b6ef-a128a76dae4b

import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_43.hex_0d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_Transport
import Theorems.hex_dc.hex_06.Thm_CompanionTheory_CapEig_qminorOp_rel
import Theorems.hex_e9.hex_5e.Thm_CompanionTheory_CapEig_ec_congr
import Theorems.hex_96.hex_7e.Thm_Formalism_QuantumDeterminants_ioh_inUH
import Theorems.hex_48.hex_3d.Thm_Formalism_QuantumDeterminants_ioh_inUJ
import Theorems.hex_00.hex_02.Thm_Formalism_QuantumDeterminants_ioh_qminor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open CompanionTheory CompanionTheory.CapEig
namespace CompanionTheory.CapEig
theorem _root_.solution : PI.UnitaryGroupMassFormula.CapelliEig.Loc := by
  intro n ε E _ _ H P Q F₁ F₂ u g hQP hPQ hH hF hg
  unfold capelliH qdetOp
  rw [ioh_qminor ε H P Q hQP hPQ hH, ioh_qminor ε H P Q hQP hPQ hH]
  have hg' := ioh_inUJ ε H P Q g hPQ hH hg
  refine qminorOp_rel (fun f f' => ∀ x, inUJ ε x → f x = f' x) ?_ (ContinuousLinearMap.id ℂ E) _
    (fun _ _ h => h _ hg') (fun x hx => hF _ (ioh_inUH ε H P Q x hPQ hH hx)) id id u
  intro u a b f f' he x hx
  unfold Formalism.QuantumDeterminants.Top
  beta_reduce
  rw [he x hx, ec_congr he _ hx]
end CompanionTheory.CapEig
