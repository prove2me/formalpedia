-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_eps_vec_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:17.514308+00:00
-- url     : https://prove2.me/submissions/4f536a91-8474-4d54-9deb-d4b92ab84ee6

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_0e.hex_8b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_memL_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ε : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (h1ε : ZMod' I g (1 - ε)) {x : VA I} (hx : x ∈ I.Lf) : ε • x - x ∈ mL I g := by
  obtain ⟨t, ht, he⟩ := h1ε
  unfold mL
  refine Submodule.subset_span ⟨(-t) • x, lf_memL_smul I (neg_mem ht) hx, ?_⟩
  have hε : ε = 1 - (g : I.E ⊗[I.F] Af I.F) * t := by rw [← he]; ring
  rw [hε, smul_smul, sub_smul, one_smul, mul_neg, neg_smul, sub_sub_cancel_left]
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
