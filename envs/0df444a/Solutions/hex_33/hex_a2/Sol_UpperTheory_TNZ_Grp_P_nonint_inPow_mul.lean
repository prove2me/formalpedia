-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_nonint.inPow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:57:49.650621+00:00
-- url     : https://prove2.me/submissions/c8d31b1e-5c12-4694-ac7d-14bff5d93503

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_nonint
namespace UpperTheory.TNZ.Grp.P_nonint
theorem _root_.solution {c c' : ℕ} (hc : c' ≤ c) {z : 𝒪[k]} (hz : z ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ (c - 1))
    {x : k} (hx : valuation k x < 1) : InPow c' ((z : k) * x) := by
  unfold UpperTheory.TNZ.InPow
  have hx1 : valuation k x ≤ 1 := le_of_lt hx
  let x' : 𝒪[k] := ⟨x, hx1⟩
  have hxm : x' ∈ IsLocalRing.maximalIdeal 𝒪[k] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one]
    exact ne_of_lt hx
  refine ⟨z * x', ?_, rfl⟩
  apply Ideal.pow_le_pow_right (show c' ≤ c - 1 + 1 by omega)
  rw [pow_succ]
  exact Ideal.mul_mem_mul hz hxm
end UpperTheory.TNZ.Grp.P_nonint
