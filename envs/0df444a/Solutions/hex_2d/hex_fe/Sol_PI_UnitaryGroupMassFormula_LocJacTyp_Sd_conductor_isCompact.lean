-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.conductor_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:24.215346+00:00
-- url     : https://prove2.me/submissions/242bc7da-8c18-49a6-94cc-fe7fe48b4756

import Mathlib
import Definitions.hex_0d.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ComponentsOfD1EqZero
import Definitions.hex_5c.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_DiagonalPhaseFirstVector
import Theorems.hex_7d.hex_a1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_trE_mem_Aset
import Theorems.hex_15.hex_56.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_conductor_isClosed
import Theorems.hex_bc.hex_4c.Thm_P2M_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_psiV_add__9a67760e36c5
import Theorems.hex_f3.hex_9e.Thm_PI_OmFibreUniq_W_SdChar_Aset_bdd
import Theorems.hex_35.hex_a0.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_continuous_trE_symm
import Theorems.hex_4f.hex_76.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_norm_psiV_of
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)
variable (hK : OpenKer v ψ)
include hK
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution (hnt : ∃ r, psiV F ψ v r ≠ 1) : IsCompact (D1 (E := E) v ψ) := by
  obtain ⟨y0, -, hy0⟩ := PI.OmFibreUniq.W.SdChar.Aset_bdd v (psiV F ψ v) (psiV_add' v ψ)
    (norm_psiV_of v ψ hK) hnt
  set C : Set (Fin (Module.finrank F E) → Fv F v) :=
    Set.univ.pi fun _ => (fun s => y0 * s) '' (v.adicCompletionIntegers F : Set (Fv F v))
  have hC : IsCompact C := isCompact_univ_pi fun _ =>
    (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v).image (continuous_const.mul continuous_id)
  refine (hC.image (continuous_trE_symm (E := E) v)).of_isClosed_subset (conductor_isClosed v ψ hK) ?_
  intro y hy
  refine ⟨trE (E := E) v y, fun j _ => ?_, by simp⟩
  obtain ⟨s, hs, e⟩ := hy0 _ (trE_mem_Aset v ψ hy j)
  exact ⟨s, hs, e.symm⟩
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
