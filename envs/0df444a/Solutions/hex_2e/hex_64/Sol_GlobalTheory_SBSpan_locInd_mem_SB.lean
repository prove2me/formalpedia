-- Prove2me | solution 1 for GlobalTheory.SBSpan.locInd_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:56.920017+00:00
-- url     : https://prove2.me/submissions/3a45c39b-d185-4f45-8a0e-faa41ba8d245

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_SBSpan_indicator_mem_SB
import Theorems.hex_5d.hex_a7.Thm_GlobalTheory_SBSpan_isCompact_intG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
theorem solution {B : ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : IsBox B) {κ : Type} [Fintype κ]
    (r : κ → Af F) (v : Pl F) : locInd B r v ∈ SB (κ → Fv F v) := by
  have hBc : IsClosed (B v : Set (Fv F v)) := AddSubgroup.isClosed_of_isOpen _ (hB.1 v)
  have e : {x : κ → Fv F v | ∀ i, x i - evalV F v (r i) ∈ B v} =
      (fun x => x - fun i => evalV F v (r i)) ⁻¹' Set.pi Set.univ (fun _ => (B v : Set (Fv F v))) := by
    ext x
    simp
  have hcont : Continuous fun x : κ → Fv F v => x - fun i => evalV F v (r i) := continuous_id.sub continuous_const
  unfold locInd
  rw [e]
  refine indicator_mem_SB ((isOpen_set_pi Set.finite_univ fun _ _ => hB.1 v).preimage hcont)
    ((isClosed_set_pi fun _ _ => hBc).preimage hcont) ?_
  exact (Homeomorph.subRight fun i => evalV F v (r i)).isCompact_preimage.2
    (isCompact_univ_pi fun _ => (isCompact_intG v).of_isClosed_subset hBc (hB.2.1 v))
