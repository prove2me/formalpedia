-- Prove2me | solution 2 for GlobalTheory.SBSpan.exists_box_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:57.004176+00:00
-- url     : https://prove2.me/submissions/25830947-df15-46a2-93c8-dfb7384213b9

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Theorems.hex_f9.hex_82.Thm_GlobalTheory_SBSpan_exists_box_of_mem_nhds
import Theorems.hex_5f.hex_bb.Thm_GlobalTheory_SBSpan_IsBox_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf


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
namespace GlobalTheory.SBSpan
theorem _root_.solution {κ : Type} [Fintype κ] {N : Set (κ → Af F)} (hN : N ∈ 𝓝 0) :
    ∃ B : ∀ v : Pl F, AddSubgroup (Fv F v), IsBox B ∧ ∀ y : κ → Af F, (∀ i v, evalV F v (y i) ∈ B v) → y ∈ N := by
  rw [nhds_pi, mem_pi'] at hN
  obtain ⟨I, t, ht, hI⟩ := hN
  choose B hB hBN using fun i => exists_box_of_mem_nhds (ht i)
  refine ⟨fun v => intG v ⊓ ⨅ i, B i v, IsBox.inf hB, fun y hy => hI fun i _ => hBN i _ fun v => ?_⟩
  exact AddSubgroup.mem_iInf.1 (AddSubgroup.mem_inf.1 (hy i v)).2 i
end GlobalTheory.SBSpan
