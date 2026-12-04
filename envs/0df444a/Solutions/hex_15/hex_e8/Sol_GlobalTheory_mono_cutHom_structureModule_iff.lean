-- Prove2me | solution 1 for GlobalTheory.mono_cutHom_structureModule_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:07:31.039177+00:00
-- url     : https://prove2.me/submissions/96512aae-a324-41bf-a1b2-61ae109858f7

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_12.hex_73.Thm_GlobalTheory_Cartier_isRegularFn_iff_germ
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_Cartier_isRegularFn_of_ne_zero
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_c2.Thm_GlobalTheory_QCoh_isSMulRegular_stalk_iff
import Theorems.hex_5c.hex_58.Thm_GlobalTheory_QCoh_mem_assPoints_of_forall_specializes
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {L : LB X} (hL : L.IsLB) (s : L.Sec) :
    Mono (cutHom (structureModule X) hL s) ↔ genericPoint X ∈ nonzeroLocus s := by
  rw [mono_cutHom_iff]
  refine ⟨fun h => h (mem_assPoints_of_forall_specializes (support_structureModule.ge trivial)
    fun y _ hy => (hy.antisymm (genericPoint_specializes y)).eq), fun h x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_chart hL x
  have hg : genericPoint X ∈ L.U i := (genericPoint_specializes x).mem_open (L.U i).isOpen hi
  have h₀ : s.f i ≠ 0 := fun e => by
    have := (Cartier.mem_nonzeroLocus_iff s i hg).1 h
    rw [e, Scheme.basicOpen_zero] at this
    exact this
  refine basicOpen_le_nonzeroLocus s i ((isSMulRegular_stalk_iff (s.f i)).1
    (fun y hy => ?_) ⟨hx, hi⟩)
  have := Cartier.isRegularFn_iff_germ.1 (Cartier.isRegularFn_of_ne_zero h₀) y hy
  exact ((structureModuleStalkEquiv y).isSMulRegular_congr _).2
    (isSMulRegular_iff_right_eq_zero_of_smul.2 fun b hb => this.1 b hb)
end GlobalTheory
