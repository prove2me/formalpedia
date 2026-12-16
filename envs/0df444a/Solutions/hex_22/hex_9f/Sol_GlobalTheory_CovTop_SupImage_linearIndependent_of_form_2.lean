-- Prove2me | solution 2 for GlobalTheory.CovTop.SupImage.linearIndependent_of_form
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:15:25.181011+00:00
-- url     : https://prove2.me/submissions/1627dc75-2274-4ba1-a3eb-d8e5a781eee7

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearEmbSupLatticeOntoRealisation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.SupImage
theorem _root_.solution {K L V : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [Module L V]
    [IsScalarTower K L V] {S : Submodule K V} {n : ℕ} {b : Fin n → V} (hK : LinearIndependent K b)
    (hS : Submodule.span K (Set.range b) = S) (hL : LinearIndependent L b) {ι : Type} {c : ι → S}
    (hc : LinearIndependent K c) : LinearIndependent L fun k => (c k : V) := by
  classical
  have hmem : ∀ k, (c k : V) ∈ Submodule.span K (Set.range b) := fun k => hS ▸ (c k).2
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun K).mp (hmem k)
  have haK : LinearIndependent K a := by
    have h1 : LinearIndependent K (fun k => (c k : V)) := hc.map' S.subtype (Submodule.ker_subtype S)
    apply LinearIndependent.of_comp (Fintype.linearCombination K b)
    convert h1 using 1
    funext k
    simp [Function.comp, Fintype.linearCombination_apply, ha k]
  have haL : LinearIndependent L (fun k => algebraMap K L ∘ a k) :=
    linearIndependent_algebraMap_comp_iff.mpr haK
  have hginj : Function.Injective (Fintype.linearCombination L b) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hL
  have := haL.map' (Fintype.linearCombination L b) (LinearMap.ker_eq_bot.mpr hginj)
  have e : (fun k => (c k : V)) = (Fintype.linearCombination L b) ∘ (fun k => algebraMap K L ∘ a k) := by
    funext k
    simp only [Function.comp, Fintype.linearCombination_apply, algebraMap_smul]
    exact (ha k).symm
  rw [e]
  exact this
