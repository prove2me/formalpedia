-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.place_membership_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:59.778917+00:00
-- url     : https://prove2.me/submissions/31811bcb-3b16-4c60-a853-06cb26244204

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_36.hex_31.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SupremumMembership
import Theorems.hex_6b.hex_2e.Thm_PositivityTheory_Pf1_CLGD_K_SupremumMembership_exists_mem_of_sup
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open SupremumMembership
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : KillingPolyConst := by
  intro E Ω _ _ _ _ _ l a _ ha r hr
  have hcont : Continuous fun g : G E Ω => (r g : Matrix (Fin a) (Fin a) (Qbar l)).trace :=
    (Units.continuous_val.comp hr).matrix_trace
  set U : Set (G E Ω) := {g | (r g : Matrix (Fin a) (Fin a) (Qbar l)).trace ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne.preimage hcont
  have h1U : (1 : G E Ω) ∈ U := by
    show (r 1 : Matrix (Fin a) (Fin a) (Qbar l)).trace ≠ 0
    rw [map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp ha)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  have : N.toSubgroup.Normal := N.isNormal'
  refine ⟨N.toSubgroup, N.isNormal', N.isOpen', fun H hHN H₁ H₂ h1 h12 => ?_⟩
  obtain ⟨n, hn2, hn1, hnN⟩ := exists_mem_of_sup H N.toSubgroup hHN H₁ H₂ h1 h12
  exact ⟨n, hn2, hn1, hN hnN⟩
end PositivityTheory.Pf1.CLGD.K
