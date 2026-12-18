-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__proj_ne_of_mem_ed8d20d16430
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:36:27.604496+00:00
-- url     : https://prove2.me/submissions/0345627e-bead-4451-8601-ddab8bb84a80

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_05.hex_e8.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74
import Theorems.hex_75.hex_8a.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution (R : Γ →* Module.End ℂ V) {χ χ' : Γ →* ℂˣ} (hc : χ ≠ χ') {v : V}
    (hv : v ∈ eigSub R χ') : proj R χ v = 0 := by
  rw [proj_apply_of_mem R χ χ' hv, orth_ne hc, mul_zero, zero_smul]
end UpperTheory.TNZ.Isotypic₂
