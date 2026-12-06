-- Prove2me | solution 1 for GlobalTheory.T.jacquetModuleCoinvariants_subsingleton_of_char_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:41.117649+00:00
-- url     : https://prove2.me/submissions/d5922aaa-6045-4ad6-895b-99f2814b5921

import Mathlib
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConj
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConjStatement
import Theorems.hex_dc.hex_ae.Thm_GlobalTheory_jacquet_subsingleton_of_char_nontrivial_on_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.ConjugateSelfDual GlobalTheory.Cong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), π.IsIrreducible → ∀ (N H : Subgroup G) (χ : H →* ℂˣ) (v : V), v ≠ 0 → (∀ h : H, π h v = (χ h : ℂ) • v) → (∀ g : G, ∃ h : H, g * h * g⁻¹ ∈ N ∧ χ h ≠ 1) → Subsingleton (Jacquet π N) := by
  first | exact @GlobalTheory.jacquet_subsingleton_of_char_nontrivial_on_conj | exact GlobalTheory.jacquet_subsingleton_of_char_nontrivial_on_conj | (intros; apply GlobalTheory.jacquet_subsingleton_of_char_nontrivial_on_conj <;> assumption)
end _root_.GlobalTheory.T
