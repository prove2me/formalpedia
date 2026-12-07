-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.exists_locfn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:33.631979+00:00
-- url     : https://prove2.me/submissions/acf7d8d9-7a80-4bf2-8db8-9095fac283f4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_CompanionTheory_RankinHecke_loc_unique
import Theorems.hex_e2.hex_59.Thm_GlobalTheory_CompanionTheory_RankinHecke_exists_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution (hB0 : B0) (v : Pl) (φ : G2 → ℂ) (g : G2) : ∃ W, LocFn v φ g W := by
  choose H hH using exists_loc hB0 v
  exact ⟨fun x => φ (g * H x), fun x h a => by show φ (g * H x) = _; rw [loc_unique hB0 (hH x) a]⟩
end GlobalTheory.CompanionTheory.RankinHecke
