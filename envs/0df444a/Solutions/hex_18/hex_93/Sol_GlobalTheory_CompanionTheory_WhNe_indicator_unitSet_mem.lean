-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhNe.indicator_unitSet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:02.335172+00:00
-- url     : https://prove2.me/submissions/fe4caa5c-c250-4641-93b1-953b0ee16fe2

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Theorems.hex_50.hex_cd.Thm_GlobalTheory_CompanionTheory_WhNe_isCompact_unitSet
import Theorems.hex_4e.hex_78.Thm_GlobalTheory_CompanionTheory_WhNe_isOpen_unitSet
import Theorems.hex_19.hex_f3.Thm_GroundTheory_Automorphic_GodementSectionLocal_isLocallyConstant_indicator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhNe
theorem _root_.solution (n : ℕ) :
    (unitSet F n).indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhat F :=
  ⟨GodementSectionLocal.isLocallyConstant_indicator ⟨(isCompact_unitSet n).isClosed, isOpen_unitSet n⟩
      (IsLocallyConstant.const 1),
    HasCompactSupport.intro (isCompact_unitSet n) fun _ hx => Set.indicator_of_notMem hx _⟩
end GlobalTheory.CompanionTheory.WhNe
