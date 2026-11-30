-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.indRep_eq_smul_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:48.990143+00:00
-- url     : https://prove2.me/submissions/0f19b020-2348-416a-9f2c-741b00f6a495

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ H W'}
    {z : G} (hz : ∀ x, x * z = z * x) (hzH : z ∈ H) {c : ℂ} (hc : ∀ v, ρ ⟨z, hzH⟩ v = c • v)
    (f : indSpace H ρ) : indRep H ρ z f = c • f := by
  apply Subtype.ext
  funext x
  show f.1 (x * z) = c • f.1 x
  rw [hz x, f.2.1 ⟨z, hzH⟩ x]
  exact hc _
end GroundTheory.Automorphic.Parabolic
