-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.algebraMap_mem_vecLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:06.686016+00:00
-- url     : https://prove2.me/submissions/78888f87-a617-4907-8203-18e5bfd2a973

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (ξ : ι → K) :
    (fun i => algebraMap K 𝔸[K] (ξ i)) ∈ vecLattice K ι :=
  ⟨ξ, rfl⟩
end GroundTheory.Automorphic.FourierWhittaker
