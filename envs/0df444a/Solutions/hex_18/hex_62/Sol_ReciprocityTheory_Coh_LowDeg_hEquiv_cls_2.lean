-- Prove2me | solution 2 for ReciprocityTheory.Coh.LowDeg.hEquiv_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:46:06.607581+00:00
-- url     : https://prove2.me/submissions/0be52cf5-f67a-4f4b-98b7-ba52791d9f36

import Definitions.hex_e0.hex_32.Def_ReciprocityTheory_GroupCohomology_ContinuousContractNth
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx
noncomputable section
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open ReciprocityTheory.Coh.LowDeg
variable (M : TRep R G)
theorem solution (n : ℕ) (x : M.coch.X n) (hx : M.coch.d n x = 0) :
    hEquiv M n (M.coch.cls n x hx) =
      Submodule.Quotient.mk ⟨x.1, x.2, LinearMap.mem_ker.2 (dn_eq_zero M hx)⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
