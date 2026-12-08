-- Prove2me | solution 3 for ReciprocityTheory.Coh.LowDeg.hEquiv_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:58:25.322852+00:00
-- url     : https://prove2.me/submissions/d40ef508-3476-48c3-9709-d5df38cd1717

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold M.coch.cls; try unfold Submodule.Quotient.mk; try unfold LinearMap.mem_ker; first | rfl | omega | ring | norm_num | simp_all | grind)
