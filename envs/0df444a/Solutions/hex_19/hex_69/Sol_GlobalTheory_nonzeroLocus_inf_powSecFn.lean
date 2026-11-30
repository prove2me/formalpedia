-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_inf_powSecFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:12.707824+00:00
-- url     : https://prove2.me/submissions/9e10632a-1818-4011-9041-082db685a1b1

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_powSecMk

set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow L n).Sec) (i : L.ι) :
    nonzeroLocus s ⊓ L.U i = X.basicOpen (powSecFn s i) := by
  refine SetLike.ext fun y => ?_
  rw [Opens.mem_inf]
  constructor
  · rintro ⟨hs, hy⟩
    refine (isUnit_gs_iff (𝟙 X) y _ hy (powSecFn s i)).1 ?_
    unfold powSecFn
    rw [gs_res _ y _ hy]
    exact (mem_nonzeroLocus_iff_powFn s (mem_powChart.2 hy)).1 hs
  · intro hy
    have hU : y ∈ L.U i := X.basicOpen_le _ hy
    refine ⟨?_, hU⟩
    rw [mem_nonzeroLocus_iff_powFn s (J := fun _ => i) (mem_powChart.2 hU)]
    have hu := (isUnit_gs_iff (𝟙 X) y _ hU (powSecFn s i)).2 hy
    unfold powSecFn at hu
    rwa [gs_res _ y _ hU] at hu
end GlobalTheory
