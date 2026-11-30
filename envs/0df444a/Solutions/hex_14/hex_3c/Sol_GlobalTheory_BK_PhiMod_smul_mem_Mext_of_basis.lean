-- Prove2me | solution 1 for GlobalTheory.BK.PhiMod.smul_mem_Mext_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T20:19:09.461284+00:00
-- url     : https://prove2.me/submissions/5a46ae29-c386-4c86-a3f9-789b3870581c

import Mathlib
import Definitions.hex_7c.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsEqAlgebraMapAddPowMul
import Definitions.hex_9f.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TameDescentExtendedActionExtraVector
import Theorems.hex_41.hex_57.Thm_GlobalTheory_BK_PhiMod_Mext_mono
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BK_PhiMod_eq_sum_phi_bas
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_Mext
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a]
open GlobalTheory.BK.PhiMod
omit [NeZero a] [TameDescentExponentData K l e a]
variable (P : PhiMod O K l e a ι)
omit [NormedAlgebra ℚ_[l] K] [NeZero e]
namespace GlobalTheory.BK.PhiMod
theorem _root_.solution {c : K⟦X⟧} (h : ∀ i, c • P.phi (bas i) ∈ P.M) {B : Subalgebra O K⟦X⟧}
    (hB : A O K ≤ B) {m : Vec K a ι} (hm : m ∈ P.ext B) : c • m ∈ P.Mext B := by
  rw [P.eq_sum_phi_bas m, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  exact P.smul_tot_mem_Mext (fun τ => P.mem_extc_iff.1 (mem_tot.1 hm τ) i) (P.Mext_mono hB (h i))
end GlobalTheory.BK.PhiMod
