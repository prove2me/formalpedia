-- Prove2me | solution 1 for GlobalTheory.GLm.Stages.corner_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:25.687754+00:00
-- url     : https://prove2.me/submissions/2dd917bf-f272-4992-8e25-43532a6c6ef1

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_1a.hex_23.Thm_GlobalTheory_GLm_Stages_mem_mir
import Theorems.hex_06.hex_ec.Thm_GlobalTheory_GLm_Stages_coe_toG_tl
import Theorems.hex_82.hex_3f.Thm_GlobalTheory_GLm_Stages_corner_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Stages
theorem _root_.solution {m : ℕ} (hm : 0 < m) (q : Gn g (m + 1)) (hq : q ∈ mir g (m + 1))
    (hq' : toG (tl m (q : Mt g (m + 1))) ∈ mir g m) (z : Gn g (m + 1)) (hz : z ∈ mir g (m + 1))
    (hz' : toG (tl m (z : Mt g (m + 1))) ∈ mir g m) :
    entN ((q⁻¹ * z * q : Gn g (m + 1)) : Mt g (m + 1)) (m - 1) m = entN (z : Mt g (m + 1)) (m - 1) m := by
  have hw : q⁻¹ * z * q ∈ mir g (m + 1) := (mir g _).mul_mem ((mir g _).mul_mem ((mir g _).inv_mem hq) hz) hq
  rw [mem_mir, coe_toG_tl hq] at hq'
  rw [mem_mir, coe_toG_tl hz] at hz'
  have h1 := corner_mul hm hq' hw
  have h2 := corner_mul hm hz' hq
  have e : q * (q⁻¹ * z * q) = z * q := by group
  rw [← Units.val_mul, e, Units.val_mul, h2, add_comm] at h1
  exact (add_left_cancel h1).symm
end GlobalTheory.GLm.Stages
