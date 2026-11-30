-- Prove2me | solution 1 for P2M_GlobalTheory_LFun_locL_segFam__57a2a41b3825
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:59.333562+00:00
-- url     : https://prove2.me/submissions/9f6c0e53-2cef-40ff-86e4-0cabfa631ac2

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Theorems.hex_4c.hex_67.Thm_GlobalTheory_LFun_locL_segFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
namespace GlobalTheory.LFun
theorem _root_.solution (z : HeightOneSpectrum (𝓞 K) → ℂˣ) (t : ℕ) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    locL (segFam z t) w s = ∏ i ∈ Finset.range t, locL (fun u => {z u}) w (s + ((t : ℂ) - 1) / 2 - i) := by
  rw [locL_segFam, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 1
  push_cast
  ring
end GlobalTheory.LFun
