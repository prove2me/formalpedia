-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.galOD_iHat_piHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:20.060752+00:00
-- url     : https://prove2.me/submissions/9116da76-c092-423d-bae5-993e66c96597

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_b2.hex_49.Thm_GlobalTheory_BKGal_JumpConst_isUnit_natCast_OD
import Theorems.hex_50.hex_62.Thm_GlobalTheory_BKGal_JumpConst_eq_of_pow_eq
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_BKGal_JumpConst_piHat_pow_add
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_BKGal_JumpConst_exists_uhat_eq
import Theorems.hex_4e.hex_ee.Thm_GlobalTheory_BKGal_JumpConst_iHat_uhat
import Theorems.hex_bf.hex_23.Thm_GlobalTheory_BKGal_JumpConst_iHat_Ehat
import Theorems.hex_18.hex_64.Thm_GlobalTheory_BKGal_JumpConst_galOD_mem_I
import Theorems.hex_50.hex_ea.Thm_GlobalTheory_BKGal_JumpConst_galOD_teich_sub
import Theorems.hex_c9.hex_37.Thm_GlobalTheory_Decompl_Near_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution {g : GQ l} (hg : g (ϖ.seq 0) = ϖ.seq 0) :
    galOD O g (ϖ.iHat O K (piHat O K)) = ϖ.iHat O K (piHat O K) := by
  haveI := ϖ.complete_OD O K
  have hx : ϖ.iHat O K (piHat O K) ^ e = -(l : OD l O) := by
    have := congrArg (ϖ.iHat O K) (piHat_pow_add O K (l := l) (e := e))
    rw [map_add, map_pow, map_natCast, map_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hux : IsUnit (ϖ.iHat O K (piHat O K)) :=
    (isUnit_pow_iff (NeZero.ne e)).1 (hx ▸ (isUnit_l_OD (O := O)).neg)
  obtain ⟨w, hw⟩ := exists_uhat_eq O K (l := l) (e := e)
  have h1 : ϖ.iHat O K (piHat O K) - 1 ⊗ₜ GlobalTheory.MemLoc.aDp l ϖ.teich ∈ Ideal.span {ϖ.iAl O K (EIn l e _)} := by
    have := congrArg (ϖ.iHat O K) hw
    rw [iHat_uhat, map_add, map_mul, iHat_Ehat] at this
    rw [this, sub_add_cancel_left]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  refine eq_of_pow_eq (Ideal.span {ϖ.iAl O K (EIn l e _)}) (isUnit_natCast_OD (NeZero.ne e))
    (hux.map (galOD O g)) (by rw [← map_pow, hx, map_neg, map_natCast]) ?_
  have h2 := galOD_mem_I K ϖ g h1
  have h3 := galOD_teich_sub K ϖ (O := O) hg
  rw [map_sub] at h2
  have := Ideal.add_mem _ (Ideal.sub_mem _ h2 h1) h3
  convert this using 1
  ring
end GlobalTheory.BKGal.JumpConst
