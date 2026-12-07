-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.galOD_mem_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:23.783515+00:00
-- url     : https://prove2.me/submissions/b9a7405c-fcc1-455d-ba7b-160792a3a857

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_e3.hex_09.Thm_GlobalTheory_BKGal_JumpConst_galOD_tmul
import Theorems.hex_9f.hex_0e.Thm_GlobalTheory_BKGal_JumpConst_iAl_E
import Theorems.hex_af.hex_aa.Thm_P2M_GlobalTheory_BKGal_JumpConst_dvd__A_ev_196cef36325f
import Theorems.hex_03.hex_cd.Thm_GlobalTheory_BKGal_JumpConst_one_tmul_mul
import Theorems.hex_45.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ActLaws__Dp_aDp_4340eec913bf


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
theorem _root_.solution (g : GQ l) {x : OD l O} (hx : x ∈ Ideal.span {ϖ.iAl O K (EIn l e _)}) :
    galOD O g x ∈ Ideal.span {ϖ.iAl O K (EIn l e _)} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := dvd_σA_ev ϖ g
  rw [map_mul, iAl_E, galOD_tmul, σDp_aDp, hd, map_mul, one_tmul_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end GlobalTheory.BKGal.JumpConst
