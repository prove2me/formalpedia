-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsPure.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:41.88334+00:00
-- url     : https://prove2.me/submissions/1c9e7b77-aad2-4435-b5d8-9d604d9ec907

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_c4.hex_35.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_isPhiModule
import Theorems.hex_7f.hex_36.Thm_GroundTheory_PAdicHodge_PhiModule_deg_twistIter
import Theorems.hex_74.hex_45.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_deg_eq_zero
import Theorems.hex_6e.hex_91.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isPhiModule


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsPure
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) :
    (deg F.unitOrd Φ : ℚ) = s * finrank (Robba K) M := by
  have h0 := IsEtale.deg_eq_zero (F.gaussNorm_phi_pow_unit s.den) (show IsEtale _ from h)
  rw [show Robba.unitOrd (F.phi ^ s.den) (F.gaussNorm_phi_pow_unit s.den) = F.unitOrdPow s.den from rfl,
    deg_twistIter h.isPhiModule] at h0
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  have e : (s.den : ℚ) * deg F.unitOrd Φ = finrank (Robba K) M * s.num := by exact_mod_cast (by linarith)
  rw [← Rat.num_div_den s]
  field_simp
  linarith
end IsPure
end GroundTheory.PAdicHodge.PhiModule
