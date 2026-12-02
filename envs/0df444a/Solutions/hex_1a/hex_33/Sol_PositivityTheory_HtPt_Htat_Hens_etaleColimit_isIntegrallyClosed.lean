-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:24.495616+00:00
-- url     : https://prove2.me/submissions/adb85ef6-80c1-4c5e-9863-066d568e4455

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_db.hex_ef.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_reg
import Theorems.hex_a9.hex_e5.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_dvd
import Theorems.hex_36.hex_5e.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_isDomain
import Theorems.hex_0e.hex_92.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_dvd_of_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution : IsIntegrallyClosed (etaleColimit R K) := by
  have := isDomain (R := R) (K := K)
  let H := etaleColimit R K
  refine (isIntegrallyClosed_iff (FractionRing H)).2 fun {z} hz => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := H) z
  obtain ⟨c, r, hr, hc⟩ := exists_dvd (nonZeroDivisors.ne_zero hb)
  obtain ⟨p, hp, hz⟩ := hz
  have hinj := IsFractionRing.injective H (FractionRing H)
  have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing H) hb
  have e : algebraMap H (FractionRing H) (algebraMap R H r) *
      (algebraMap H (FractionRing H) a / algebraMap H (FractionRing H) b) = algebraMap H _ (a * c) := by
    rw [← hc, map_mul, map_mul, mul_right_comm, mul_div_cancel₀ _ hb']
  have h2 := scaleRoots_eval₂_eq_zero (algebraMap H (FractionRing H)) (s := algebraMap R H r) hz
  rw [e, eval₂_at_apply, map_eq_zero_iff _ hinj] at h2
  obtain ⟨y, hy⟩ := dvd_of_root hr hp h2
  refine ⟨y, ?_⟩
  have hr0 : algebraMap H (FractionRing H) (algebraMap R H r) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 fun h => one_ne_zero (reg hr (a := (1 : H)) (by rw [h, zero_mul]))
  exact mul_left_cancel₀ hr0 (by rw [e, hy, map_mul])
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
