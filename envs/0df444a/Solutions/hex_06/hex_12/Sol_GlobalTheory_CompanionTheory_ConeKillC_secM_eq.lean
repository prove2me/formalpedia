-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.secM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:15.677689+00:00
-- url     : https://prove2.me/submissions/02585c78-a1eb-4fbb-906e-808140bc1879

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_surj
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_eq_zero
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution (t : AD K L) (u u' : NH t) (c : ℕ) (l l' : K.H c →ₗ[R] L.H c)
    (h : ∀ x hx hz, L.cls (u.h c x - u'.h c x) hz = l (K.cls x hx) - l' (K.cls x hx)) : secM t u c l = secM t u' c l' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, hx, rfl⟩ := cls_surj K c y
  have hz : L.d c (u.h c x - u'.h c x) = 0 := by
    have e := u.eq c x
    have e' := u'.eq c x
    rw [hx, map_zero, sub_zero] at e e'
    rw [map_sub, e, e', sub_self]
  change (sec u).mapH c (K.cls x hx) + (inc t).mapH c (l (K.cls x hx)) =
    (sec u').mapH c (K.cls x hx) + (inc t).mapH c (l' (K.cls x hx))
  have e2 : (inc t).mapH c (l (K.cls x hx)) - (inc t).mapH c (l' (K.cls x hx)) =
      (inc t).mapH c (L.cls _ hz) := by rw [← map_sub, h x hx hz]
  have e1 : (sec u).mapH c (K.cls x hx) - (sec u').mapH c (K.cls x hx) + (inc t).mapH c (L.cls _ hz) = 0 := by
    have hw : ((sec u).f c x - (sec u').f c x + (inc t).f c (u.h c x - u'.h c x)) = 0 := by
      refine Prod.ext ?_ ?_
      · change -(u.h c x) - -(u'.h c x) + (u.h c x - u'.h c x) = 0
        abel
      · change x - x + 0 = 0
        abel
    have hc : ∀ v (hv : (cone t).d c v = 0), v = 0 → (cone t).cls v hv = 0 := by
      intro v hv e
      subst e
      exact ((cls_eq_zero _ _ _).2 (Submodule.zero_mem _))
    have hv : (cone t).d c ((sec u).f c x - (sec u').f c x + (inc t).f c (u.h c x - u'.h c x)) = 0 := by rw [hw, map_zero]
    exact hc _ hv hw
  rw [← sub_eq_zero]
  have e3 : (sec u).mapH c (K.cls x hx) + (inc t).mapH c (l (K.cls x hx)) -
      ((sec u').mapH c (K.cls x hx) + (inc t).mapH c (l' (K.cls x hx))) =
      ((sec u).mapH c (K.cls x hx) - (sec u').mapH c (K.cls x hx) + (inc t).mapH c (L.cls _ hz)) +
      ((inc t).mapH c (l (K.cls x hx)) - (inc t).mapH c (l' (K.cls x hx)) - (inc t).mapH c (L.cls _ hz)) := by abel
  rw [e3, e1, e2, sub_self, add_zero]
end GlobalTheory.CompanionTheory.ConeKillC
