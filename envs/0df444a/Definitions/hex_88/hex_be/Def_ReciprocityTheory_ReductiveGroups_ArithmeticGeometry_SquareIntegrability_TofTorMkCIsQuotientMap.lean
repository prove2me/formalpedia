-- Prove2me | Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:04:33.919722+00:00
-- url     : https://prove2.me/theorems/88beaabc-10dc-402a-b7b6-957deab5e69d
-- title:
--   Tof Tor Mk CIs Quotient Map
-- statement:
--   Definitions and structural lemmas for Tof Tor Mk CIs Quotient Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TofTorMkCIsQuotientMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
local instance _p2m_local_instance_b5c8b9ef31_9 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance _p2m_local_instance_b5c8b9ef31_10 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance _p2m_local_instance_b5c8b9ef31_12 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def tof_torMk (d : ℕ) : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x i => (x i : UnitAddCircle)
theorem tof_torMk_isQuotientMap (d : ℕ) : IsQuotientMap (tof_torMk d) := by
  have hc : Continuous (tof_torMk d) := by
    refine continuous_pi fun i => ?_
    show Continuous fun x : Fin d → ℝ => ((x i : ℝ) : UnitAddCircle)
    first
    | exact continuous_quotient_mk'.comp (continuous_apply i)
    | exact (AddCircle.continuous_mk' 1).comp (continuous_apply i)
    | fun_prop
    | continuity
  have hsurj : Function.Surjective (tof_torMk d) := by
    intro t
    choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨x, funext hx⟩
  have ho : IsOpenMap (tof_torMk d) := by
    first
    | exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    | exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe _)
    | exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  first
  | exact ho.isQuotientMap hc hsurj
  | exact IsOpenQuotientMap.isQuotientMap ⟨hsurj, hc, ho⟩
def tof_torMkC (d : ℕ) : C((Fin d → ℝ), UnitAddTorus (Fin d)) :=
  ⟨tof_torMk d, (tof_torMk_isQuotientMap d).continuous⟩
theorem tof_torMkC_isQuotientMap (d : ℕ) : IsQuotientMap (tof_torMkC d) := by
  exact tof_torMk_isQuotientMap d
theorem tof_torMk_eq {d : ℕ} {a b : Fin d → ℝ} (h : tof_torMk d a = tof_torMk d b) :
    ∃ n : Fin d → ℤ, b = a + fun i => (n i : ℝ) := by
  have key : ∀ i, ∃ k : ℤ, b i = a i + k := by
    intro i
    have hi : ((a i : ℝ) : UnitAddCircle) = ((b i : ℝ) : UnitAddCircle) := congrFun h i
    have h0 : ((b i - a i : ℝ) : UnitAddCircle) = 0 := by
      first
      | rw [QuotientAddGroup.mk_sub, hi, sub_self]
      | rw [AddCircle.coe_sub, hi, sub_self]
      | simp [hi]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ℝ) = b i - a i := by
      first
      | exact (AddCircle.coe_eq_zero_iff 1).mp h0
      | exact AddCircle.coe_eq_zero_iff.mp h0
      | exact AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose n hn using key
  exact ⟨n, funext fun i => hn i⟩
theorem tof_torMk_factors {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), F (x + fun i => (n i : ℝ)) = F x) :
    Function.FactorsThrough (⟨F, hF⟩ : C((Fin d → ℝ), ℂ)) (tof_torMkC d) := by
  intro a b h
  obtain ⟨n, rfl⟩ := tof_torMk_eq (a := a) (b := b) h
  exact (hper a n).symm
def tof_torLift {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), F (x + fun i => (n i : ℝ)) = F x) :
    C(UnitAddTorus (Fin d), ℂ) :=
  (tof_torMkC_isQuotientMap d).lift ⟨F, hF⟩ (tof_torMk_factors F hF hper)
end
end ReciprocityTheory.ChartRestriction.G.I2


