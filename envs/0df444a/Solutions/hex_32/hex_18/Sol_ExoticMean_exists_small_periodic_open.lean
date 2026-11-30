-- Prove2me | solution 1 for ExoticMean.exists_small_periodic_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:51.218143+00:00
-- url     : https://prove2.me/submissions/2400ee11-f6d7-41ea-a0a0-d45f1c964e50

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
section
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace ExoticMean
namespace PeriodicSet
end PeriodicSet
private lemma dense_preimage_of_open {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {q : α → β} (hq : IsOpenMap q) {s : Set β} (hs : Dense s) :
    Dense (q ⁻¹' s) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, hy⟩ := hs.inter_open_nonempty (q '' U) (hq U hU) (hUne.image q)
  obtain ⟨x, hx, rfl⟩ := hy.1
  exact ⟨x, hx, hy.2⟩
end ExoticMean
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) :
    ∃ O : PeriodicSet, IsOpen O.carrier ∧ Dense O.carrier ∧
      (volume (O.carrier ∩ Ioc (0 : ℝ) 1)).toReal < ε := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let _ : NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨fun x => by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (AddCircle (1 : ℝ))
  have hD0 : (volume : Measure (AddCircle (1 : ℝ))) D = 0 := hDc.measure_zero _
  obtain ⟨U, hDU, hUo, hUμ⟩ :=
    D.exists_isOpen_lt_of_lt (μ := (volume : Measure (AddCircle (1 : ℝ))))
      (ENNReal.ofReal ε) (by rw [hD0]; exact ENNReal.ofReal_pos.mpr hε)
  have hUd : Dense U := Dense.mono hDU hDd
  let q : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have hq : Continuous q := AddCircle.continuous_mk' 1
  have hqo : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  let O : PeriodicSet :=
    { carrier := q ⁻¹' U
      measurable := (hUo.preimage hq).measurableSet
      period := by
        intro r
        have heq : q (-1 + r) = q r := by
          change ((-1 + r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
          rw [AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period]
          simp
        change q (-1 + r) ∈ U ↔ q r ∈ U
        rw [heq] }
  refine ⟨O, hUo.preimage hq, dense_preimage_of_open hqo hUd, ?_⟩
  have hμ : volume (O.carrier ∩ Ioc (0 : ℝ) 1) =
      (volume : Measure (AddCircle (1 : ℝ))) U := by
    simpa [O, q] using (AddCircle.add_projection_respects_measure 1 0
      hUo.measurableSet).symm
  rw [hμ]
  have hfin : (volume : Measure (AddCircle (1 : ℝ))) U ≠ ∞ :=
    ne_top_of_lt (hUμ.trans ENNReal.ofReal_lt_top)
  have h := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hUμ
  simpa [ENNReal.toReal_ofReal hε.le] using h
end ExoticMean
