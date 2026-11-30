-- Prove2me | Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
-- name    : ALCS_Examples_ExoticMean
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:57:26.839642+00:00
-- url     : https://prove2.me/theorems/bc2b3c41-741e-5ae2-b9dc-71643fa737b1
-- title:
--   Exotic Mean
-- statement:
--   Definitions and structural lemmas for Exotic Mean, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace ExoticMean
local instance _p2m_local_instance_bcec75bb9a_47 : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
def linftyConst {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) :
    Lp ℝ ∞ μ :=
  (memLp_top_of_bound stronglyMeasurable_const.aestronglyMeasurable ‖c‖
    (Eventually.of_forall (fun _ => le_rfl))).toLp (fun _ => c)
lemma linftyConst_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) :
    ⇑(linftyConst μ c) =ᵐ[μ] fun _ => c :=
  MemLp.coeFn_toLp _
def linftyIndicator {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) : Lp ℝ ∞ μ :=
  (memLp_top_of_bound
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx]))).toLp
      (s.indicator (fun _ => (1 : ℝ)))
lemma linftyIndicator_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) :
    ⇑(linftyIndicator μ s hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp _
abbrev Ambient := Lp ℝ ∞ (volume : Measure ℝ)
def shift (a : ℝ) : Ambient →ₗ[ℝ] Ambient :=
  Lp.compMeasurePreservingₗ ℝ (fun r : ℝ => -a + r)
    (measurePreserving_add_left (volume : Measure ℝ) (-a))
lemma shift_ae (a : ℝ) (f : Ambient) :
    ⇑(shift a f) =ᵐ[volume] fun r => f (-a + r) :=
  Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_left (volume : Measure ℝ) (-a))
lemma shift_add (a b : ℝ) (f : Ambient) :
    shift (a + b) f = shift a (shift b f) := by
  apply Lp.ext
  have hab := (measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae
      (shift_ae b f)
  filter_upwards [shift_ae (a + b) f, shift_ae a (shift b f), hab] with r h1 h2 h3
  rw [h1, h2, h3]
  congr 1
  ring
lemma shift_commute (a b : ℝ) (f : Ambient) :
    shift a (shift b f) = shift b (shift a f) := by
  rw [← shift_add, ← shift_add, add_comm a b]
def periodicSubspace : Submodule ℝ Ambient where
  carrier := {f | shift 1 f = f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change shift 1 (f + g) = f + g
    rw [map_add, hf, hg]
  smul_mem' := by
    intro c f hf
    change shift 1 (c • f) = c • f
    rw [map_smul, hf]
abbrev LinftyPer := periodicSubspace
def translate (a : ℝ) : LinftyPer →ₗ[ℝ] LinftyPer where
  toFun f := ⟨shift a f.val, by
    change shift 1 (shift a f.val) = shift a f.val
    rw [shift_commute, f.property]⟩
  map_add' := by intros; apply Subtype.ext; apply map_add
  map_smul' := by intros; apply Subtype.ext; apply map_smul
lemma shift_const (a c : ℝ) : shift a (linftyConst volume c) = linftyConst volume c := by
  apply Lp.ext
  have hc := (measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae
      (linftyConst_ae volume c)
  filter_upwards [shift_ae a (linftyConst volume c), linftyConst_ae volume c, hc]
    with r hr h1 h2
  exact hr.trans (h2.trans h1.symm)
def one : LinftyPer := ⟨linftyConst volume 1, shift_const 1 1⟩
def integral01 (f : LinftyPer) : ℝ := ∫ r in Ioc (0 : ℝ) 1, f.val r
def Positive (m : LinftyPer →ₗ[ℝ] ℝ) : Prop :=
  ∀ f, (∀ᵐ r ∂volume, 0 ≤ f.val r) → 0 ≤ m f
lemma dense_inter_open {s t : Set ℝ}
    (hs : IsOpen s) (hds : Dense s) (hdt : Dense t) : Dense (s ∩ t) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hdt.inter_open_nonempty (U ∩ s) (hU.inter hs)
    (hds.inter_open_nonempty U hU hUne)
  exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
def vanishingOnDenseOpen : Submodule ℝ LinftyPer where
  carrier := {f | ∃ O : Set ℝ, IsOpen O ∧ Dense O ∧
    ∀ᵐ r ∂volume, r ∈ O → f.val r = 0}
  zero_mem' := by
    refine ⟨univ, isOpen_univ, dense_univ, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ ∞ (volume : Measure ℝ)] with r hr
    intro _
    exact hr
  add_mem' := by
    rintro f g ⟨O, hOo, hOd, hf⟩ ⟨P, hPo, hPd, hg⟩
    refine ⟨O ∩ P, hOo.inter hPo, dense_inter_open hOo hOd hPd, ?_⟩
    filter_upwards [hf, hg, Lp.coeFn_add f.val g.val] with r hfr hgr hsum
    intro hr
    change (f.val + g.val) r = 0
    simpa [hfr hr.1, hgr hr.2] using hsum
  smul_mem' := by
    rintro c f ⟨O, hOo, hOd, hf⟩
    refine ⟨O, hOo, hOd, ?_⟩
    filter_upwards [hf, Lp.coeFn_smul c f.val] with r hfr hsmul
    intro hr
    change (c • f.val) r = 0
    simpa [hfr hr] using hsmul
structure PeriodicSet where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  period : ∀ r : ℝ, -1 + r ∈ carrier ↔ r ∈ carrier
namespace PeriodicSet
def indicator (O : PeriodicSet) : LinftyPer :=
  ⟨linftyIndicator volume O.carrier O.measurable, by
    apply Lp.ext
    have hs := (measurePreserving_add_left (volume : Measure ℝ) (-1)).quasiMeasurePreserving.ae
        (linftyIndicator_ae volume O.carrier O.measurable)
    filter_upwards [shift_ae 1 (linftyIndicator volume O.carrier O.measurable),
      linftyIndicator_ae volume O.carrier O.measurable, hs] with r h1 h2 h3
    rw [h1, h2, h3]
    by_cases hr : r ∈ O.carrier
    · simp [Set.indicator, hr, (O.period r).mpr hr]
    · have hr' : -1 + r ∉ O.carrier := fun h => hr ((O.period r).mp h)
      simp [Set.indicator, hr, hr']⟩
end PeriodicSet
end ExoticMean


