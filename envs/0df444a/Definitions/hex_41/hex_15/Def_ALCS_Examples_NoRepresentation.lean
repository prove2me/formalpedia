-- Prove2me | Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
-- name    : ALCS_Examples_NoRepresentation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:19:32.10604+00:00
-- url     : https://prove2.me/theorems/41152eb4-0c08-506b-8789-7591b8adf081
-- title:
--   No Representation
-- statement:
--   Definitions and structural lemmas for No Representation, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_75.hex_46.Thm_ExoticMean_Periodization_periodize_add
public import Theorems.hex_c1.hex_b2.Thm_ExoticMean_Periodization_periodize_smul
public import Theorems.hex_2d.hex_14.Thm_ExoticMean_linfty_ae_norm_le

set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace ExoticMean.Counterexample
local instance _p2m_local_instance_df173129e1_47 : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
abbrev Input := Lp ℝ ∞ muPlus
abbrev ScalarSystem := ALCS ℝ ℝ ℝ ∞
def inputOne : Input := linftyConst muPlus 1
def inputIndicator (A : Set ℝ) (hA : MeasurableSet A) : Input :=
  linftyIndicator muPlus A hA
def cell : Set ℝ := Ioc 0 1
lemma cell_measurable : MeasurableSet cell := measurableSet_Ioc
def rawPeriodization (t : ℝ) (u : Input) (r : ℝ) : ℝ :=
  ∑' k : ℤ, (Ioc (0 : ℝ) t).indicator (fun s => u s) (r + (k : ℝ))
structure LocalControlData (m : LinftyPer →L[ℝ] ℝ) where
  out : ℝ → Input →ₗ[ℝ] ℝ
  /-- The exact formula `m(P(1_(0,t] u))`, on a.e. classes. -/
  formula : ∀ t, 0 ≤ t → ∀ u,
    ∃ g : LinftyPer, (⇑g.val =ᵐ[volume] rawPeriodization t u) ∧ out t u = m g
  bound : ∀ t, 0 ≤ t → ∀ u, ‖out t u‖ ≤ t * ‖u‖
  one_value : ∀ t, 0 ≤ t → out t inputOne = t
  composition : ∀ τ t, 0 ≤ τ → 0 ≤ t → ∀ u v w : Input,
    (⇑w =ᵐ[muPlus] concat τ ⇑u ⇑v) → out (τ + t) w = out τ u + out t v
  periodic_test : ∀ O : PeriodicSet,
    out 1 (inputIndicator (O.carrier ∩ cell) (O.measurable.inter cell_measurable)) =
      m O.indicator
lemma input_ae_on_halfline {p : ℝ → Prop} (hp : ∀ᵐ r ∂muPlus, p r) :
    ∀ᵐ r ∂volume, 0 ≤ r → p r :=
  (ae_restrict_iff' (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).mp hp
open Periodization
def truncated (t : ℝ) (u : Input) : TestFunction :=
  supportedInterval 0 t (⇑u) (Lp.stronglyMeasurable u) ‖u‖ (norm_nonneg _)
    (by
      filter_upwards [input_ae_on_halfline (linfty_ae_norm_le u)] with r hr
      intro hrt
      exact hr hrt.1.le)
lemma truncated_add (t : ℝ) (u v : Input) :
    periodize (truncated t (u + v)) =
      periodize (truncated t u) + periodize (truncated t v) := by
  apply periodize_add
  filter_upwards [input_ae_on_halfline (Lp.coeFn_add u v)] with r hr
  change (Ioc (0 : ℝ) t).indicator (⇑(u + v)) r =
    (Ioc (0 : ℝ) t).indicator (⇑u) r + (Ioc (0 : ℝ) t).indicator (⇑v) r
  by_cases h : r ∈ Ioc (0 : ℝ) t
  · simpa [h] using hr h.1.le
  · simp [h]
lemma truncated_smul (t c : ℝ) (u : Input) :
    periodize (truncated t (c • u)) = c • periodize (truncated t u) := by
  apply periodize_smul
  filter_upwards [input_ae_on_halfline (Lp.coeFn_smul c u)] with r hr
  change (Ioc (0 : ℝ) t).indicator (⇑(c • u)) r =
    c * (Ioc (0 : ℝ) t).indicator (⇑u) r
  by_cases h : r ∈ Ioc (0 : ℝ) t
  · simpa [h] using hr h.1.le
  · simp [h]
def localOutput (m : LinftyPer →L[ℝ] ℝ) (t : ℝ) : Input →ₗ[ℝ] ℝ where
  toFun u := m (periodize (truncated t u))
  map_add' := by intro u v; rw [truncated_add, map_add]
  map_smul' := by intro c u; rw [truncated_smul, map_smul]; rfl
namespace LocalControlData
variable {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
def phi (t : ℝ) : Input →L[ℝ] ℝ :=
  if ht : 0 ≤ t then (D.out t).mkContinuous t (D.bound t ht) else 0
lemma phi_apply (t : ℝ) (ht : 0 ≤ t) (u : Input) : D.phi t u = D.out t u := by
  simp [phi, ht]
def system : ScalarSystem where
  T := fun _ => ContinuousLinearMap.id ℝ ℝ
  T_zero := rfl
  T_add := by intros; ext; rfl
  T_cont := by intro y; exact tendsto_const_nhds
  Φ := D.phi
  composition := by
    intro τ t hτ ht u v w hw
    change D.phi (τ + t) w = D.phi τ u + D.phi t v
    rw [D.phi_apply (τ + t) (add_nonneg hτ ht),
      D.phi_apply τ hτ, D.phi_apply t ht]
    exact D.composition τ t hτ ht u v w hw
end LocalControlData
def HasIntegralRepresentation (S : ScalarSystem) : Prop :=
  ∃ B : ℝ →L[ℝ] ℝ, ∀ t : ℝ, 0 ≤ t → ∀ u : Input,
    S.Φ t u = ∫ s in Ioc (0 : ℝ) t, S.T (t - s) (B (u s))
structure YoungFunction where
  toFun : ℝ → ℝ
  zero : toFun 0 = 0
  nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ toFun x
  convex : ConvexOn ℝ (Ici 0) toFun
  continuous : ContinuousOn toFun (Ici 0)
  growth : Tendsto toFun atTop atTop
def modular (F : YoungFunction) (t : ℝ) (u : Input) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (F.toFun (|u s| / lam))
def InHeart (F : YoungFunction) (t : ℝ) (u : Input) : Prop :=
  ∀ lam : ℝ, 0 < lam → modular F t u lam < ∞
def luxemburg (F : YoungFunction) (t : ℝ) (u : Input) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ modular F t u lam ≤ 1}
def EFAdmissible (S : ScalarSystem) (F : YoungFunction) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Input,
    InHeart F t u → |S.Φ t u| ≤ C * luxemburg F t u
def SmallIndicators (S : ScalarSystem) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Set ℝ, ∃ hA : MeasurableSet A,
    A ⊆ cell ∧ (volume A).toReal < ε ∧ S.Φ 1 (inputIndicator A hA) = 1
end ExoticMean.Counterexample


