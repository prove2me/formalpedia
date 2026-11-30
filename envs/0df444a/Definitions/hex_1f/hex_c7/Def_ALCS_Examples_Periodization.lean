-- Prove2me | Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
-- name    : ALCS_Examples_Periodization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:59:19.466215+00:00
-- url     : https://prove2.me/theorems/1fc7708f-8592-4999-93f8-4a0045af36bd
-- title:
--   Periodization
-- statement:
--   Definitions and structural lemmas for Periodization, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace ExoticMean.Periodization
structure TestFunction where
  val : ℝ → ℝ
  measurable : StronglyMeasurable val
  supported : ∃ n : ℕ, ∀ x, x ∉ Icc (-(n : ℝ)) n → val x = 0
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume, ‖val x‖ ≤ C
def raw (f : ℝ → ℝ) (r : ℝ) : ℝ := ∑' k : ℤ, f (r + (k : ℝ))
def window (n : ℕ) (r : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-(n : ℝ) - r⌉ ⌊(n : ℝ) - r⌋
lemma outside_window (f : TestFunction) {n : ℕ}
    (hn : ∀ x, x ∉ Icc (-(n : ℝ)) n → f.val x = 0)
    (r : ℝ) (k : ℤ) (hk : k ∉ window n r) : f.val (r + k) = 0 := by
  apply hn
  intro hx
  apply hk
  simp only [window, Finset.mem_Icc]
  exact ⟨Int.ceil_le.mpr (by linarith [hx.1]),
    Int.le_floor.mpr (by linarith [hx.2])⟩
lemma raw_eq_sum (f : TestFunction) {n : ℕ}
    (hn : ∀ x, x ∉ Icc (-(n : ℝ)) n → f.val x = 0) (r : ℝ) :
    raw f.val r = ∑ k ∈ window n r, f.val (r + k) :=
  tsum_eq_sum (outside_window f hn r)
lemma window_card_le (n : ℕ) (r : ℝ) : (window n r).card ≤ 2 * n + 1 := by
  have h : ⌊(n : ℝ) - r⌋ + 1 - ⌈-(n : ℝ) - r⌉ ≤ (2 * n + 1 : ℤ) := by
    have hreal : (⌊(n : ℝ) - r⌋ : ℝ) + 1 - (⌈-(n : ℝ) - r⌉ : ℝ) ≤
        (2 * n + 1 : ℝ) := by
      linarith [Int.floor_le ((n : ℝ) - r), Int.le_ceil (-(n : ℝ) - r)]
    exact_mod_cast hreal
  simp only [window, Int.card_Icc]
  omega
lemma raw_int_shift (f : ℝ → ℝ) (r : ℝ) (j : ℤ) :
    raw f (r + j) = raw f r := by
  unfold raw
  convert (Equiv.addLeft j).tsum_eq (fun k : ℤ => f (r + k)) using 1
  congr 1
  funext k
  congr 1
  change r + (j : ℝ) + (k : ℝ) = r + ((j + k : ℤ) : ℝ)
  push_cast
  ring
lemma TestFunction.raw_measurable (f : TestFunction) : StronglyMeasurable (raw f.val) := by
  apply StronglyMeasurable.tsum
  intro k
  exact f.measurable.comp_measurable (measurable_id.add measurable_const)
lemma ae_shifts {p : ℝ → Prop} (hp : ∀ᵐ r ∂volume, p r) :
    ∀ᵐ r ∂volume, ∀ k : ℤ, p (r + k) := by
  apply ae_all_iff.mpr
  intro k
  exact (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae hp
lemma raw_bound (f : TestFunction) : ∃ C : ℝ, ∀ᵐ r ∂volume, ‖raw f.val r‖ ≤ C := by
  obtain ⟨n, hn⟩ := f.supported
  obtain ⟨C, hC⟩ := f.bounded
  have hC0 : 0 ≤ C := by
    obtain ⟨r, hr⟩ := hC.exists
    exact (norm_nonneg _).trans hr
  refine ⟨(2 * n + 1 : ℕ) * C, ?_⟩
  filter_upwards [ae_shifts hC] with r hr
  rw [raw_eq_sum f hn]
  calc
    ‖∑ k ∈ window n r, f.val (r + k)‖ ≤
        ∑ k ∈ window n r, ‖f.val (r + k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ window n r, C := Finset.sum_le_sum (fun k _ => hr k)
    _ = (window n r).card * C := by simp
    _ ≤ (2 * n + 1 : ℕ) * C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast window_card_le n r) hC0
lemma TestFunction.raw_memLp (f : TestFunction) : MemLp (raw f.val) ∞ volume := by
  obtain ⟨C, hC⟩ := raw_bound f
  exact memLp_top_of_bound f.raw_measurable.aestronglyMeasurable C hC
def periodize (f : TestFunction) : LinftyPer :=
  ⟨f.raw_memLp.toLp (raw f.val), by
    apply Lp.ext
    have hf := f.raw_memLp.coeFn_toLp
    have hs := (measurePreserving_add_left (volume : Measure ℝ) (-1)).quasiMeasurePreserving.ae hf
    filter_upwards [shift_ae 1 (f.raw_memLp.toLp (raw f.val)), hf, hs] with r h1 h2 h3
    rw [h1, h2, h3]
    simpa [add_comm] using raw_int_shift f.val r (-1)⟩
def supportedInterval (a b : ℝ) (f : ℝ → ℝ) (hf : StronglyMeasurable f)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ r ∂volume, r ∈ Ioc a b → ‖f r‖ ≤ C) : TestFunction where
  val := (Ioc a b).indicator f
  measurable := hf.indicator measurableSet_Ioc
  supported := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max |a| |b|)
    refine ⟨n, ?_⟩
    intro r hr
    apply indicator_of_notMem
    intro hab
    apply hr
    have ha : |a| < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hb : |b| < (n : ℝ) := (le_max_right _ _).trans_lt hn
    exact ⟨by linarith [neg_abs_le a, hab.1], by linarith [le_abs_self b, hab.2]⟩
  bounded := by
    refine ⟨C, ?_⟩
    filter_upwards [hbound] with r hr
    by_cases hab : r ∈ Ioc a b
    · simpa [hab] using hr hab
    · simpa [hab] using hC
def interval (a b c : ℝ) : TestFunction :=
  supportedInterval a b (fun _ => c) stronglyMeasurable_const ‖c‖ (norm_nonneg _)
    (Eventually.of_forall (fun _ _ => le_rfl))
def shifted (a : ℝ) (f : TestFunction) : TestFunction where
  val r := f.val (-a + r)
  measurable := f.measurable.comp_measurable (measurable_const.add measurable_id)
  supported := by
    obtain ⟨n, hn⟩ := f.supported
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) + |a|)
    refine ⟨N, ?_⟩
    intro r hr
    apply hn
    intro hx
    apply hr
    exact ⟨by linarith [neg_abs_le a, hx.1], by linarith [le_abs_self a, hx.2]⟩
  bounded := by
    obtain ⟨C, hC⟩ := f.bounded
    exact ⟨C, (measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae hC⟩
end ExoticMean.Periodization


