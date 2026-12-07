-- Prove2me | solution 1 for LubyMIS.Derandomized.best_sample_point
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:23:53.505796+00:00
-- url     : https://prove2.me/submissions/ba79ba31-66f1-4c93-aa5e-ca816227c258

import Mathlib
import Definitions.hex_a4.hex_63.Def_LubyMIS_Derandomized_Basic
import Definitions.hex_f0.hex_5b.Def_LubyMIS_Derandomized_AlgorithmD
import Theorems.hex_ac.hex_7c.Thm_LubyMIS_Derandomized_theorem3

set_option autoImplicit false

namespace LubyMIS.Derandomized.BSPLib
open MeasureTheory ProbabilityTheory

variable {q : ℕ} [Fact q.Prime]

abbrev Ω (q : ℕ) := ZMod q × ZMod q

noncomputable def μu (q : ℕ) [Fact q.Prime] : Measure (Ω q) := (PMF.uniformOfFintype (Ω q)).toMeasure

instance : IsProbabilityMeasure (μu q) := by unfold μu; infer_instance

lemma μu_finset (F : Finset (Ω q)) : μu q (F : Set (Ω q)) = (F.card : ENNReal) / ((q : ENNReal) ^ 2) := by
  unfold μu
  rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet]
  simp [Fintype.card_prod, ZMod.card, sq]

/-- the line map -/
def L (u : ZMod q) (ω : Ω q) : ZMod q := ω.1 + ω.2 * u

noncomputable def Φ (u v : ZMod q) (huv : u ≠ v) : Ω q ≃ Ω q where
  toFun ω := (L u ω, L v ω)
  invFun ab := (ab.1 - ((ab.1 - ab.2) / (u - v)) * u, (ab.1 - ab.2) / (u - v))
  left_inv ω := by
    have h : u - v ≠ 0 := sub_ne_zero.mpr huv
    rcases ω with ⟨x, y⟩
    simp only [L, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  right_inv ab := by
    have h : u - v ≠ 0 := sub_ne_zero.mpr huv
    rcases ab with ⟨a, b⟩
    simp only [L, Prod.mk.injEq]
    constructor <;> field_simp <;> ring

lemma card_pair (u v : ZMod q) (huv : u ≠ v) (A B : Finset (ZMod q)) :
    (Finset.univ.filter (fun ω : Ω q => L u ω ∈ A ∧ L v ω ∈ B)).card = A.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun ω _ => Φ u v huv ω)
  · intro ω hω; simp only [Finset.mem_filter] at hω; simp [Φ, hω.2.1, hω.2.2]
  · intro a _ b _ h; exact (Φ u v huv).injective h
  · intro ab hab
    refine ⟨(Φ u v huv).symm ab, ?_, by simp⟩
    have : Φ u v huv ((Φ u v huv).symm ab) = ab := by simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Finset.mem_product] at hab
    have e1 : L u ((Φ u v huv).symm ab) = ab.1 := congrArg Prod.fst this
    have e2 : L v ((Φ u v huv).symm ab) = ab.2 := congrArg Prod.snd this
    rw [e1, e2]; exact hab

lemma card_single (u : ZMod q) (A : Finset (ZMod q)) :
    (Finset.univ.filter (fun ω : Ω q => L u ω ∈ A)).card = A.card * q := by
  -- pick v ≠ u
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : (u + 1) ≠ u := by
    intro h
    have : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero this
  have := card_pair u (u + 1) (Ne.symm this) A Finset.univ
  simp only [Finset.mem_univ, and_true, Finset.card_univ, ZMod.card] at this
  exact this

lemma ennreal_key (x y z c : ℕ) (hc : c ≠ 0) (h : x * c = y * z) :
    (x : ENNReal) / c = (y / c) * (z / c) := by
  have hc' : (c : ENNReal) ≠ 0 := by exact_mod_cast hc
  have h' : (y : ENNReal) * z = x * c := by exact_mod_cast h.symm
  calc (x : ENNReal) / c = (x : ENNReal) * (c : ENNReal)⁻¹ * ((c : ENNReal) * (c : ENNReal)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hc' (ENNReal.natCast_ne_top c), mul_one, div_eq_mul_inv]
    _ = ((x : ENNReal) * c) * ((c : ENNReal)⁻¹ * (c : ENNReal)⁻¹) := by ring
    _ = ((y : ENNReal) * z) * ((c : ENNReal)⁻¹ * (c : ENNReal)⁻¹) := by rw [h']
    _ = ((y : ENNReal) / c) * ((z : ENNReal) / c) := by simp only [div_eq_mul_inv]; ring

lemma cast_ne {n : ℕ} (hnq : n ≤ q) (u v : Fin n) (huv : u ≠ v) :
    ((u : ℕ) : ZMod q) ≠ ((v : ℕ) : ZMod q) := by
  intro h
  apply huv
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  exact Fin.ext this

lemma card_lt (N : ℕ) (hN : N ≤ q) : (Finset.univ.filter (fun z : ZMod q => z.val < N)).card = N := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  refine Eq.trans ?_ (Finset.card_range N)
  apply Finset.card_bij' (i := fun (z : ZMod q) _ => z.val) (j := fun (k : ℕ) _ => (k : ZMod q))
  · intro z hz; simp only [Finset.mem_filter] at hz; simpa using hz.2
  · intro k hk; simp only [Finset.mem_range] at hk
    simp [ZMod.val_natCast_of_lt (by omega : k < q), hk]
  · intro z _; simp
  · intro k hk; simp only [Finset.mem_range] at hk; exact ZMod.val_natCast_of_lt (by omega)


lemma coinD_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n) (ω : Ω q) :
    coinD q H ω.1 ω.2 v = decide ((L ((v : ℕ) : ZMod q) ω).val < q / (2 * H.degree v)) := rfl

lemma preimage_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n) (s : Set Bool)
    [DecidablePred (· ∈ s)] :
    (fun ω : Ω q => coinD q H ω.1 ω.2 v) ⁻¹' s =
      ((Finset.univ.filter (fun ω : Ω q => L ((v : ℕ) : ZMod q) ω ∈
        (Finset.univ.filter (fun z : ZMod q => decide (z.val < q / (2 * H.degree v)) ∈ s)))) : Set (Ω q)) := by
  ext ω; simp [coinD_eq]

theorem main (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (q : ℕ)
    (hq : q.Prime) (hnq : n ≤ q) (hq2 : q ≤ 2 * n) (hdeg : ∀ i, 16 * H.degree i < n) :
    ∃ x y : ZMod q, (H.edgeFinset.card : ℝ) ≤ 18 * (eliminated H (selectB H (coinD q H x y)) : ℝ) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  let coin : Fin n → Ω q → Bool := fun v ω => coinD q H ω.1 ω.2 v
  have hmeas : ∀ v, Measurable (coin v) := fun v => measurable_of_countable _
  have hpair : Pairwise fun u v => IndepFun (coin u) (coin v) (μu q) := by
    intro u v huv
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hcuv := cast_ne hnq u v huv
    set A := Finset.univ.filter (fun z : ZMod q => decide (z.val < q / (2 * H.degree u)) ∈ s)
    set B := Finset.univ.filter (fun z : ZMod q => decide (z.val < q / (2 * H.degree v)) ∈ t)
    have e1 : coin u ⁻¹' s = ((Finset.univ.filter (fun ω : Ω q => L ((u : ℕ) : ZMod q) ω ∈ A)) : Set (Ω q)) :=
      preimage_eq H u s
    have e2 : coin v ⁻¹' t = ((Finset.univ.filter (fun ω : Ω q => L ((v : ℕ) : ZMod q) ω ∈ B)) : Set (Ω q)) :=
      preimage_eq H v t
    rw [e1, e2, ← Finset.coe_inter, ← Finset.filter_and, μu_finset, μu_finset,
      μu_finset, card_pair _ _ hcuv A B, card_single, card_single]
    have := ennreal_key (A.card * B.card) (A.card * q) (B.card * q) (q ^ 2) (pow_ne_zero 2 hq0)
      (by ring)
    push_cast at this ⊢
    exact this
  have hmarg : ∀ v, 1 ≤ H.degree v →
      (μu q).real {ω | coin v ω = true} = ((q / (2 * H.degree v) : ℕ) : ℝ) / q := by
    intro v _
    have e : {ω | coin v ω = true} = coin v ⁻¹' {true} := rfl
    rw [e, measureReal_def, preimage_eq H v {true}, μu_finset, card_single]
    have hA : (Finset.univ.filter (fun z : ZMod q =>
        decide (z.val < q / (2 * H.degree v)) ∈ ({true} : Set Bool))).card = q / (2 * H.degree v) := by
      calc _ = (Finset.univ.filter (fun z : ZMod q => z.val < q / (2 * H.degree v))).card := by
            congr 1; ext z; simp
        _ = _ := card_lt (q / (2 * H.degree v)) (Nat.div_le_self _ _)
    rw [hA]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    rw [ENNReal.toReal_div, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_natCast]
    push_cast
    field_simp
  have hV : Fintype.card (Fin n) ≤ n := by simp
  have h3 := theorem3 H n q hq hnq hq2 hV hdeg (μu q) coin hmeas hpair hmarg
  -- averaging
  by_contra hcon
  push Not at hcon
  have hint : ∫ ω, (eliminated H (selectB H (fun v => coin v ω)) : ℝ) ∂(μu q) =
      ∑ ω : Ω q, (μu q).real {ω} • (eliminated H (selectB H (fun v => coin v ω)) : ℝ) :=
    integral_fintype Integrable.of_finite
  have hsing : ∀ ω : Ω q, (μu q).real {ω} = 1 / (q : ℝ) ^ 2 := by
    intro ω
    have : ({ω} : Set (Ω q)) = (({ω} : Finset (Ω q)) : Set (Ω q)) := by simp
    rw [measureReal_def, this, μu_finset]
    simp [ENNReal.toReal_div]
  rw [hint] at h3
  simp only [hsing, smul_eq_mul] at h3
  have hqpos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (by exact_mod_cast hq.pos) 2
  have hlt : ∑ ω : Ω q, 1 / (q : ℝ) ^ 2 * (eliminated H (selectB H (fun v => coin v ω)) : ℝ) <
      ∑ ω : Ω q, 1 / (q : ℝ) ^ 2 * ((H.edgeFinset.card : ℝ) / 18) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro ω _
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have := hcon ω.1 ω.2
    linarith
  rw [Finset.sum_const, Finset.card_univ] at hlt
  simp only [Fintype.card_prod, ZMod.card, nsmul_eq_mul] at hlt
  have : (↑(q * q) : ℝ) * (1 / (q : ℝ) ^ 2 * ((H.edgeFinset.card : ℝ) / 18)) =
      1 / 18 * (H.edgeFinset.card : ℝ) := by
    push_cast; field_simp
  linarith

end LubyMIS.Derandomized.BSPLib

open LubyMIS.Derandomized in
theorem solution (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (q : ℕ)
    (hq : q.Prime) (hnq : n ≤ q) (hq2 : q ≤ 2 * n) (hdeg : ∀ i, 16 * H.degree i < n) :
    ∃ x y : ZMod q, (H.edgeFinset.card : ℝ) ≤ 18 * (eliminated H (selectB H (coinD q H x y)) : ℝ) :=
  LubyMIS.Derandomized.BSPLib.main n H q hq hnq hq2 hdeg
