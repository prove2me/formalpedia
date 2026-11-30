-- Prove2me | solution 1 for FoundationsML.MultiClass.neural_network_depth_weight_union_series_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:19.179042+00:00
-- url     : https://prove2.me/submissions/d7d70d3f-b31b-4134-b819-853ee9fb7611

import Mathlib

open Real

namespace KPT14Aux

abbrev T := {k : ℤ // k ≠ 0}

noncomputable def w (α : ℝ) (k : T) : ℝ := ((|((k : ℤ) : ℝ)|) + 1) ^ (-α)

lemma w_nonneg (α : ℝ) (k : T) : 0 ≤ w α k := Real.rpow_nonneg (by positivity) _

/-- product sums over tuples -/
lemma hasSum_prod (α W : ℝ) (hW : HasSum (w α) W) :
    ∀ l : ℕ, HasSum (fun k : Fin l → T => ∏ j, w α (k j)) (W ^ l) := by
  intro l
  induction l with
  | zero =>
    simpa using hasSum_unique (fun k : Fin 0 → T => ∏ j, w α (k j))
  | succ l ih =>
    have h1 : (0 : T → ℝ) ≤ w α := fun k => w_nonneg α k
    have h2 : (0 : (Fin l → T) → ℝ) ≤ (fun k : Fin l → T => ∏ j, w α (k j)) :=
      fun k => Finset.prod_nonneg fun j _ => w_nonneg α (k j)
    have hsm : Summable (fun x : T × (Fin l → T) => w α x.1 * ∏ j, w α (x.2 j)) :=
      Summable.mul_of_nonneg (f := w α) (g := fun k : Fin l → T => ∏ j, w α (k j))
        hW.summable ih.summable h1 h2
    have hm : HasSum (fun x : T × (Fin l → T) => w α x.1 * ∏ j, w α (x.2 j)) (W * W ^ l) :=
      HasSum.mul (f := w α) (g := fun k : Fin l → T => ∏ j, w α (k j)) hW ih hsm
    rw [pow_succ']
    rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => T)).hasSum_iff]
    refine hm.congr_fun ?_
    rintro ⟨k0, k⟩
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

end KPT14Aux

open KPT14Aux

theorem solution (α t : ℝ) (hα : 1 < α) (ht : 0 ≤ t)
    (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2) :
    Summable (fun p : (Σ l : ℕ, Fin l → {k : ℤ // k ≠ 0}) =>
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2)) ∧
    ∑' p : (Σ l : ℕ, Fin l → {k : ℤ // k ≠ 0}),
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2) ≤
      2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2) := by
  set Z := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) with hZ
  -- summability of the zeta tail
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ (-α)) := Real.summable_nat_rpow.2 (by linarith)
  have hs1 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-α)) := by
    have := (summable_nat_add_iff 1).2 hs0
    simpa using this
  have hs2 : Summable (fun k : ℕ => ((k : ℝ) + 2) ^ (-α)) := by
    have := (summable_nat_add_iff 2).2 hs0
    simpa using this
  set W := ∑' k : ℕ, ((k : ℝ) + 2) ^ (-α) with hWdef
  have hZW : Z = 1 + W := by
    rw [hZ, hs1.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    congr 1; refine tsum_congr fun k => ?_; push_cast; ring_nf
  have hW1 : 2 * W < 1 := by linarith
  have hW0 : 0 ≤ W := tsum_nonneg fun k => Real.rpow_nonneg (by positivity) _
  -- sum over ℤ \ {0}
  have hT : HasSum (w α) (2 * W) := by
    set g : ℤ → ℝ := fun k => if k = 0 then 0 else (|(k : ℝ)| + 1) ^ (-α) with hg
    have hpos : HasSum (fun n : ℕ => g (n + 1)) W := by
      convert hs2.hasSum using 1; funext n
      simp only [hg]; rw [if_neg (by omega)]; push_cast
      rw [abs_of_nonneg (by positivity)]; ring_nf
    have hneg : HasSum (fun n : ℕ => g (-(n + 1))) W := by
      convert hs2.hasSum using 1; funext n
      simp only [hg]; rw [if_neg (by omega)]; push_cast
      rw [abs_of_nonpos (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])]; ring_nf
    have hall := hpos.of_add_one_of_neg_add_one hneg
    simp only [hg, if_pos rfl, add_zero] at hall
    have : HasSum (fun k : T => g k) (W + W) := by
      refine (hasSum_subtype_iff_indicator (s := {k : ℤ | k ≠ 0}) (f := g)).2 ?_
      convert hall using 1
      funext k
      by_cases hk : k = 0
      · simp [hk, hg]
      · simp [Set.indicator, hk, hg]
    rw [show 2 * W = W + W by ring]
    convert this using 1
    funext k; simp only [w, hg, if_neg k.2]
  have hprod := hasSum_prod α (2 * W) hT
  set c : ℝ := 2 * Real.exp (-2 * t ^ 2) with hc
  set G : (Σ l : ℕ, Fin l → T) → ℝ := fun p => c * ∏ j, w α (p.2 j) with hG
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => w_nonneg α _)
  have hfib : ∀ l, HasSum (fun k : Fin l → T => G ⟨l, k⟩) (c * (2 * W) ^ l) :=
    fun l => (hprod l).mul_left c
  have hgeo : HasSum (fun l : ℕ => c * (2 * W) ^ l) (c * (1 - 2 * W)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hW1).mul_left c
  have hGs : Summable G := by
    rw [summable_sigma_of_nonneg hG0]
    refine ⟨fun l => (hfib l).summable, ?_⟩
    simp only [fun l => (hfib l).tsum_eq]; exact hgeo.summable
  have hGt : ∑' p, G p = c * (1 - 2 * W)⁻¹ := by
    rw [hGs.tsum_sigma']
    · simp only [fun l => (hfib l).tsum_eq]; exact hgeo.tsum_eq
    · exact fun l => (hfib l).summable
  -- pointwise comparison
  have hpt : ∀ p : (Σ l : ℕ, Fin l → T),
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2)
        ≤ G p := by
    rintro ⟨l, k⟩
    simp only [hG, hc]
    set b : Fin l → ℝ := fun j => α / 2 * Real.log (|((k j : ℤ) : ℝ)| + 1) with hb
    have hb0 : ∀ j, 0 ≤ b j := fun j => mul_nonneg (by linarith)
      (Real.log_nonneg (by linarith [abs_nonneg ((k j : ℤ) : ℝ)]))
    set a := ∑ j, Real.sqrt (b j) with ha
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
    have hsq : ∑ j, b j ≤ a ^ 2 := by
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j => Real.sqrt (b j)) (fun j _ => Real.sqrt_nonneg _)
      simpa [Real.sq_sqrt (hb0 _)] using this
    have hprodexp : ∏ j, w α (k j) = Real.exp (-α * ∑ j, Real.log (|((k j : ℤ) : ℝ)| + 1)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [w, Real.rpow_def_of_pos (by positivity)]; ring_nf
    rw [hprodexp, mul_assoc, ← Real.exp_add]
    gcongr
    have : ∑ j, b j = α / 2 * ∑ j, Real.log (|((k j : ℤ) : ℝ)| + 1) := by
      rw [hb, Finset.mul_sum]
    nlinarith
  have hfs : Summable (fun p : (Σ l : ℕ, Fin l → T) =>
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2)) :=
    Summable.of_nonneg_of_le (fun p => by positivity) hpt hGs
  refine ⟨hfs, ?_⟩
  calc _ ≤ ∑' p, G p := hfs.tsum_le_tsum hpt hGs
    _ = c * (1 - 2 * W)⁻¹ := hGt
    _ = 2 * (3 - 2 * Z)⁻¹ * Real.exp (-2 * t ^ 2) := by
      rw [hc, hZW]; ring_nf
