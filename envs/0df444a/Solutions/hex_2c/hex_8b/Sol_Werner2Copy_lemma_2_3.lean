-- Prove2me | solution 1 for Werner2Copy.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:56:59.264338+00:00
-- url     : https://prove2.me/submissions/ea04e1c7-e295-4cc0-99ab-bdd75e4a80fd

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder

open Werner2Copy

namespace P2M_2c8bbeee


open Complex

/-- the index permutation underlying `flip13` -/
def σ13 {d : ℕ} (p : (Fin d × Fin d) × (Fin d × Fin d)) : (Fin d × Fin d) × (Fin d × Fin d) :=
  ((p.2.1, p.1.2), (p.1.1, p.2.2))

def aT {d : ℕ} (X Y : Fin d × Fin d → ℂ) (i j l : Fin d) : ℂ :=
  starRingEnd ℂ (X (i, j)) * X (i, l) - starRingEnd ℂ (Y (i, j)) * Y (i, l)

def wT {d : ℕ} (X Y : Fin d × Fin d → ℂ) (i k j : Fin d) : ℂ :=
  starRingEnd ℂ (X (i, j)) * Y (k, j) + X (k, j) * starRingEnd ℂ (Y (i, j))

def e4 (d : ℕ) : (Fin d × Fin d × Fin d × Fin d) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) where
  toFun x := ((x.2.2.2, x.1), (x.2.2.1, x.2.1))
  invFun p := (p.1.2, p.2.2, p.2.1, p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma key {d : ℕ} (X Y : Fin d × Fin d → ℂ) :
    ∑ p, (tensor X X + tensor Y Y) p * starRingEnd ℂ ((tensor X X + tensor Y Y) (σ13 p)) =
    ∑ j, ∑ l, ((∑ i, aT X Y i j l) * starRingEnd ℂ (∑ k, aT X Y k j l)) +
    ∑ i, ∑ k, ((∑ j, wT X Y i k j) * starRingEnd ℂ (∑ l, wT X Y i k l)) := by
  have hL : ∑ p, (tensor X X + tensor Y Y) p * starRingEnd ℂ ((tensor X X + tensor Y Y) (σ13 p)) =
      ∑ j, ∑ l, ∑ i, ∑ k, (X (k, j) * X (i, l) + Y (k, j) * Y (i, l)) *
        starRingEnd ℂ (X (i, j) * X (k, l) + Y (i, j) * Y (k, l)) := by
    rw [← Fintype.sum_equiv (e4 d) (fun x => (X (x.2.2.2, x.1) * X (x.2.2.1, x.2.1) +
        Y (x.2.2.2, x.1) * Y (x.2.2.1, x.2.1)) *
        starRingEnd ℂ (X (x.2.2.1, x.1) * X (x.2.2.2, x.2.1) + Y (x.2.2.1, x.1) * Y (x.2.2.2, x.2.1)))
        _ (fun x => rfl)]
    simp only [Fintype.sum_prod_type]
  have h1 : ∀ j l, (∑ i, aT X Y i j l) * starRingEnd ℂ (∑ k, aT X Y k j l) =
      ∑ i, ∑ k, aT X Y i j l * starRingEnd ℂ (aT X Y k j l) := by
    intro j l
    rw [map_sum, Finset.sum_mul_sum]
  have h2 : ∀ i k, (∑ j, wT X Y i k j) * starRingEnd ℂ (∑ l, wT X Y i k l) =
      ∑ j, ∑ l, wT X Y i k j * starRingEnd ℂ (wT X Y i k l) := by
    intro i k
    rw [map_sum, Finset.sum_mul_sum]
  simp only [h1, h2]
  -- reorder the second sum from (i,k,j,l) to (j,l,i,k)
  have h3 : ∑ i, ∑ k, ∑ j, ∑ l, wT X Y i k j * starRingEnd ℂ (wT X Y i k l) =
      ∑ j, ∑ l, ∑ i, ∑ k, wT X Y i k j * starRingEnd ℂ (wT X Y i k l) := by
    rw [← Fintype.sum_prod_type' (fun i k => ∑ j, ∑ l, wT X Y i k j * starRingEnd ℂ (wT X Y i k l))]
    rw [← Fintype.sum_prod_type' (fun j l => ∑ i, ∑ k, wT X Y i k j * starRingEnd ℂ (wT X Y i k l))]
    simp only [← Fintype.sum_prod_type' (fun j l => wT X Y _ _ j * starRingEnd ℂ (wT X Y _ _ l))]
    simp only [← Fintype.sum_prod_type' (fun i k => wT X Y i k _ * starRingEnd ℂ (wT X Y i k _))]
    exact Finset.sum_comm
  rw [h3, hL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [aT, wT, map_add, map_mul, map_sub, Complex.conj_conj]
  ring


lemma swap_eq {d : ℕ} (ψ : V4 d) (hψs : flip13 (flip24 ψ) = ψ) (q : (Fin d × Fin d) × (Fin d × Fin d)) :
    ψ (q.2, q.1) = ψ q := by
  have := congrFun hψs q
  simpa [flip13, flip24] using this

lemma qproj_apply {d : ℕ} (ψ : V4 d) (hψs : flip13 (flip24 ψ) = ψ) (p) :
    Qproj ψ p = (1/2 : ℂ) * (ψ p - ψ (σ13 p)) := by
  have e1 := swap_eq ψ hψs ((p.2.1, p.1.2), (p.1.1, p.2.2))
  have e2 := swap_eq ψ hψs ((p.1.1, p.2.2), (p.2.1, p.1.2))
  simp only [Qproj, projA13, projA24, flip13, flip24, σ13, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul] at *
  rw [e1]
  have e3 : ψ ((p.2.1, p.2.2), (p.1.1, p.1.2)) = ψ p := by
    have := swap_eq ψ hψs p
    simpa using this
  rw [e3]
  ring

lemma vecNormSq_Q {d : ℕ} (ψ : V4 d) (hψs : flip13 (flip24 ψ) = ψ) :
    WernerTwoCopy.vecNormSq (Qproj ψ) =
      (1/2) * WernerTwoCopy.vecNormSq ψ -
        (1/2) * (∑ p, ψ p * starRingEnd ℂ (ψ (σ13 p))).re := by
  let σe : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) :=
    { toFun := σ13, invFun := σ13, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hσ : ∑ p, Complex.normSq (ψ (σ13 p)) = ∑ p, Complex.normSq (ψ p) :=
    Equiv.sum_comp σe (fun p => Complex.normSq (ψ p))
  unfold WernerTwoCopy.vecNormSq
  simp only [qproj_apply ψ hψs, norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_sub,
    Complex.re_sum]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hσ]
  norm_num
  ring

lemma main_ineq {d : ℕ} (X Y : Fin d × Fin d → ℂ)
    (hψs : flip13 (flip24 (tensor X X + tensor Y Y)) = tensor X X + tensor Y Y) :
    WernerTwoCopy.vecNormSq (Qproj (tensor X X + tensor Y Y)) ≤
      (1 / 2) * WernerTwoCopy.vecNormSq (tensor X X + tensor Y Y) := by
  rw [vecNormSq_Q _ hψs, key X Y]
  have h0 : 0 ≤ (∑ j, ∑ l, ((∑ i, aT X Y i j l) * starRingEnd ℂ (∑ k, aT X Y k j l)) +
      ∑ i, ∑ k, ((∑ j, wT X Y i k j) * starRingEnd ℂ (∑ l, wT X Y i k l))).re := by
    simp only [Complex.mul_conj, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro _ _ <;> apply Finset.sum_nonneg <;>
      intro _ _ <;> exact Complex.normSq_nonneg _
  linarith



lemma sym_decomp (a m e : ℂ) : ∃ u0 u1 v0 v1 : ℂ,
    u0 * u0 + v0 * v0 = a ∧ u0 * u1 + v0 * v1 = m ∧ u1 * u1 + v1 * v1 = e := by
  by_cases ha : a = 0
  · by_cases he : e = 0
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (m / 2) (by norm_num : 0 < 2)
      refine ⟨s, s, Complex.I * s, -(Complex.I * s), ?_, ?_, ?_⟩
      · rw [ha]; ring_nf; rw [Complex.I_sq]; ring
      · ring_nf; rw [Complex.I_sq, hs]; ring
      · rw [he]; ring_nf; rw [Complex.I_sq]; ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq e (by norm_num : 0 < 2)
      have hs0 : s ≠ 0 := by rintro rfl; apply he; rw [← hs]; ring
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(m ^ 2 / e)) (by norm_num : 0 < 2)
      refine ⟨m / s, s, t, 0, ?_, ?_, ?_⟩
      · rw [ha]
        have : t * t = -(m ^ 2 / e) := by rw [← ht]; ring
        rw [this, ← hs]; field_simp; ring
      · field_simp; ring
      · rw [← hs]; ring
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by rintro rfl; apply ha; rw [← hs]; ring
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (e - m ^ 2 / a) (by norm_num : 0 < 2)
    refine ⟨s, m / s, 0, t, ?_, ?_, ?_⟩
    · rw [← hs]; ring
    · field_simp; ring
    · have : t * t = e - m ^ 2 / a := by rw [← ht]; ring
      rw [this, ← hs]; field_simp; ring

lemma span_two {V : Type*} [AddCommGroup V] [Module ℂ V] (H : Submodule ℂ V)
    [FiniteDimensional ℂ H] (hH : Module.finrank ℂ H ≤ 2) :
    ∃ h : Fin 2 → V, ∀ x ∈ H, ∃ c : Fin 2 → ℂ, x = ∑ a, c a • h a := by
  set n := Module.finrank ℂ H with hn
  let b := Module.finBasis ℂ H
  refine ⟨fun a => if ha : (a : ℕ) < n then (b ⟨a, ha⟩ : V) else 0, fun x hx => ?_⟩
  refine ⟨fun a => if ha : (a : ℕ) < n then b.repr ⟨x, hx⟩ ⟨a, ha⟩ else 0, ?_⟩
  have hx' := b.sum_repr ⟨x, hx⟩
  have hx2 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : V) := by
    have := congrArg Subtype.val hx'
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  refine hx2.trans ?_
  refine Fintype.sum_of_injective (Fin.castLE hH) (Fin.castLE_injective hH) _ _ ?_ ?_
  · intro a ha
    have : ¬ (a : ℕ) < n := by
      intro h
      exact ha ⟨⟨a, h⟩, Fin.ext rfl⟩
    simp [this]
  · intro i
    simp [Fin.castLE, i.2]


lemma decomp {d : ℕ} (H : Submodule ℂ (Fin d × Fin d → ℂ)) (hH : Module.finrank ℂ H ≤ 2)
    (ψ : V4 d) (hψH : ψ ∈ tensorSpan H) (hψs : flip13 (flip24 ψ) = ψ) :
    ∃ X Y : Fin d × Fin d → ℂ, ψ = tensor X X + tensor Y Y := by
  obtain ⟨h, hh⟩ := span_two H hH
  have hle : tensorSpan H ≤
      Submodule.span ℂ (Set.range fun ab : Fin 2 × Fin 2 => tensor (h ab.1) (h ab.2)) := by
    unfold tensorSpan
    rw [Submodule.span_le]
    rintro φ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨cx, rfl⟩ := hh x hx
    obtain ⟨cy, rfl⟩ := hh y hy
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ab => cx ab.1 * cy ab.2, ?_⟩
    funext p
    simp [tensor, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hle hψH)
  have hψ : ∀ q : (Fin d × Fin d) × (Fin d × Fin d), ψ q =
      c (0,0) * (h 0 q.1 * h 0 q.2) + c (0,1) * (h 0 q.1 * h 1 q.2) +
      c (1,0) * (h 1 q.1 * h 0 q.2) + c (1,1) * (h 1 q.1 * h 1 q.2) := by
    intro q
    rw [← hc]
    simp [tensor, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  obtain ⟨u0, u1, v0, v1, h1, h2, h3⟩ :=
    sym_decomp (c (0,0)) ((c (0,1) + c (1,0)) / 2) (c (1,1))
  refine ⟨u0 • h 0 + u1 • h 1, v0 • h 0 + v1 • h 1, ?_⟩
  funext q
  have hq : ψ q = (ψ q + ψ (q.2, q.1)) / 2 := by rw [swap_eq ψ hψs q]; ring
  rw [hq, hψ q, hψ (q.2, q.1)]
  simp only [tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(h 0 q.1 * h 0 q.2)) * h1 +
    (-(h 0 q.1 * h 1 q.2 + h 1 q.1 * h 0 q.2)) * h2 + (-(h 1 q.1 * h 1 q.2)) * h3

end P2M_2c8bbeee

theorem solution (d : ℕ) (H : Submodule ℂ (Fin d × Fin d → ℂ)) (hH : Module.finrank ℂ H ≤ 2)
    (ψ : V4 d) (hψH : ψ ∈ tensorSpan H) (hψs : flip13 (flip24 ψ) = ψ) :
    WernerTwoCopy.vecNormSq (Qproj ψ) ≤ (1 / 2) * WernerTwoCopy.vecNormSq ψ := by
  obtain ⟨X, Y, rfl⟩ := P2M_2c8bbeee.decomp H hH ψ hψH hψs
  exact P2M_2c8bbeee.main_ineq X Y hψs
