-- Prove2me | Definitions.hex_7c.hex_94.Def_HeilGiraudinPairCount
-- name    : HeilGiraudinPairCount
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:32:04.287906+00:00
-- url     : https://prove2.me/theorems/7c94a613-484a-5fb4-8224-84d1416316ba
-- title:
--   Heilbronn Giraudin module GiraudinPairCount
-- statement:
--   Module `GiraudinPairCount` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinPairCount.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_d7.hex_ec.Def_HeilGiraudinIntegerSampling

/-! Port of `OAI.Geometry.HeilbronnTriangle.GcdPairCount`. -/

namespace OAI


namespace Problem355.GcdPairCount

open Finset

lemma sum_dvd_indicator (M d c : ℕ) :
    (∑ s ∈ Ioc 0 M, if d ∣ s then c else 0) = (M / d) * c := by
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]

lemma common_divisor_square_sum (M d : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
      if d ∣ s ∧ d ∣ t then d ^ 2 else 0) = (d * (M / d)) ^ 2 := by
  simp_rw [ite_and]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [sum_dvd_indicator]
  ring

theorem sum_gcd_sq_le_cube (M : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2) ≤ M ^ 3 := by
  have hpoint (s : ℕ) (hs : s ∈ Ioc 0 M) (t : ℕ) (ht : t ∈ Ioc 0 M) :
      (Nat.gcd s t) ^ 2 ≤ ∑ d ∈ Ioc 0 M,
        if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
    have hs' := Finset.mem_Ioc.mp hs
    have hg : Nat.gcd s t ∈ Ioc 0 M := by
      exact Finset.mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left t hs'.1,
        (Nat.gcd_le_left t hs'.1).trans hs'.2⟩
    have h := Finset.single_le_sum
      (f := fun d => if d ∣ s ∧ d ∣ t then d ^ 2 else 0)
      (fun _ _ => Nat.zero_le _) hg
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using h
  calc
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2)
        ≤ ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M,
            if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpoint s hs t ht
    _ = ∑ s ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, (d * (M / d)) ^ 2 := by
      exact Finset.sum_congr rfl fun d hd => common_divisor_square_sum M d
    _ ≤ ∑ d ∈ Ioc 0 M, M ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.mul_div_le M d) 2
    _ = M ^ 3 := by simp [pow_succ, Nat.mul_comm]

end Problem355.GcdPairCount

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.ProportionalPairs`. -/

namespace OAI


open Finset

noncomputable section

namespace Problem355.ProportionalPairs

theorem proportional_parameter (a b x y : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hx : x < a) (hxy : a * y = b * x) :
    ∃ k < Nat.gcd a b,
      x = (a / Nat.gcd a b) * k ∧ y = (b / Nat.gcd a b) * k := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hap : 0 < a / g := by nlinarith
  have hxy' : (a / g) * y = (b / g) * x := by
    apply Nat.mul_left_cancel hg
    simpa only [← mul_assoc, hag, hbg] using hxy
  have hd : a / g ∣ x :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      ⟨y, hxy'.symm⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, hk, ?_⟩
  · nlinarith
  · apply Nat.mul_left_cancel hap
    rw [hxy', hk]
    ring

theorem card_coordinate_pairs_le_gcd (N a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hNa : N ≤ a) :
    ((range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1).card ≤
      Nat.gcd a b := by
  let S := (range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1
  let g := Nat.gcd a b
  let f : ℕ × ℕ → ℕ := fun p => p.1 / (a / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hap : 0 < a / g := by nlinarith
  have hparam (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ k < g, p.1 = (a / g) * k ∧ p.2 = (b / g) * k := by
    have hp' := mem_filter.mp hp
    have hxp := mem_range.mp (mem_product.mp hp'.1).1
    exact proportional_parameter a b p.1 p.2 ha hb (lt_of_lt_of_le hxp hNa) hp'.2
  have hf (p : ℕ × ℕ) (hp : p ∈ S) : f p < g := by
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    simpa only [f, hx, Nat.mul_div_right _ hap] using hk
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    obtain ⟨l, hl, qx, qy⟩ := hparam q hq
    have hkl : k = l := by
      simpa only [f, hx, qx, Nat.mul_div_right _ hap] using hpq
    apply Prod.ext <;> simp_all
  simpa only [card_range] using
    (Finset.card_le_card_of_injOn f (fun p hp => mem_range.mpr (hf p hp)) hinj)

theorem sum_gcd_sq_le_cube_of_subset (M : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Ico 1 (M + 1)) :
    (∑ a ∈ H, ∑ b ∈ H, Nat.gcd a b ^ 2) ≤ M ^ 3 := by
  calc
    _ ≤ ∑ a ∈ H, ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 := by
      exact sum_le_sum fun a _ => sum_le_sum_of_subset hH
    _ ≤ ∑ a ∈ Ico 1 (M + 1), ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 :=
      sum_le_sum_of_subset hH
    _ ≤ M ^ 3 := by
      have heq : Ico 1 (M + 1) = Ioc 0 M := by
        ext a
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [heq]
      exact GcdPairCount.sum_gcd_sq_le_cube M

def coordinatePairs (N a b : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => a * p.2 = b * p.1

def proportionalPairParameters (N : ℕ) : Finset (Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Ico N (2 * N)).sigma fun a =>
    (Ico N (2 * N)).sigma fun b => coordinatePairs N a b ×ˢ coordinatePairs N a b

theorem card_proportionalPairParameters_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairParameters N).card ≤ 8 * N ^ 3 := by
  have hH : Ico N (2 * N) ⊆ Ico 1 (2 * N + 1) := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  calc
    _ = ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N),
        (coordinatePairs N a b).card ^ 2 := by
      simp only [proportionalPairParameters, card_sigma, card_product, pow_two]
    _ ≤ ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N), Nat.gcd a b ^ 2 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply Nat.pow_le_pow_left
      exact card_coordinate_pairs_le_gcd N a b
        (lt_of_lt_of_le hN (mem_Ico.mp ha).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hb).1) (mem_Ico.mp ha).1
    _ ≤ (2 * N) ^ 3 := sum_gcd_sq_le_cube_of_subset (2 * N) _ hH
    _ = 8 * N ^ 3 := by ring

abbrev NatColumn := (ℕ × ℕ) × ℕ

def columnBox (N : ℕ) : Finset NatColumn :=
  (range N ×ˢ range N) ×ˢ Ico N (2 * N)

def Proportional (u v : NatColumn) : Prop :=
  u.2 * v.1.1 = v.2 * u.1.1 ∧ u.2 * v.1.2 = v.2 * u.1.2

instance (u v : NatColumn) : Decidable (Proportional u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

def proportionalPairs (N : ℕ) : Finset (NatColumn × NatColumn) :=
  (columnBox N ×ˢ columnBox N).filter fun p => Proportional p.1 p.2

theorem card_proportionalPairs_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairs N).card ≤ 8 * N ^ 3 := by
  let f : NatColumn × NatColumn → Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p => ⟨p.1.2, p.2.2, (p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)⟩
  have hf : Set.MapsTo f ↑(proportionalPairs N) ↑(proportionalPairParameters N) := by
    intro p hp
    change p ∈ proportionalPairs N at hp
    change f p ∈ proportionalPairParameters N
    have hfilter := Finset.mem_filter.mp hp
    have hpairs := Finset.mem_product.mp hfilter.1
    have hleft := Finset.mem_product.mp hpairs.1
    have hright := Finset.mem_product.mp hpairs.2
    have hleftCoords := Finset.mem_product.mp hleft.1
    have hrightCoords := Finset.mem_product.mp hright.1
    simp only [f, proportionalPairParameters, mem_sigma, mem_product,
      coordinatePairs, mem_filter]
    exact ⟨hleft.2, hright.2,
      ⟨⟨hleftCoords.1, hrightCoords.1⟩, hfilter.2.1⟩,
      ⟨⟨hleftCoords.2, hrightCoords.2⟩, hfilter.2.2⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨px, py⟩, pz⟩, ⟨⟨qx, qy⟩, qz⟩⟩
      ⟨⟨⟨rx, ry⟩, rz⟩, ⟨⟨sx, sy⟩, sz⟩⟩ h
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h ⊢
    tauto
  exact (card_le_card_of_injOn f hf hinj.injOn).trans
    (card_proportionalPairParameters_le N hN)

def project (u : NatColumn) : ℝ × ℝ :=
  ((u.1.1 : ℝ) / u.2, (u.1.2 : ℝ) / u.2)

theorem project_eq_iff_proportional (u v : NatColumn) (hu : 0 < u.2) (hv : 0 < v.2) :
    project u = project v ↔ Proportional u v := by
  have hu' : (u.2 : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [project, Prod.mk.injEq, div_eq_div_iff hu' hv', Proportional]
  constructor
  · rintro ⟨hx, hy⟩
    norm_cast at hx hy
    constructor <;> nlinarith
  · rintro ⟨hx, hy⟩
    constructor
    · exact_mod_cast (show u.1.1 * v.2 = v.1.1 * u.2 by nlinarith)
    · exact_mod_cast (show u.1.2 * v.2 = v.1.2 * u.2 by nlinarith)

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N) :
    ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2).card ≤
      8 * N ^ 3 := by
  classical
  have heq : ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2) =
      proportionalPairs N := by
    ext p
    simp only [mem_filter, proportionalPairs]
    constructor
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mp he⟩
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mpr he⟩
  rw [heq]
  exact card_proportionalPairs_le N hN

theorem card_equal_projection_pairs_le_of_subset (N : ℕ) (hN : 0 < N)
    (U V : Finset NatColumn) (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  exact (card_le_card (filter_subset_filter _ (product_subset_product hU hV))).trans
    (card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset NatColumn)
    (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le_of_subset N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

end Problem355.ProportionalPairs

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.LiftCollisions`. -/
namespace OAI


open Finset

noncomputable section

namespace Problem355.LiftCollisions

abbrev Column := Fin 3 → ℤ

def InBox (N : ℕ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ (N : ℤ) ≤ u 2 ∧ u 2 < 2 * N

def natColumn (u : Column) : ProportionalPairs.NatColumn :=
  (((u 0).toNat, (u 1).toNat), (u 2).toNat)

def intColumn (u : ProportionalPairs.NatColumn) : Column :=
  ![(u.1.1 : ℤ), (u.1.2 : ℤ), (u.2 : ℤ)]

lemma nonneg_of_inBox {N : ℕ} {u : Column} (hu : InBox N u) : ∀ i, 0 ≤ u i := by
  intro i
  fin_cases i <;> dsimp <;> simp only [InBox] at hu <;> omega

lemma intColumn_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    intColumn (natColumn u) = u := by
  funext i
  fin_cases i <;> simp [intColumn, natColumn, Int.toNat_of_nonneg (hu _)]

lemma natColumn_mem_box {N : ℕ} {u : Column} (hu : InBox N u) :
    natColumn u ∈ ProportionalPairs.columnBox N := by
  simp only [natColumn, ProportionalPairs.columnBox, mem_product, mem_range, mem_Ico]
  simp only [InBox] at hu
  omega

def project (u : Column) : ℝ × ℝ :=
  ((u 0 : ℝ) / (u 2 : ℝ), (u 1 : ℝ) / (u 2 : ℝ))

lemma project_intColumn (u : ProportionalPairs.NatColumn) :
    project (intColumn u) = ProportionalPairs.project u := by
  simp [project, intColumn, ProportionalPairs.project]

lemma project_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    ProportionalPairs.project (natColumn u) = project u := by
  rw [← project_intColumn, intColumn_natColumn hu]

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N)
    (U V : Finset Column) (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  let f : Column × Column → ProportionalPairs.NatColumn × ProportionalPairs.NatColumn :=
    fun p => (natColumn p.1, natColumn p.2)
  let T := ((ProportionalPairs.columnBox N ×ˢ ProportionalPairs.columnBox N).filter
    fun p => ProportionalPairs.project p.1 = ProportionalPairs.project p.2)
  let S := ((U ×ˢ V).filter fun p => project p.1 = project p.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro p hp
    change p ∈ S at hp
    change f p ∈ T
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hbu := hU p.1 hu
    have hbv := hV p.2 hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨natColumn_mem_box hbu, natColumn_mem_box hbv⟩,
      by simpa only [f, project_natColumn (nonneg_of_inBox hbu),
        project_natColumn (nonneg_of_inBox hbv)] using he⟩
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    change p ∈ S at hp
    change q ∈ S at hq
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    have h1 := congrArg (fun z => intColumn z.1) hpq
    have h2 := congrArg (fun z => intColumn z.2) hpq
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hU _ hp'.1)),
      intColumn_natColumn (nonneg_of_inBox (hU _ hq'.1))] at h1
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hV _ hp'.2)),
      intColumn_natColumn (nonneg_of_inBox (hV _ hq'.2))] at h2
    exact Prod.ext h1 h2
  exact (card_le_card_of_injOn f hf hi).trans
    (ProportionalPairs.card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset Column)
    (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

end Problem355.LiftCollisions
end
end OAI

namespace Heilbronn.Giraudin.IntegerSampling
noncomputable section

abbrev samplingShift := OAI.Problem355.LiftCollisions.samplingShift

def project {N : ℕ} (x : Box N 3 (samplingShift N)) : ℝ × ℝ :=
  OAI.Problem355.LiftCollisions.project (fun i => (x i).val)

end
end Heilbronn.Giraudin.IntegerSampling

/-! Port of `OAI.Geometry.HeilbronnTriangle.IntegerSamplingPairs`. -/

namespace OAI
open Heilbronn.Giraudin


noncomputable section

open scoped BigOperators

namespace Problem355.IntegerSamplingPairs

open LiftCollisions

def collisionMass {X : Type*} [Fintype X] (col : X → Column)
    (p q : X → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if project (col x) = project (col y) then p x * q y else 0

theorem collisionMass_le {X : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (p q : X → ℝ)
    (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ x, q x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col p q ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  let U := Finset.univ.image col
  let S : Finset (X × X) := Finset.univ.filter
    (fun z => project (col z.1) = project (col z.2))
  let T := (U ×ˢ U).filter (fun z => project z.1 = project z.2)
  let f : X × X → Column × Column := fun z => (col z.1, col z.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, rfl⟩⟩,
      (Finset.mem_filter.mp hz).2⟩
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    exact Prod.ext (hcol (congrArg Prod.fst hab)) (hcol (congrArg Prod.snd hab))
  have hU : ∀ u ∈ U, InBox N u := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbox x
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (S.card : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hf hi).trans
      (card_equal_projection_pairs_le N hNpos U U hU hU)
  have hsum : collisionMass col p q = ∑ z ∈ S, p z.1 * q z.2 := by
    simp only [collisionMass, S, Finset.sum_filter, Fintype.sum_prod_type]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hsum]
  calc
    (∑ z ∈ S, p z.1 * q z.2) ≤
        ∑ _z ∈ S, (1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (hp z.1) (hq z.2) (hq0 z.2) (by positivity)
    _ = (S.card : ℝ) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) := by simp
    _ ≤ (8 * (N : ℝ) ^ 3) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

theorem conditionalColumnMass_le {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B)
    (s L : ℕ) (hs : 0 < s) (x : X) :
    LiftingProbability.conditionalColumnMass f g a V s L x ≤ 1 / (L : ℝ) ^ 3 := by
  classical
  unfold LiftingProbability.conditionalColumnMass
  split_ifs
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    by_cases hL : L = 0
    · simp [hL]
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 3]
  · positivity

theorem mixture_mass_le {I X : Type*} [Fintype I]
    (w : I → ℝ) (p : I → X → ℝ) (C : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hp : ∀ i x, p i x ≤ C) (x : X) :
    (∑ i, w i * p i x) ≤ C := by
  calc
    (∑ i, w i * p i x) ≤ ∑ i, w i * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i x) (hw0 i))
    _ = C := by rw [← Finset.sum_mul, hw, one_mul]

theorem conditional_collisionMass_le {X A B : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (f : X → A) (g : X → B)
    (a₁ a₂ : A) (V₁ V₂ : Finset B) (s₁ s₂ : ℕ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    collisionMass col
      (LiftingProbability.conditionalColumnMass f g a₁ V₁ s₁ L)
      (LiftingProbability.conditionalColumnMass f g a₂ V₂ s₂ L) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · exact LiftingProbability.conditionalColumnMass_nonneg f g a₂ V₂ s₂ L
  · exact conditionalColumnMass_le f g a₁ V₁ s₁ L hs₁
  · exact conditionalColumnMass_le f g a₂ V₂ s₂ L hs₂

theorem mixture_collisionMass_le {X I J : Type*}
    [Fintype X] [Fintype I] [Fintype J]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x))
    (w : I → ℝ) (v : J → ℝ) (p : I → X → ℝ) (q : J → X → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hv0 : ∀ j, 0 ≤ v j)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hq0 : ∀ j x, 0 ≤ q j x)
    (hp : ∀ i x, p i x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ j x, q j x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col (fun x => ∑ i, w i * p i x)
      (fun x => ∑ j, v j * q j x) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · intro x
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv0 j) (hq0 j x))
  · exact mixture_mass_le w p _ hw0 hw hp
  · exact mixture_mass_le v q _ hv0 hv hq

theorem collisionMass_eq_finTwo {X : Type*} [Fintype X]
    (col : X → Column) (p : X → ℝ) :
    collisionMass col p p =
      ∑ x : Fin 2 → X, (∏ i, p (x i)) *
        (if project (col (x 0)) = project (col (x 1)) then 1 else 0) := by
  classical
  symm
  calc
    _ = ∑ z : X × X,
        if project (col z.1) = project (col z.2) then p z.1 * p z.2 else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro x
      simp only [Fin.prod_univ_two]
      change (p (x 0) * p (x 1)) * (if _ then 1 else 0) = _
      split_ifs <;> simp_all
    _ = collisionMass col p p := by
      simp only [collisionMass, Fintype.sum_prod_type]

def boxColumn {N : ℕ} (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    Column := fun i => (x i).val

theorem boxColumn_injective (N : ℕ) :
    Function.Injective (@boxColumn N) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

theorem boxColumn_inBox {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    InBox N (boxColumn x) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < 0 + (N : ℤ) := (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < 0 + (N : ℤ) := (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := (x 2).property
  change 0 ≤ (x 0).val ∧ (x 0).val < N ∧ 0 ≤ (x 1).val ∧ (x 1).val < N ∧
    (N : ℤ) ≤ (x 2).val ∧ (x 2).val < 2 * N
  omega

@[simp] theorem project_boxColumn {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    project (boxColumn x) = IntegerSampling.project x := rfl

theorem columnLaw_collision_le (h q L s₁ s₂ : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (a₁ a₂ : Fin 3 → ZMod h) (V₁ V₂ : Finset (Fin 3 → ZMod q)) :
    (∑ x : IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))), ∑ y,
      if IntegerSampling.project x = IntegerSampling.project y then
        IntegerSampling.columnLaw h q L _ a₁ V₁ s₁ x *
          IntegerSampling.columnLaw h q L _ a₂ V₂ s₂ y else 0) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  have H := conditional_collisionMass_le boxColumn (boxColumn_injective _)
    (L * (h * q)) (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
    boxColumn_inBox (IntegerSampling.residue h) (IntegerSampling.residue q)
    a₁ a₂ V₁ V₂ s₁ s₂ hs₁ hs₂
  simp only [collisionMass, project_boxColumn, IntegerSampling.columnLaw] at H ⊢
  convert H using 1
  congr 1

theorem box_finTwo_collision_le (N Q L : ℕ)
    (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (p : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3) :
    (∑ x : Fin 2 → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N),
      (∏ i, p (x i)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  have H := collisionMass_le boxColumn (boxColumn_injective N)
    N Q L hQ hL hN boxColumn_inBox p p hp0 hp hp
  rw [collisionMass_eq_finTwo] at H
  simp only [project_boxColumn] at H
  convert H using 1
  congr 1

theorem mixture_columnLaw_finTwo_collision_le {I : Type*} [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (a : I → Fin 3 → ZMod h) (V : I → Finset (Fin 3 → ZMod q))
    (s : I → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ x : Fin 2 → IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))),
      (∏ j, ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) (x j)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  let p := fun x : IntegerSampling.Box (L * (h * q)) 3
      (IntegerSampling.samplingShift (L * (h * q))) =>
    ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) x
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a i) (V i) (s i) x))
  have hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3 := by
    apply mixture_mass_le w _ _ hw0 hw
    intro i x
    exact conditionalColumnMass_le _ _ (a i) (V i) (s i) L (hs i) x
  have H := box_finTwo_collision_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) p hp0 hp
  convert H using 1

end Problem355.IntegerSamplingPairs

end

end OAI
#print axioms OAI.Problem355.IntegerSamplingPairs.mixture_columnLaw_finTwo_collision_le


