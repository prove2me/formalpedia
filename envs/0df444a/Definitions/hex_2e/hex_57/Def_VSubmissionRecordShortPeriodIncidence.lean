-- Prove2me | Definitions.hex_2e.hex_57.Def_VSubmissionRecordShortPeriodIncidence
-- name    : VSubmissionRecordShortPeriodIncidence
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:16:32.246132+00:00
-- url     : https://prove2.me/theorems/2e57075a-f57f-5d5c-b465-043399959afd
-- title:
--   Van der Waerden module Submission.Record.ShortPeriodIncidence
-- statement:
--   Module `Submission.Record.ShortPeriodIncidence` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_f9.hex_d1.Def_VSubmissionOAICombinatoricsProgressionColoringUniformMesh
import Definitions.hex_f0.hex_58.Def_VSubmissionOAICombinatoricsProgressionColoringComparisonOutputs
import Definitions.hex_da.hex_dd.Def_VSubmissionOAICombinatoricsProgressionColoringHeavyLabelReturn
import Definitions.hex_de.hex_e6.Def_VSubmissionOAICombinatoricsProgressionColoringMeshPartitions
import Definitions.hex_0e.hex_0e.Def_VSubmissionOAICombinatoricsProgressionColoringConstructionModel
import Definitions.hex_b3.hex_70.Def_VSubmissionOAICombinatoricsProgressionColoringGenericAsymptotics
import Definitions.hex_b3.hex_d7.Def_VSubmissionRecordParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Scalar arrangement bound for words anchored at a specified literal uniform cell.
The two-parameter arrangement argument is adapted from OpenAI's `AnchoredPatterns.lean`
and the lifted-endpoint count from `UniformMesh.lean` (Apache-2.0).
-/
namespace OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence

open Set Filter Topology
open scoped BigOperators

noncomputable section
universe uLabel
variable {h : ℕ}

/-- The two genuinely free scalar parameters are anchor position and drift. -/
def scalarDomain (left right width : ℝ) : Set (Fin 2 → ℝ) :=
  {p | left ≤ p 0 ∧ p 0 ≤ right ∧ |p 1| ≤ width}

def scalarValue (c tau : Fin h → ℝ) (p : Fin 2 → ℝ) (z : Fin h) : ℝ :=
  p 0 + tau z + c z * p 1

theorem scalarValue_mem (left right width : ℝ) (c tau : Fin h → ℝ)
    (hc : ∀ z, |c z| ≤ 1) (p : Fin 2 → ℝ)
    (hp : p ∈ scalarDomain left right width) (z : Fin h) :
    scalarValue c tau p z ∈ Icc (left + tau z - width) (right + tau z + width) := by
  have hb : |c z * p 1| ≤ width := by
    calc
      |c z * p 1| = |c z| * |p 1| := abs_mul _ _
      _ ≤ 1 * |p 1| := mul_le_mul_of_nonneg_right (hc z) (abs_nonneg _)
      _ ≤ width := by simpa only [one_mul] using hp.2.2
  have hab := abs_le.mp hb
  change left + tau z - width ≤ p 0 + tau z + c z * p 1 ∧
    p 0 + tau z + c z * p 1 ≤ right + tau z + width
  constructor <;> linarith [hp.1, hp.2.1]

def comparisonForm (c tau b : ℝ) : AffineForm 2 where
  linear := fun j => if j = 0 then 1 else c
  constant := tau - b

theorem comparisonForm_eval (c tau b : ℝ) (p : Fin 2 → ℝ) :
    (comparisonForm c tau b).eval p = p 0 + tau + c * p 1 - b := by
  simp [AffineForm.eval, comparisonForm, Fin.sum_univ_two]
  ring

/-- A scalar word is counted by its actual affine comparisons. The breakpoint
sets are fixed before the two real parameters are selected. -/
theorem scalar_family {K : ℕ} {Label : Type uLabel}
    (c tau : Fin h → ℝ) (domain : Set (Fin 2 → ℝ))
    (output : Fin h → ℝ → Label) (B : Fin h → Finset ℝ)
    (hB : ∀ z, (B z).card ≤ K)
    (hfactor : ∀ p ∈ domain, ∀ q ∈ domain, ∀ z,
      (∀ b ∈ B z,
        ternarySign (scalarValue c tau p z - b) =
          ternarySign (scalarValue c tau q z - b)) →
      output z (scalarValue c tau p z) = output z (scalarValue c tau q z)) :
    ∃ S : Finset (Fin h → Label),
      (∀ w, w ∈ S ↔ ∃ p ∈ domain, (fun z => output z (scalarValue c tau p z)) = w) ∧
      S.card ≤ 16 * (K * h + 1) ^ 6 := by
  classical
  let Index := Σ z : Fin h, {b : ℝ // b ∈ B z}
  let e := Fintype.equivFin Index
  let forms : Fin (Fintype.card Index) → AffineForm 2 := fun j =>
    comparisonForm (c (e.symm j).1) (tau (e.symm j).1) (e.symm j).2.val
  obtain ⟨S, hS, hcard⟩ := finite_outputs_of_comparisons forms domain
    (fun p z => output z (scalarValue c tau p z)) (by
      intro p hp q hq hs
      funext z
      apply hfactor p hp q hq z
      intro b hb
      have hj := congrFun hs (e ⟨z, ⟨b, hb⟩⟩)
      have hforms : forms (e ⟨z, ⟨b, hb⟩⟩) = comparisonForm (c z) (tau z) b := by
        dsimp only [forms]
        rw [e.symm_apply_apply]
      change ternarySign ((forms (e ⟨z, ⟨b, hb⟩⟩)).eval p) =
        ternarySign ((forms (e ⟨z, ⟨b, hb⟩⟩)).eval q) at hj
      rw [hforms, comparisonForm_eval, comparisonForm_eval] at hj
      exact hj)
  have hIndex : Fintype.card Index ≤ K * h := by
    calc
      Fintype.card Index = ∑ z : Fin h, (B z).card := by simp [Index]
      _ ≤ ∑ _z : Fin h, K := Finset.sum_le_sum (fun z _ => hB z)
      _ = K * h := by simp [Nat.mul_comm]
  refine ⟨S, hS, ?_⟩
  exact hcard.trans (Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_left (Nat.add_le_add_right hIndex 1) 6))

theorem card_liftedEndpoints_le (n B : ℕ) (hn : 0 < n) (a b : ℝ)
    (hwidth : b - a ≤ (B : ℝ) / (n : ℝ)) : (UniformMesh.liftedEndpoints n a b).card ≤ B + 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (n : ℝ) * (b - a) ≤ (B : ℝ) := by
    simpa only [mul_comm] using (le_div_iff₀ hp).1 hwidth
  have hr : ((⌊(n : ℝ) * b⌋ + 1 - ⌈(n : ℝ) * a⌉ : ℤ) : ℝ) ≤ (B : ℝ) + 1 := by
    push_cast
    nlinarith [Int.floor_le ((n : ℝ) * b), Int.le_ceil ((n : ℝ) * a)]
  have hi : ⌊(n : ℝ) * b⌋ + 1 - ⌈(n : ℝ) * a⌉ ≤ (B : ℤ) + 1 := by exact_mod_cast hr
  rw [UniformMesh.liftedEndpoints, Int.card_Icc]
  omega

/-- One coordinate with fixed anchor label and rational numerator. Any known
rational rotation `tau` may vary across positions; the comparisons only pay
for the bounded drift about that rotation. `B` is a scaled drift bound. -/
theorem uniform_scalar_family (n B : ℕ) (hn : 0 < n)
    (anchor : Fin n) (c tau : Fin h → ℝ) (hc : ∀ z, |c z| ≤ 1) :
    ∃ S : Finset (Fin h → Fin n),
      (∀ w, w ∈ S ↔ ∃ p ∈ scalarDomain (UniformMesh.left n anchor)
        (UniformMesh.right n anchor) ((B : ℝ) / n),
        (fun z => UniformMesh.label n hn (scalarValue c tau p z)) = w) ∧
      S.card ≤ 16 * ((2 * B + 2) * h + 1) ^ 6 := by
  classical
  let lo := fun z => UniformMesh.left n anchor + tau z - (B : ℝ) / n
  let hi := fun z => UniformMesh.right n anchor + tau z + (B : ℝ) / n
  let cuts := fun z => (UniformMesh.liftedEndpoints n (lo z) (hi z)).image
    (fun j : ℤ => (j : ℝ) / n)
  apply scalar_family c tau _ (fun _ => UniformMesh.label n hn) cuts
  · intro z
    have hwidth : hi z - lo z ≤ ((2 * B + 1 : ℕ) : ℝ) / n := by
      have hw := UniformMesh.width_eq n anchor
      dsimp [hi, lo]
      push_cast
      simp only [div_eq_mul_inv] at hw ⊢
      linarith
    exact Finset.card_image_le.trans (card_liftedEndpoints_le n (2 * B + 1) hn _ _ hwidth)
  · intro p hp q hq z hs
    apply UniformMesh.label_eq_of_signs_eq n hn (lo z) (hi z) _ _
      (scalarValue_mem _ _ _ c tau hc p hp z) (scalarValue_mem _ _ _ c tau hc q hq z)
    intro j hj
    exact hs _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

/-- Fix an anchor index and a normalized rational rotation. The actual
first-coordinate word lies in the two-parameter scalar family. -/
theorem first_coordinate_mem {mesh : AdaptiveMesh} {q D lam n k M j p : ℕ}
    {hn : 0 < n} {a d : CyclicGroup q D}
    {β : (Fin D → Fin n) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh q D lam n k M hn a d β j p)
    (t : Fin D → ℤ)
    (hx : ∀ (m : ℕ) (i : Fin D), ∃ z : ℤ,
      xRep q D (a + m • d) i - xRep q D a i - (m : ℝ) / p *
        ((t i : ℝ) + (xRep q D (a + (j + p) • d) i - xRep q D (a + j • d) i)) = z)
    (anchor : Fin k) (i : Fin D) :
    ∃ P ∈ scalarDomain
        (UniformMesh.left n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)))
        (UniformMesh.right n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)))
        ((2 * M : ℝ) / n),
      ∀ v : Fin k, UniformMesh.label n hn (xRep q D (a + v.val • d) i) =
        UniformMesh.label n hn (scalarValue (fun z : Fin k => ((z.val : ℝ) - anchor.val) / k)
          (fun z => ((z.val : ℝ) - anchor.val) / p * t i) P v) := by
  let u := xRep q D (a + (j + p) • d) i - xRep q D (a + j • d) i
  let P : Fin 2 → ℝ := ![xRep q D (a + anchor.val • d) i, (k : ℝ) * u / p]
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt anchor.isLt)
  have hp : (0 : ℝ) < p := by exact_mod_cast R.gap_pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast R.gap_pos
  have hrate : |u| * (k : ℝ) ≤ 2 * (M : ℝ) * (1 / (n : ℝ)) :=
    (le_div_iff₀ hk).mp (R.x_rate i)
  have hm := UniformMesh.label_mem n hn (xRep q D (a + anchor.val • d) i)
  have hm' : UniformMesh.left n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)) ≤
        xRep q D (a + anchor.val • d) i ∧
      xRep q D (a + anchor.val • d) i <
        UniformMesh.right n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)) := by
    simpa only [UniformMesh.left, UniformMesh.right,
      Int.fract_eq_self.mpr (xRep_mem q D _ i)] using hm
  refine ⟨P, ⟨hm'.1, hm'.2.le, ?_⟩, ?_⟩
  · change |(k : ℝ) * u / p| ≤ (2 * M : ℝ) / n
    rw [abs_div, abs_of_pos hp, abs_mul, abs_of_pos hk]
    calc
      ((k : ℝ) * |u|) / p ≤ (k : ℝ) * |u| := div_le_self (by positivity) hp1
      _ ≤ _ := by simpa only [mul_comm (k : ℝ), div_eq_mul_inv, one_mul] using hrate
  · intro v
    obtain ⟨zv, hzv⟩ := hx v.val i
    obtain ⟨za, hza⟩ := hx anchor.val i
    apply UniformMesh.label_eq_of_integer_difference n hn
    refine ⟨zv - za, ?_⟩
    have hval : scalarValue (fun z : Fin k => ((z.val : ℝ) - anchor.val) / k)
          (fun z => ((z.val : ℝ) - anchor.val) / p * t i) P v =
        xRep q D (a + anchor.val • d) i + ((v.val : ℝ) - anchor.val) / p * ((t i : ℝ) + u) := by
      dsimp [scalarValue, P]
      field_simp [ne_of_gt hp, ne_of_gt hk]
      ring
    rw [hval]
    push_cast
    change xRep q D (a + v.val • d) i - xRep q D a i -
      (v.val : ℝ) / p * ((t i : ℝ) + u) = (zv : ℝ) at hzv
    change xRep q D (a + anchor.val • d) i - xRep q D a i -
      (anchor.val : ℝ) / p * ((t i : ℝ) + u) = (za : ℝ) at hza
    rw [sub_div]
    linear_combination hzv - hza

/-- Anchor normalization for every `Fin k` index, including both endpoints. -/
theorem anchor_coeff_bound {k : ℕ} (j z : Fin k) :
    |((z.val : ℝ) - j.val) / (k : ℝ)| ≤ 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hz : (z.val : ℝ) < k := by exact_mod_cast z.isLt
  have hj : (j.val : ℝ) < k := by exact_mod_cast j.isLt
  rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ (j.val : ℝ) by positivity,
    show (0 : ℝ) ≤ (z.val : ℝ) by positivity]

/-- The anchored comparison budget, independent of the size of the first mesh. -/
def coordinateBudget (mesh : AdaptiveMesh) (B k : ℕ) : ℕ :=
  16 * (((2 * B + 2) * k + 1) + (3 * k ^ 2 * Fintype.card mesh.Label + 1)) ^ 6

/-- A polynomial bound for the anchored coordinate arrangement once both the
range parameter and the adaptive label alphabet are polynomially bounded. -/
theorem coordinateBudget_le_polynomial (mesh : AdaptiveMesh) (B k : ℕ)
    (hk : 3 ≤ k) (hB : B ≤ k ^ 4)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4) :
    coordinateBudget mesh B k ≤ 16 * (5 * k ^ 6) ^ 6 := by
  have hkpos : 0 < k := by omega
  have hk4 : 3 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk 4
  have hk5 : 3 ^ 4 * k ≤ k ^ 5 := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right k hk4
  have hBmul : B * k ≤ k ^ 4 * k := Nat.mul_le_mul_right k hB
  have hfirst : (2 * B + 2) * k + 1 ≤ 3 * k ^ 5 := by
    nlinarith [hBmul, hk5]
  have hlabelmul : Fintype.card mesh.Label * (3 * k ^ 2) ≤ k ^ 4 * (3 * k ^ 2) :=
    Nat.mul_le_mul_right (3 * k ^ 2) hlabel
  have hsecond : 3 * k ^ 2 * Fintype.card mesh.Label + 1 ≤ 4 * k ^ 6 := by
    nlinarith [hlabelmul, Nat.one_le_pow 6 k]
  unfold coordinateBudget
  gcongr
  nlinarith [hfirst, hsecond, Nat.one_le_pow 5 k]

/-- For sufficiently large `k`, the explicit constant in the arrangement
estimate is absorbed into six additional powers of `k`. -/
theorem coordinateBudget_le_pow42 (mesh : AdaptiveMesh) (B k : ℕ)
    (hk : 10 ≤ k) (hB : B ≤ k ^ 4)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4) :
    coordinateBudget mesh B k ≤ k ^ 42 := by
  have hpoly := coordinateBudget_le_polynomial mesh B k (by omega) hB hlabel
  have hk6 : 10 ^ 6 ≤ k ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hconst : 250000 ≤ k ^ 6 := by norm_num at hk6 ⊢; omega
  calc
    coordinateBudget mesh B k ≤ 16 * (5 * k ^ 6) ^ 6 := hpoly
    _ = 250000 * k ^ 36 := by ring
    _ ≤ k ^ 6 * k ^ 36 := Nat.mul_le_mul_right _ hconst
    _ = k ^ 42 := by rw [← pow_add]

/-- For the actual selected adaptive mesh, every polynomially bounded scalar
budget has an eventual `k^42` arrangement bound, uniformly over all admissible
data. This combines the polynomial arrangement estimate with the source's
selected-mesh cardinal bound. -/
theorem eventually_selected_coordinateBudget : ∀ᶠ k : ℕ in atTop,
    ∀ hk : 3 ≤ k, ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
      ∀ B ≤ k ^ 4,
        coordinateBudget (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk) B k ≤
          k ^ 42 := by
  have hlabels := OAI.QuantitativeVanDerWaerden.Scaling.eventually_rpow_log_le
    (C := 28) (eps := 1) (by norm_num : (3 : ℝ) < 4) (by norm_num) (by norm_num)
  filter_upwards [hlabels, eventually_ge_atTop (10 : ℕ)] with k hlabels hk
  intro hk3 s B hB
  have hcardBound : (Fintype.card
      (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk3).Label : ℝ) ≤
      28 * (k : ℝ) ^ 3 * Real.log k :=
    OAI.QuantitativeVanDerWaerden.ConstructionModel.card_second_labels_le s hk3
  have hcardBound' : (Fintype.card
      (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk3).Label : ℝ) ≤
      28 * (k : ℝ) ^ (3 : ℝ) * Real.log k := by
    norm_num [Real.rpow_natCast] at hcardBound ⊢
    exact hcardBound
  have hlabels' : 28 * (k : ℝ) ^ (3 : ℝ) * Real.log k ≤
      (k : ℝ) ^ (4 : ℝ) := by simpa only [one_mul] using hlabels
  have hlabelReal : (Fintype.card
      (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk3).Label : ℝ) ≤
      (k : ℝ) ^ (4 : ℝ) := hcardBound'.trans hlabels'
  have hlabel : Fintype.card
      (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk3).Label ≤ k ^ 4 := by
    exact_mod_cast hlabelReal
  exact coordinateBudget_le_pow42 _ _ _ hk hB hlabel

/-- The outer cutoff used by the pinned construction satisfies the scalar
budget hypothesis of `eventually_selected_coordinateBudget`; consequently its
actual selected mesh has an explicit `k^42` coordinate budget. -/
theorem eventually_outer_cutoff_coordinateBudget : ∀ᶠ k : ℕ in atTop,
    ∀ hk : 3 ≤ k, ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
      coordinateBudget (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
        (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) k ≤ k ^ 42 := by
  have hcut := OAI.QuantitativeVanDerWaerden.Scaling.eventually_rpow_le
    (C := 4) (eps := 1) (by norm_num : (1 / 2 : ℝ) < 4) (by norm_num) (by norm_num)
  filter_upwards [eventually_selected_coordinateBudget, hcut,
    eventually_ge_atTop (10 : ℕ)] with k hselected hcut hk
  intro hk3 s
  have hcutoff := OAI.QuantitativeVanDerWaerden.Parameters.cutoff_upper (by omega : 1 ≤ k)
  have hBreal : ((2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k : ℕ) : ℝ) ≤
      (k : ℝ) ^ 4 := by
    calc
      _ = 2 * (OAI.QuantitativeVanDerWaerden.Parameters.cutoff k : ℝ) := by norm_num
      _ ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by nlinarith [hcutoff]
      _ ≤ (k : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast]
        convert hcut using 1
        norm_num
  have hB : 2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k ≤ k ^ 4 := by
    exact_mod_cast hBreal
  exact hselected hk3 s (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) hB

/-- The selected construction mesh and source outer cutoff satisfy the
third-family incidence margin at the explicit one-ninth parameters. The only
remaining hypotheses are the stated bounds on its period and dimension. -/
theorem eventually_outer_cutoff_third_family_incidence_bound :
    ∀ᶠ k : ℕ in atTop,
      ∀ hk : 3 ≤ k, ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
        ∀ h₀ D : ℕ, 0 < h₀ → h₀ ≤ k ^ 4 →
          (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
          (((h₀ + 1) * h₀ ^ D * k *
            coordinateBudget
              (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
              (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) k ^ (2 * D) : ℕ) : ℝ) ≤
            Real.exp ((OAI.QuantitativeVanDerWaerden.shortRunCodeScale k : ℝ) / 45035996273704960000) := by
  filter_upwards [eventually_outer_cutoff_coordinateBudget,
      OAI.QuantitativeVanDerWaerden.eventually_oneNinth_third_family_incidence_margin]
      with k hcoord hmargin
  intro hk s h₀ D hh₀ hh₀k hD
  have hbudget := hcoord hk s
  have hpow :
      coordinateBudget
        (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
        (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) k ^ (2 * D) ≤
        (k ^ 42) ^ (2 * D) := by
    exact Nat.pow_le_pow_left (hbudget) (2 * D)
  have hprod :
      (h₀ + 1) * h₀ ^ D * k *
        coordinateBudget
          (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
          (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) k ^ (2 * D) ≤
      (h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) := by
    exact Nat.mul_le_mul_left ((h₀ + 1) * h₀ ^ D * k) hpow
  calc
    _ ≤ (((h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) : ℕ) : ℝ) := by
      exact_mod_cast hprod
    _ ≤ Real.exp ((OAI.QuantitativeVanDerWaerden.shortRunCodeScale k : ℝ) / 45035996273704960000) :=
      hmargin h₀ D hh₀ hh₀k hD

/-- For fixed period, numerator and anchor, combine the independent scalar covers.
Only the uniform coordinates require anchoring; the adaptive affine word cover
can safely include all starting points and all slopes. -/
theorem anchored_word_family (mesh : AdaptiveMesh) (n B D k p : ℕ) (hn : 0 < n)
    (anchor : Fin k) (beta : FullLabel D (Fin n) mesh.Label) (t : Fin D → Fin p) :
    ∃ S : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      S.card ≤ coordinateBudget mesh B k ^ (2 * D) ∧
      ∀ (x : Fin D → Fin 2 → ℝ) (a b : Fin D → ℝ),
        (∀ i, x i ∈ scalarDomain (UniformMesh.left n (beta.1 i))
          (UniformMesh.right n (beta.1 i)) ((B : ℝ) / n)) →
        (fun z : Fin k =>
          (fun i => UniformMesh.label n hn (scalarValue
            (fun v : Fin k => ((v.val : ℝ) - anchor.val) / k)
            (fun v : Fin k => ((v.val : ℝ) - anchor.val) / p * (t i).val) (x i) z),
           fun i => (adaptivePartition mesh).word k (a i) (b i) z)) ∈ S := by
  classical
  let c := fun v : Fin k => ((v.val : ℝ) - anchor.val) / k
  let tau := fun i : Fin D => fun v : Fin k => ((v.val : ℝ) - anchor.val) / p * (t i).val
  choose first hfirst hcard using
    (fun i : Fin D => uniform_scalar_family n B hn (beta.1 i) c (tau i) (anchor_coeff_bound anchor))
  obtain ⟨second, hsecond, hscard⟩ := (adaptivePartition mesh).exists_word_family k
  let decode : ((Fin D → Fin k → Fin n) × (Fin D → Fin k → mesh.Label)) →
      (Fin k → FullLabel D (Fin n) mesh.Label) :=
    fun v z => (fun i => v.1 i z, fun i => v.2 i z)
  refine ⟨((coordinateFamily first).product (coordinateFamily fun _ : Fin D => second)).image decode,
    ?_, ?_⟩
  · apply card_decoded_twoSystems_le
    · intro i
      exact (hcard i).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_add_right _ _) 6))
    · intro i
      exact hscard.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_add_left _ _) 6))
  · intro x a b hx
    apply Finset.mem_image.mpr
    refine ⟨(fun i z => UniformMesh.label n hn (scalarValue c (tau i) (x i) z),
      fun i => (adaptivePartition mesh).word k (a i) (b i)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Fintype.mem_piFinset.mpr (fun i => (hfirst i _).mpr ⟨x i, hx i, rfl⟩)
    · exact Fintype.mem_piFinset.mpr (fun i => hsecond (a i) (b i))

/-- Each actual short word through a given full label is counted through one
anchor, one period, and one rational numerator. The incidence bound does not
pay for the number of cells in the uniform mesh. -/
theorem short_words_through (mesh : AdaptiveMesh) (n M D k h₀ : ℕ) (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label) :
    ∃ S : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      S.card ≤ (h₀ + 1) * h₀ ^ D * k * coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      ∀ {q lam j p : ℕ} {a d : CyclicGroup q D} {βheavy : FullLabel D (Fin n) mesh.Label},
        0 < q → p ≤ h₀ →
        IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p →
        (∃ anchor : Fin k, literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β) →
        (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∈ S := by
  classical
  let data := fun p : Fin (h₀ + 1) => (Fin D → Fin p.val) × Fin k
  choose family hcard hmem using
    (fun (p : Fin (h₀ + 1)) (w : data p) =>
      anchored_word_family mesh n (2 * M) D k p.val hn w.2 β w.1)
  let S := Finset.univ.biUnion fun p : Fin (h₀ + 1) =>
    Finset.univ.biUnion fun w : data p => family p w
  refine ⟨S, ?_, ?_⟩
  · have hunif (p : Fin (h₀ + 1)) : (Finset.univ.biUnion fun w : data p => family p w).card ≤
        h₀ ^ D * k * coordinateBudget mesh (2 * M) k ^ (2 * D) := by
      apply (Finset.card_biUnion_le_card_mul Finset.univ (family p) _ (fun w _ => hcard p w)).trans
      simp only [Finset.card_univ, data, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin]
      have hp : p.val ≤ h₀ := by omega
      gcongr
    have hb := Finset.card_biUnion_le_card_mul Finset.univ
      (fun p => Finset.univ.biUnion (family p)) _ (fun p _ => hunif p)
    simpa only [S, Finset.card_univ, Fintype.card_fin, Nat.mul_assoc] using hb
  · intro q lam j p a d βheavy hq hp R hβ
    obtain ⟨anchor, hanchor⟩ := hβ
    obtain ⟨t, ht, _, hx, _⟩ := R.primitive_return_path hq
    let P : Fin (h₀ + 1) := ⟨p, by omega⟩
    let T : Fin D → Fin P.val := fun i => ⟨(t i).toNat, by
      have hnon := (ht i).1
      have he : (((t i).toNat : ℕ) : ℤ) = t i := Int.toNat_of_nonneg hnon
      have hltZ : (((t i).toNat : ℕ) : ℤ) < (p : ℤ) := by rw [he]; exact (ht i).2
      have hlt : (t i).toNat < p := by exact_mod_cast hltZ
      simpa [P] using hlt⟩
    have htR (i : Fin D) : ((T i).val : ℝ) = (t i : ℝ) := by
      have h := Int.toNat_of_nonneg (ht i).1
      change ((t i).toNat : ℝ) = (t i : ℝ)
      exact_mod_cast h
    choose x hxD hxW using (fun i : Fin D => first_coordinate_mem R t hx anchor i)
    have hxD' (i : Fin D) : x i ∈ scalarDomain (UniformMesh.left n (β.1 i))
        (UniformMesh.right n (β.1 i)) (((2 * M : ℕ) : ℝ) / n) := by
      have hb := congrFun (congrArg Prod.fst hanchor) i
      change UniformMesh.label n hn (xRep q D (a + anchor.val • d) i) = β.1 i at hb
      simpa only [hb, Nat.cast_mul, Nat.cast_ofNat] using hxD i
    let A := fun i => yRep q D lam a i + 1 / 2
    let B := fun i => yRep q D lam d i
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨(T, anchor), Finset.mem_univ _, ?_⟩⟩
    have hm := hmem P (T, anchor) x A B hxD'
    convert hm using 1
    funext v
    apply Prod.ext
    · funext i
      change UniformMesh.label n hn (xRep q D (a + v.val • d) i) = _
      simpa only [P, htR] using hxW i v
    · funext i
      change mesh.meshLabel (yRep q D lam (a + v.val • d) i) =
        (adaptivePartition mesh).label (A i + (v.val : ℝ) * B i)
      rw [← adaptivePartition_label]
      obtain ⟨z, hz⟩ := yRep_ap_congr hq lam a d v.val i
      apply (adaptivePartition mesh).label_eq_of_sub_int z
      dsimp [A, B]
      linarith

/-- Index the short events by distinct words, not by their possibly many
progression witnesses. The geometric cover now gives the needed incidence
bound for any such family of actual short-period words. -/
theorem short_word_incidence {I : Type*} [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M D k h₀ : ℕ} {hn : 0 < n}
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label) (hinj : Function.Injective word)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d))
    (β : FullLabel D (Fin n) mesh.Label) :
    (Finset.univ.filter fun i => β ∈ Finset.univ.image (word i)).card ≤
      (h₀ + 1) * h₀ ^ D * k * coordinateBudget mesh (2 * M) k ^ (2 * D) := by
  classical
  obtain ⟨S, hS, hmem⟩ := short_words_through mesh n M D k h₀ hn β
  refine (Finset.card_le_card_of_injOn word ?_ hinj.injOn).trans hS
  intro i hi
  have hβ : β ∈ Finset.univ.image (word i) := (Finset.mem_filter.mp hi).2
  obtain ⟨q, lam, j, p, a, d, βheavy, hq, hp, ⟨R⟩, hw⟩ := hword i
  obtain ⟨anchor, _, hanchor⟩ := Finset.mem_image.mp hβ
  rw [hw] at hanchor ⊢
  exact hmem hq hp R ⟨anchor, hanchor⟩

end
end OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence


