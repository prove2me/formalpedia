-- Prove2me | Definitions.hex_8a.hex_e3.Def_VSubmissionRecordRankedBandCounting
-- name    : VSubmissionRecordRankedBandCounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:50:14.403471+00:00
-- url     : https://prove2.me/theorems/8ae30213-f128-5800-b120-c8bd3e90d98f
-- title:
--   Van der Waerden module Submission.Record.RankedBandCounting
-- statement:
--   Module `Submission.Record.RankedBandCounting` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_17.hex_70.Def_VSubmissionRecordAffineFloorCounting
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open Arrangement

/-- The first floor word uses only the global coordinates. After it is
fixed the residual forms may use all the carry-basis coordinates. Keeping
these dimensions and threshold widths separate prevents a `q^{O(D)}` loss. -/
theorem exists_separated_affineFloorWord_family {m n k B C : ℕ}
    (f : Fin k → AffineForm m)
    (g : (Fin k → ℤ) → Fin k → AffineForm n)
    (A : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (hf : ∀ x ∈ A, ∀ j, |(f j).eval x.1| ≤ (B : ℝ))
    (hg : ∀ x ∈ A, ∀ j,
      |(g (fun i => ⌊(f i).eval x.1⌋) j).eval x.2| ≤ (C : ℝ)) :
    ∃ W : Finset ((Fin k → ℤ) × (Fin k → ℤ)),
      (∀ x ∈ A, ( (fun j => ⌊(f j).eval x.1⌋),
        (fun j => ⌊(g (fun i => ⌊(f i).eval x.1⌋) j).eval x.2⌋)) ∈ W) ∧
      W.card ≤ ((m + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (m + 1))) *
        ((n + 2) ^ 2 * (k * (2 * C) + 1) ^ (2 * (n + 1))) := by
  classical
  let first : (Fin m → ℝ) → (Fin k → ℤ) := fun x j => ⌊(f j).eval x⌋
  let A₁ : Set (Fin m → ℝ) := Prod.fst '' A
  have h₁ : ∀ x ∈ A₁, ∀ j, -(B : ℝ) ≤ (f j).eval x ∧ (f j).eval x ≤ (B : ℝ) := by
    rintro x ⟨z, hz, rfl⟩ j
    exact abs_le.mp (hf z hz j)
  obtain ⟨W₁, hW₁, hc₁⟩ := exists_affineFloorWord_family_signed f A₁ h₁
  let A₂ (w : Fin k → ℤ) : Set (Fin n → ℝ) := {y | ∃ x, (x, y) ∈ A ∧ first x = w}
  have h₂ (w : Fin k → ℤ) : ∀ y ∈ A₂ w, ∀ j,
      -(C : ℝ) ≤ (g w j).eval y ∧ (g w j).eval y ≤ (C : ℝ) := by
    rintro y ⟨x, hxy, rfl⟩ j
    exact abs_le.mp (hg (x, y) hxy j)
  choose W₂ hW₂ hc₂ using fun w => exists_affineFloorWord_family_signed (g w) (A₂ w) (h₂ w)
  refine ⟨W₁.biUnion fun w => (W₂ w).image fun v => (w, v), ?_, ?_⟩
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨first x.1, hW₁ x.1 ⟨x, hx, rfl⟩,
      Finset.mem_image.mpr ⟨_, hW₂ _ x.2 ⟨x.1, by simpa using hx, rfl⟩, rfl⟩⟩
  · exact (Finset.card_biUnion_le_card_mul W₁ (fun w => (W₂ w).image fun v => (w, v)) _
      (fun w _ => Finset.card_image_le.trans (hc₂ w))).trans (Nat.mul_le_mul_right _ hc₁)

/-- When two threshold configurations have the same weak order, the number
of crossed thresholds determines the same initial segment in both. Using
weak rather than strict cutoffs handles equality faces exactly. -/
theorem filter_le_eq_of_same_weak_order_of_card_eq {T : Type*} [DecidableEq T]
    (I : Finset T) (u v : T → ℝ) (a b : ℝ)
    (horder : ∀ i ∈ I, ∀ j ∈ I, u i ≤ u j ↔ v i ≤ v j)
    (hcard : (I.filter fun i => u i ≤ a).card = (I.filter fun i => v i ≤ b).card) :
    (I.filter fun i => u i ≤ a) = (I.filter fun i => v i ≤ b) := by
  suffices h : (I.filter fun i => u i ≤ a) ⊆ (I.filter fun i => v i ≤ b) by
    exact Finset.eq_of_subset_of_card_le h hcard.ge
  intro i hi
  by_contra hni
  have hiI := (Finset.mem_filter.mp hi).1
  have hui := (Finset.mem_filter.mp hi).2
  have hvi : b < v i := lt_of_not_ge (fun h => hni (Finset.mem_filter.mpr ⟨hiI, h⟩))
  have hsub : (I.filter fun j => v j ≤ b) ⊆ (I.filter fun j => u j ≤ a) := by
    intro j hj
    obtain ⟨hjI, hvj⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjI, ((horder j hjI i hiI).mpr (hvj.trans hvi.le)).trans hui⟩
  exact hni ((Finset.eq_of_subset_of_card_le hsub hcard.le).symm ▸ hi)

/-- Within a number's residual band, the only integer tests needed after a
slope-`s` perturbation by a scalar in `[-1,1]` are `1-s, …, s`. -/
theorem floor_eq_of_residual_thresholds {s : ℕ} {x y : ℝ}
    (hx : -(s : ℝ) ≤ x ∧ x < (s : ℝ) + 1)
    (hy : -(s : ℝ) ≤ y ∧ y < (s : ℝ) + 1)
    (h : ∀ l : Fin (2 * s), (l.val : ℝ) + 1 - (s : ℝ) ≤ x ↔
      (l.val : ℝ) + 1 - (s : ℝ) ≤ y) :
    ⌊x⌋ = ⌊y⌋ := by
  have hbounds (z : ℝ) (hz : -(s : ℝ) ≤ z ∧ z < (s : ℝ) + 1) :
      -(s : ℤ) ≤ ⌊z⌋ ∧ ⌊z⌋ ≤ (s : ℤ) := by
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast hz.1)
    · have h' : ⌊z⌋ < (s : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hz.2)
      omega
  have hx' := hbounds x hx
  have hy' := hbounds y hy
  by_contra hne
  let N := max ⌊x⌋ ⌊y⌋
  have hN : -(s : ℤ) < N ∧ N ≤ (s : ℤ) := by
    dsimp [N]
    omega
  let l : Fin (2 * s) := ⟨(N + (s : ℤ) - 1).toNat, by omega⟩
  have hl : (l.val : ℝ) + 1 - (s : ℝ) = (N : ℝ) := by
    have hz : (l.val : ℤ) = N + (s : ℤ) - 1 := by dsimp [l]; omega
    exact_mod_cast (show (l.val : ℤ) + 1 - (s : ℤ) = N by omega)
  have hh := h l
  rw [hl, ← Int.le_floor, ← Int.le_floor] at hh
  dsimp [N] at hh
  omega

/-- One threshold per potentially changing integer level of a band. Zero
slopes have no thresholds, and a short class is not charged for the maximum
slope in other classes. -/
abbrev BandThreshold {k : ℕ} (slope : Fin k → ℕ) := Σ j : Fin k, Fin (2 * slope j)

/-- Counting crossed thresholds independently in each class, after paying
once for the arrangement of shared parameters, bounds the perturbed bands.
The bound is independent of the width of the original integer bands. -/
theorem exists_classPerturbedResidualBand_family {e k h : ℕ}
    (residual : Fin k → AffineForm e) (D : Set (Fin e → ℝ))
    (slope : Fin k → ℕ) (b : Fin k → ℝ) (cls : Fin k → Fin h)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ (slope j : ℝ) ∧ (0 < slope j → 0 < b j))
    (hres : ∀ x ∈ D, ∀ j, 0 ≤ (residual j).eval x ∧ (residual j).eval x < 1) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ x ∈ D, ∀ η : Fin h → ℝ, (∀ a, |η a| ≤ 1) →
        (fun j => ⌊(residual j).eval x + b j * η (cls j)⌋) ∈ W) ∧
      W.card ≤ ((e + 2) ^ 2 * ((Fintype.card (BandThreshold slope)) ^ 2 + 1) ^
        (2 * (e + 1))) *
        ∏ a : Fin h, ((Finset.univ.filter fun i : BandThreshold slope => cls i.1 = a).card + 1) := by
  classical
  let T := BandThreshold slope
  let level : T → ℝ := fun i => (i.2.val : ℝ) + 1 - (slope i.1 : ℝ)
  let cross : T → AffineForm e := fun i =>
    ⟨fun p => -(residual i.1).linear p / b i.1,
     (level i - (residual i.1).constant) / b i.1⟩
  have hslope (i : T) : 0 < b i.1 := by
    have hi := i.2.isLt
    exact (hb i.1).2.2 (by omega)
  have hcross (i : T) (x : Fin e → ℝ) :
      (cross i).eval x = (level i - (residual i.1).eval x) / b i.1 := by
    simp only [cross, AffineForm.eval]
    have hn (p : Fin e) : (-(residual i.1).linear p / b i.1) * x p =
        (-((residual i.1).linear p * x p)) / b i.1 := by ring
    simp only [hn]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  let unpair := (Fintype.equivFin (T × T)).symm
  let comparisons : Fin (Fintype.card (T × T)) → AffineForm e := fun i =>
    (cross (unpair i).1).subForm (cross (unpair i).2)
  let classes : Fin h → Finset T := fun a => Finset.univ.filter fun i => cls i.1 = a
  let crossed (x : Fin e → ℝ) (η : Fin h → ℝ) (a : Fin h) : Finset T :=
    (classes a).filter fun i => (cross i).eval x ≤ η a
  let cnt (x : Fin e → ℝ) (η : Fin h → ℝ) (a : Fin h) : Fin ((classes a).card + 1) :=
    ⟨(crossed x η a).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  let word (x : Fin e → ℝ) (η : Fin h → ℝ) : Fin k → ℤ :=
    fun j => ⌊(residual j).eval x + b j * η (cls j)⌋
  have hword {x y : Fin e → ℝ} {η μ : Fin h → ℝ}
      (hx : x ∈ D) (hy : y ∈ D) (hη : ∀ a, |η a| ≤ 1) (hμ : ∀ a, |μ a| ≤ 1)
      (hs : signVector comparisons x = signVector comparisons y) (hc : cnt x η = cnt y μ) :
      word x η = word y μ := by
    have horder (i j : T) : (cross i).eval x ≤ (cross j).eval x ↔
        (cross i).eval y ≤ (cross j).eval y := by
      have hh := congrFun hs ((Fintype.equivFin (T × T)) (i, j))
      simp only [signVector, comparisons, unpair, Equiv.symm_apply_apply,
        AffineForm.eval_subForm] at hh
      have hlt : 0 < (cross i).eval x - (cross j).eval x ↔
          0 < (cross i).eval y - (cross j).eval y := by
        calc
          _ ↔ ternarySign ((cross i).eval x - (cross j).eval x) = 2 :=
            (ternarySign_eq_two _).symm
          _ ↔ ternarySign ((cross i).eval y - (cross j).eval y) = 2 := by rw [hh]
          _ ↔ _ := ternarySign_eq_two _
      simpa only [sub_pos, not_lt] using not_congr hlt
    have hprefix (a : Fin h) : crossed x η a = crossed y μ a :=
      filter_le_eq_of_same_weak_order_of_card_eq (classes a)
        (fun i => (cross i).eval x) (fun i => (cross i).eval y) (η a) (μ a)
        (fun i _ j _ => horder i j) (congrArg Fin.val (congrFun hc a))
    have hrange (z : Fin e → ℝ) (hz : z ∈ D) (ζ : Fin h → ℝ)
        (hζ : ∀ a, |ζ a| ≤ 1) (j : Fin k) :
        -(slope j : ℝ) ≤ (residual j).eval z + b j * ζ (cls j) ∧
        (residual j).eval z + b j * ζ (cls j) < (slope j : ℝ) + 1 := by
      have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hζ (cls j))).1 (hb j).1
      have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hζ (cls j))).2 (hb j).1
      constructor <;> linarith [hres z hz j, (hb j).2.1]
    funext j
    apply floor_eq_of_residual_thresholds (hrange x hx η hη j) (hrange y hy μ hμ j)
    intro l
    let i : T := ⟨j, l⟩
    have hi : i ∈ classes (cls j) := by simp [i, classes]
    have hm := Finset.ext_iff.mp (hprefix (cls j)) i
    simp only [crossed, Finset.mem_filter, hi, true_and] at hm
    rw [hcross, hcross, div_le_iff₀ (hslope i), div_le_iff₀ (hslope i)] at hm
    simpa only [i, level, sub_le_iff_le_add, mul_comm, add_comm] using hm
  let codes := (realizedSigns comparisons D).product
    (Finset.univ : Finset (∀ a : Fin h, Fin ((classes a).card + 1)))
  let realize (code : (Fin (Fintype.card (T × T)) → Fin 3) ×
      (∀ a : Fin h, Fin ((classes a).card + 1))) (w : Fin k → ℤ) : Prop :=
    ∃ x ∈ D, ∃ η : Fin h → ℝ, (∀ a, |η a| ≤ 1) ∧
      (signVector comparisons x, cnt x η) = code ∧ word x η = w
  let decode := fun code => if hex : ∃ w, realize code w then Classical.choose hex else fun _ => 0
  refine ⟨codes.image decode, ?_, ?_⟩
  · intro x hx η hη
    let code := (signVector comparisons x, cnt x η)
    have hcode : code ∈ codes := Finset.mem_product.mpr
      ⟨(mem_realizedSigns _ _ _).mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
    have hr : ∃ w, realize code w := ⟨word x η, x, hx, η, hη, rfl, rfl⟩
    refine Finset.mem_image.mpr ⟨code, hcode, ?_⟩
    change decode code = word x η
    have hd : realize code (decode code) := by
      dsimp only [decode]
      rw [dif_pos hr]
      exact Classical.choose_spec hr
    obtain ⟨y, hy, μ, hμ, hc, hw⟩ := hd
    rw [← hw]
    exact hword hy hx hμ hη (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  · have hcodes : codes.card = (realizedSigns comparisons D).card *
        ∏ a : Fin h, ((classes a).card + 1) := by
      simp [codes, Fintype.card_pi]
    refine Finset.card_image_le.trans ?_
    rw [hcodes]
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod, pow_two] using card_realizedSigns_le comparisons D

/-- The four-stage band count for one fixed digit descriptor: coarse global
floors, carry-basis residual floors, one global threshold-order arrangement,
and a product of short per-class codes. `m` and `B` are the only parameters
in the coarse-floor factor; the remaining factors can use polynomial-sized
bounds and the full carry-basis dimension `n`. -/
theorem exists_separated_classBand_family {m n k h B C : ℕ}
    (f : Fin k → AffineForm m)
    (g : (Fin k → ℤ) → Fin k → AffineForm n)
    (A : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (slope : Fin k → ℕ) (b : Fin k → ℝ) (cls : Fin k → Fin h)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ (slope j : ℝ) ∧ (0 < slope j → 0 < b j))
    (hf : ∀ x ∈ A, ∀ j, |(f j).eval x.1| ≤ (B : ℝ))
    (hg : ∀ x ∈ A, ∀ j,
      |(g (fun i => ⌊(f i).eval x.1⌋) j).eval x.2| ≤ (C : ℝ)) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ x ∈ A, ∀ η : Fin h → ℝ, (∀ a, |η a| ≤ 1) →
        (fun j => ⌊(f j).eval x.1⌋ +
          ⌊(g (fun i => ⌊(f i).eval x.1⌋) j).eval x.2 +
            b j * η (cls j)⌋) ∈ W) ∧
      W.card ≤ (((m + 2) ^ 2 * (k * (2 * B) + 1) ^ (2 * (m + 1))) *
        ((n + 2) ^ 2 * (k * (2 * C) + 1) ^ (2 * (n + 1)))) *
        (((n + 2) ^ 2 * ((Fintype.card (BandThreshold slope)) ^ 2 + 1) ^
          (2 * (n + 1))) *
          ∏ a : Fin h, ((Finset.univ.filter fun i : BandThreshold slope => cls i.1 = a).card + 1)) := by
  classical
  obtain ⟨P, hP, hPcard⟩ := exists_separated_affineFloorWord_family f g A hf hg
  let first : (Fin m → ℝ) → Fin k → ℤ := fun x j => ⌊(f j).eval x⌋
  let second (a : Fin k → ℤ) : (Fin n → ℝ) → Fin k → ℤ := fun y j => ⌊(g a j).eval y⌋
  let domain (p : (Fin k → ℤ) × (Fin k → ℤ)) : Set (Fin n → ℝ) :=
    {y | ∃ x, (x, y) ∈ A ∧ (first x, second (first x) y) = p}
  let residual (p : (Fin k → ℤ) × (Fin k → ℤ)) (j : Fin k) :=
    (g p.1 j).shiftBy (-(p.2 j : ℝ))
  have hres (p : (Fin k → ℤ) × (Fin k → ℤ)) :
      ∀ y ∈ domain p, ∀ j, 0 ≤ (residual p j).eval y ∧ (residual p j).eval y < 1 := by
    rintro y ⟨x, _, rfl⟩ j
    simp only [residual, AffineForm.eval_shiftBy, second]
    constructor <;> linarith [Int.floor_le ((g (first x) j).eval y),
      Int.lt_floor_add_one ((g (first x) j).eval y)]
  choose V hV hVcard using fun p =>
    exists_classPerturbedResidualBand_family (residual p) (domain p) slope b cls hb (hres p)
  let addBack (p : (Fin k → ℤ) × (Fin k → ℤ)) (w : Fin k → ℤ) : Fin k → ℤ :=
    fun j => p.1 j + (w j + p.2 j)
  refine ⟨P.biUnion fun p => (V p).image (addBack p), ?_, ?_⟩
  · intro x hx η hη
    let p := (first x.1, second (first x.1) x.2)
    have hp : p ∈ P := hP x hx
    have hdom : x.2 ∈ domain p := ⟨x.1, by simpa using hx, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨_, hV p x.2 hdom η hη, ?_⟩⟩
    funext j
    simp only [addBack, residual, AffineForm.eval_shiftBy, p, first]
    congr 1
    rw [← Int.floor_add_intCast]
    congr 1
    ring
  · exact (Finset.card_biUnion_le_card_mul P (fun p => (V p).image (addBack p)) _
      (fun p _ => Finset.card_image_le.trans (hVcard p))).trans (Nat.mul_le_mul_right _ hPcard)

/-- In residue classes, the threshold-order arrangement is polynomial in
`k`, and the independent choice product costs at most `256^k`. No rank or
modulus factor is lost in the class-by-class choices. -/
theorem residueBandThreshold_budgets {k h : ℕ} (hh : h ≤ k)
    (slope : Fin k → ℕ) (cls : Fin k → Fin h)
    (hcls : ∀ j, (cls j).val = j.val % h)
    (hs : ∀ j, slope j ≤ 2 * (k / h + 1) + 5) :
    Fintype.card (BandThreshold slope) ≤ 2 * k * (2 * (k + 1) + 5) ∧
    (∏ a : Fin h, ((Finset.univ.filter fun i : BandThreshold slope => cls i.1 = a).card + 1)) ≤
      256 ^ k := by
  classical
  let K := 2 * (k / h + 1) + 5
  constructor
  · rw [Fintype.card_sigma]
    calc
      (∑ j : Fin k, Fintype.card (Fin (2 * slope j))) ≤ ∑ _j : Fin k, 2 * K := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Fintype.card_fin] using Nat.mul_le_mul_left 2 (hs j)
      _ ≤ 2 * k * (2 * (k + 1) + 5) := by
        have hK : K ≤ 2 * (k + 1) + 5 := by dsimp [K]; have := Nat.div_le_self k h; omega
        simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left (2 * k) hK
  · refine (Finset.prod_le_prod (g := fun a : Fin h =>
      2 * (Finset.univ.filter fun j : Fin k => j.val % h = a.val).card * K + 1) ?_ ?_).trans ?_
    · intro a _
      positivity
    · intro a _
      let J : Finset (Fin k) := Finset.univ.filter fun j => j.val % h = a.val
      have hEq : (Finset.univ.filter fun i : BandThreshold slope => cls i.1 = a) =
          J.sigma (fun j => (Finset.univ : Finset (Fin (2 * slope j)))) := by
        ext ⟨j, l⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, and_true, J]
        exact ⟨fun hj => by rw [← hcls j, hj], fun hj => Fin.ext ((hcls j).trans hj)⟩
      rw [hEq, Finset.card_sigma]
      apply Nat.add_le_add_right
      calc
        _ ≤ ∑ _j ∈ J, 2 * K := by
          apply Finset.sum_le_sum
          intro j _
          simpa only [Finset.card_univ, Fintype.card_fin] using Nat.mul_le_mul_left 2 (hs j)
        _ = _ := by simp [J, mul_assoc, mul_left_comm, mul_comm]
    · exact product_residue_occupancy_choice_factors_le hh Finset.univ

/-- Joining disjoint affine coordinate blocks adds their evaluations. -/
def AffineForm.joinBlocks {m r : ℕ} (f : AffineForm m) (g : AffineForm r) :
    AffineForm (m + r) :=
  ⟨Fin.append f.linear g.linear, f.constant + g.constant⟩

theorem AffineForm.eval_joinBlocks {m r : ℕ} (f : AffineForm m) (g : AffineForm r)
    (x : Fin m → ℝ) (y : Fin r → ℝ) :
    (f.joinBlocks g).eval (Fin.append x y) = f.eval x + g.eval y := by
  simp [AffineForm.joinBlocks, AffineForm.eval, Fin.sum_univ_add]
  ring

/-- Short notation for the entropy cost of a fixed digit-projection cell. -/
def fixedCellBandBudget (k r B C : ℕ) : ℕ :=
  (25 * (k * (2 * B) + 1) ^ 8) *
  ((3 + r + 2) ^ 2 * (k * (2 * (C + 1)) + 1) ^ (2 * (3 + r + 1))) *
  (((3 + r + 2) ^ 2 * ((2 * k * (2 * (k + 1) + 5)) ^ 2 + 1) ^
    (2 * (3 + r + 1))) * 512 ^ k)

/-- Fixed-descriptor certificate bound after the integer digit projections
are known. The box word and integer offsets are fixed. The global forms
use three parameters and the digit tails use `r` carry-basis parameters.
Arbitrary subcollections of indices are covered, so no choices of the
opposite-color positions need to be encoded individually. -/
theorem exists_fixedCell_literalKeyset_family {Box : Type*} [DecidableEq Box]
    {k h r B C : ℕ} (hh : h ≤ k)
    (box : Fin k → Box) (offset : Fin k → ℤ)
    (global : Fin k → AffineForm 3) (tail : Fin k → AffineForm r)
    (A : Set ((Fin 3 → ℝ) × (Fin r → ℝ)))
    (b : Fin k → ℝ) (cls : Fin k → Fin h)
    (hcls : ∀ j, (cls j).val = j.val % h)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ ((2 * (k / h + 1) + 5 : ℕ) : ℝ))
    (hglobal : ∀ x ∈ A, ∀ j, |(global j).eval x.1| ≤ (B : ℝ))
    (htail : ∀ x ∈ A, ∀ j, |(tail j).eval x.2| ≤ (C : ℝ)) :
    ∃ W : Finset (Finset (Box × ℤ)),
      (∀ x ∈ A, ∀ η : Fin h → ℝ, (∀ a, |η a| ≤ 1) → ∀ S : Finset (Fin k),
        S.image (fun j => (box j, offset j + ⌊(global j).eval x.1 +
          (tail j).eval x.2 + b j * η (cls j)⌋)) ∈ W) ∧
      W.card ≤ fixedCellBandBudget k r B C := by
  classical
  let D := (fun x : (Fin 3 → ℝ) × (Fin r → ℝ) => (x.1, Fin.append x.1 x.2)) '' A
  let residual : (Fin k → ℤ) → Fin k → AffineForm (3 + r) := fun w j =>
    ((global j).joinBlocks (tail j)).shiftBy (-(w j : ℝ))
  have hg : ∀ x ∈ D, ∀ j, |(global j).eval x.1| ≤ (B : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩ j
    exact hglobal x hx j
  have ht : ∀ x ∈ D, ∀ j,
      |(residual (fun i => ⌊(global i).eval x.1⌋) j).eval x.2| ≤ ((C + 1 : ℕ) : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩ j
    simp only [residual, AffineForm.eval_shiftBy, AffineForm.eval_joinBlocks]
    have hZ := Int.floor_le ((global j).eval x.1)
    have hZ' := Int.lt_floor_add_one ((global j).eval x.1)
    have hT := abs_le.mp (htail x hx j)
    apply abs_le.mpr
    push_cast
    constructor <;> linarith
  let slope : Fin k → ℕ := fun j => ⌈b j⌉₊
  have hs (j : Fin k) : slope j ≤ 2 * (k / h + 1) + 5 := Nat.ceil_le.mpr (hb j).2
  have hcap (j : Fin k) : 0 ≤ b j ∧ b j ≤ (slope j : ℝ) ∧ (0 < slope j → 0 < b j) :=
    ⟨(hb j).1, Nat.le_ceil _, Nat.ceil_pos.mp⟩
  obtain ⟨V, hV, hVcard⟩ :=
    exists_separated_classBand_family global residual D slope b cls hcap hg ht
  let W := (V.product (Finset.univ : Finset (Finset (Fin k)))).image
    fun (v, S) => S.image fun j => (box j, offset j + v j)
  refine ⟨W, ?_, ?_⟩
  · intro x hx η hη S
    have hD : (x.1, Fin.append x.1 x.2) ∈ D := ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨(_, S), Finset.mem_product.mpr
      ⟨hV (x.1, Fin.append x.1 x.2) hD η hη, Finset.mem_univ _⟩, ?_⟩
    apply congrArg (fun word : Fin k → ℤ => S.image fun j => (box j, offset j + word j))
    funext j
    simp only [residual, AffineForm.eval_shiftBy, AffineForm.eval_joinBlocks]
    rw [add_comm (⌊(global j).eval x.1⌋ : ℤ), ← Int.floor_add_intCast]
    congr 1
    ring
  · obtain ⟨hN, hprod⟩ := residueBandThreshold_budgets hh slope cls hcls hs
    have hc : (Fintype.card (BandThreshold slope)) ^ 2 + 1 ≤
        (2 * k * (2 * (k + 1) + 5)) ^ 2 + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hN 2) 1
    have hV' := hVcard.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)) hprod))
    have hW : W.card ≤ V.card * 2 ^ k := by
      simpa [W, Fintype.card_finset] using (Finset.card_image_le (s :=
        V.product (Finset.univ : Finset (Finset (Fin k)))) (f :=
        fun (v, S) => S.image fun j => (box j, offset j + v j)))
    apply hW.trans
    calc
      V.card * 2 ^ k ≤ _ := Nat.mul_le_mul_right _ hV'
      _ = fixedCellBandBudget k r B C := by
        unfold fixedCellBandBudget
        rw [show (512 : ℕ) ^ k = 256 ^ k * 2 ^ k by rw [← mul_pow]; rfl]
        norm_num [mul_assoc]

/-- Count any finite family of literal keysets covered by the fixed-cell
parameter model.  This adapter separates the geometric application (showing
that each actual keyset has such parameters) from the finite arrangement
count and preserves the bound without an injectivity assumption on witnesses. -/
theorem card_fixedCell_literalKeyset_family_le
    {Box : Type*} [DecidableEq Box]
    {k h r B C : ℕ} (hh : h ≤ k)
    (box : Fin k → Box) (offset : Fin k → ℤ)
    (global : Fin k → AffineForm 3) (tail : Fin k → AffineForm r)
    (A : Set ((Fin 3 → ℝ) × (Fin r → ℝ)))
    (b : Fin k → ℝ) (cls : Fin k → Fin h)
    (hcls : ∀ j, (cls j).val = j.val % h)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ ((2 * (k / h + 1) + 5 : ℕ) : ℝ))
    (hglobal : ∀ x ∈ A, ∀ j, |(global j).eval x.1| ≤ (B : ℝ))
    (htail : ∀ x ∈ A, ∀ j, |(tail j).eval x.2| ≤ (C : ℝ))
    (P : Finset (Finset (Box × ℤ)))
    (hcover : ∀ K ∈ P, ∃ x ∈ A, ∃ η : Fin h → ℝ,
      (∀ a, |η a| ≤ 1) ∧ ∃ S : Finset (Fin k),
        K = S.image (fun j =>
          (box j, offset j + ⌊(global j).eval x.1 +
            (tail j).eval x.2 + b j * η (cls j)⌋))) :
    P.card ≤ fixedCellBandBudget k r B C := by
  obtain ⟨W, hW, hWcard⟩ := exists_fixedCell_literalKeyset_family
    hh box offset global tail A b cls hcls hb hglobal htail
  have hsubset : P ⊆ W := by
    intro K hK
    obtain ⟨x, hx, η, hη, S, rfl⟩ := hcover K hK
    exact hW x hx η hη S
  exact (Finset.card_le_card hsubset).trans hWcard

end OAI.QuantitativeVanDerWaerden


