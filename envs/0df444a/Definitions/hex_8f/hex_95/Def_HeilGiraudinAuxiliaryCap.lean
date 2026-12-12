-- Prove2me | Definitions.hex_8f.hex_95.Def_HeilGiraudinAuxiliaryCap
-- name    : HeilGiraudinAuxiliaryCap
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:38:51.969654+00:00
-- url     : https://prove2.me/theorems/8f958105-7d83-5a02-90a4-6d7ac8d0e2c9
-- title:
--   Heilbronn Giraudin module GiraudinAuxiliaryCap
-- statement:
--   Module `GiraudinAuxiliaryCap` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinAuxiliaryCap.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Mathlib

/-! Cap and allowed shift lemmas, ported from the local OpenAI reference. -/

/-! `OAI.Geometry.HeilbronnTriangle.AuxiliaryCap`. -/

namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F]

def quad (η x y : F) : F := x ^ 2 - η * y ^ 2

theorem quad_eq_zero_iff {η : F} (hη : ¬ IsSquare η) (x y : F) :
    quad η x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      apply hη
      refine ⟨x / y, ?_⟩
      have hxy : x ^ 2 = η * y ^ 2 := sub_eq_zero.mp h
      have heq : η = (x / y) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hy)]
        exact hxy.symm
      simpa [pow_two] using heq
    refine ⟨?_, hy⟩
    simpa [quad, hy] using h
  · rintro ⟨rfl, rfl⟩
    simp [quad]

def graph (η : F) : Set (Fin 3 → F) :=
  {p | p 2 = quad η (p 0) (p 1)}

def linePoint (p q : Fin 3 → F) (t : F) : Fin 3 → F :=
  fun i => p i + t * (q i - p i)

theorem linePoint_mem_graph_iff {η : F} (hη : ¬ IsSquare η)
    {p q : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hpq : p ≠ q) (t : F) :
    linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    have hqdiff : quad η (q 0 - p 0) (q 1 - p 1) ≠ 0 := by
      intro hzero
      obtain ⟨hx, hy⟩ := (quad_eq_zero_iff hη _ _).mp hzero
      have hx' : p 0 = q 0 := (sub_eq_zero.mp hx).symm
      have hy' : p 1 = q 1 := (sub_eq_zero.mp hy).symm
      apply hpq
      funext i
      fin_cases i
      · exact hx'
      · exact hy'
      · exact hp.trans ((congrArg₂ (quad η) hx' hy').trans hq.symm)
    have hprod : t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) = 0 := by
      calc
        t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) =
            quad η (linePoint p q t 0) (linePoint p q t 1) -
              linePoint p q t 2 := by
                change p 2 = quad η (p 0) (p 1) at hp
                change q 2 = quad η (q 0) (q 1) at hq
                dsimp [linePoint]
                rw [hp, hq]
                dsimp [quad]
                ring
        _ = 0 := sub_eq_zero.mpr ht.symm
    rcases (mul_eq_zero.mp hprod).resolve_right hqdiff with h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · simpa [graph, linePoint] using hp
    · simpa [graph, linePoint] using hq

theorem linePoint_eq_lineMap (p q : Fin 3 → F) (t : F) :
    linePoint p q t = AffineMap.lineMap p q t := by
  ext i
  simp [linePoint, AffineMap.lineMap_apply, add_comm]

theorem not_collinear_graph {η : F} (hη : ¬ IsSquare η)
    {p q r : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hr : r ∈ graph η) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F)) := by
  intro hcol
  have hrline := hcol.mem_affineSpan_of_mem_of_ne
    (by simp : p ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : q ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : r ∈ ({p, q, r} : Set (Fin 3 → F))) hpq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrline
  have htgraph : linePoint p q t ∈ graph η := by
    rw [linePoint_eq_lineMap, ht]
    exact hr
  rcases (linePoint_mem_graph_iff hη hp hq hpq t).mp htgraph with ht0 | ht1
  · subst t
    exact hpr (by simpa using ht)
  · subst t
    exact hqr (by simpa using ht)

def graphEquiv (η : F) : (F × F) ≃ graph η where
  toFun xy := ⟨![xy.1, xy.2, quad η xy.1 xy.2], by simp [graph]⟩
  invFun p := (p.val 0, p.val 1)
  left_inv xy := by simp
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact p.property.symm

theorem card_graph [Fintype F] (η : F) :
    Nat.card (graph η) = Fintype.card F ^ 2 := by
  rw [Nat.card_congr (graphEquiv η).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, pow_two]

def IsCap (S : Set (Fin 3 → F)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F))

theorem IsCap.mono {S T : Set (Fin 3 → F)} (hS : IsCap S) (hTS : T ⊆ S) :
    IsCap T := by
  intro p hp q hq r hr hpq hpr hqr
  exact hS p (hTS hp) q (hTS hq) r (hTS hr) hpq hpr hqr

theorem IsCap.image {S : Set (Fin 3 → F)} (hS : IsCap S)
    (f : (Fin 3 → F) →ᵃ[F] (Fin 3 → F)) (hf : Function.Injective f) :
    IsCap (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
  have hcol := hS p hp q hq r hr
    (fun h => hpq (congrArg f h)) (fun h => hpr (congrArg f h))
    (fun h => hqr (congrArg f h))
  have hai := (affineIndependent_iff_not_collinear_set).mpr hcol
  have himage := hai.map' f hf
  apply (affineIndependent_iff_not_collinear_set).mp
  convert himage using 1
  funext i
  fin_cases i <;> rfl

theorem IsCap.translate {S : Set (Fin 3 → F)} (hS : IsCap S) (a : Fin 3 → F) :
    IsCap ((fun p => a + p) '' S) := by
  exact hS.image (AffineEquiv.constVAdd F (Fin 3 → F) a).toAffineMap
    (AffineEquiv.constVAdd F (Fin 3 → F) a).injective

theorem isCap_graph {η : F} (hη : ¬ IsSquare η) : IsCap (graph η) := by
  intro p hp q hq r hr hpq hpr hqr
  exact not_collinear_graph hη hp hq hr hpq hpr hqr

noncomputable def graphFinset [Fintype F] (η : F) : Finset (Fin 3 → F) :=
  (Set.toFinite (graph η)).toFinset

@[simp] theorem mem_graphFinset [Fintype F] (η : F) (p : Fin 3 → F) :
    p ∈ graphFinset η ↔ p ∈ graph η := by
  simp [graphFinset]

@[simp] theorem card_graphFinset [Fintype F] (η : F) :
    (graphFinset η).card = Fintype.card F ^ 2 := by
  rw [graphFinset, ← Set.ncard_eq_toFinset_card]
  exact card_graph η

theorem exists_finset_cap [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ S : Finset (Fin 3 → F), S.card = Fintype.card F ^ 2 ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  refine ⟨graphFinset η, card_graphFinset η, ?_⟩
  simpa [graphFinset] using isCap_graph hη

theorem exists_graph_cap [Finite F] (hF : ringChar F ≠ 2) :
    ∃ η : F, ∀ p ∈ graph η, ∀ q ∈ graph η, p ≠ q →
      ∀ t : F, linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  exact ⟨η, fun _ hp _ hq hpq t => linePoint_mem_graph_iff hη hp hq hpq t⟩

end Problem355.AuxiliaryCap

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.ShortRelations`. -/

namespace OAI


namespace Problem355.ShortRelations

open scoped BigOperators

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {x : ℤ}
    (hx : x ≠ 0) (hbound : |x| < (q : ℤ)) : (x : ZMod q) ≠ 0 := by
  intro hcast
  exact hx (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).1 hcast) hbound)

theorem sum_smul_ne_zero_of_sum_eq_zero
    {ι V : Type*} [Fintype ι] {q : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| < (q : ℤ)) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  intro hrel
  have hsum' : ∑ i, (x i : ZMod q) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ZMod q)) hsum
  have hz : ∀ i, (x i : ZMod q) = 0 := by
    intro i
    exact hp.eq_zero_of_sum_eq_zero hsum' hrel i (Finset.mem_univ i)
  apply hne
  funext i
  exact Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) q).1 (hz i)) (hshort i)

theorem sum_smul_ne_zero_of_bounded_coefficients
    {ι V : Type*} [Fintype ι] {q H : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  apply sum_smul_ne_zero_of_sum_eq_zero hp hsum ?_ hne
  intro i
  exact lt_of_le_of_lt (hshort i) (by exact_mod_cast hHq)

theorem mulVec_ne_zero_of_sum_eq_zero
    {m ι : Type*} [Fintype ι] {q : ℕ}
    {A : Matrix m ι (ZMod q)}
    (hA : AffineIndependent (ZMod q) (fun j => fun i => A i j))
    {x : ι → ℤ} (hsum : ∑ j, x j = 0)
    (hshort : ∀ j, |x j| < (q : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun j => (x j : ZMod q)) ≠ 0 := by
  have h := sum_smul_ne_zero_of_sum_eq_zero hA hsum hshort hne
  convert h using 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Problem355.ShortRelations

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.AllowedShifts`. -/

namespace OAI


noncomputable section

namespace Problem355.Auxiliary

open Finset

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def badShifts (M S : Finset F) : Finset F :=
  M.biUnion fun m => S.image fun x => m⁻¹ * x

def allowedShifts (M S : Finset F) : Finset F :=
  univ \ badShifts M S

omit [Fintype F] in
lemma mem_badShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ badShifts M S ↔ ∃ m ∈ M, m * a ∈ S := by
  simp only [badShifts, mem_biUnion, mem_image]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, by simpa only [mul_inv_cancel_left₀ (hM m hm)] using hx⟩
  · rintro ⟨m, hm, hma⟩
    exact ⟨m, hm, m * a, hma, inv_mul_cancel_left₀ (hM m hm) a⟩

lemma mem_allowedShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ allowedShifts M S ↔ ∀ m ∈ M, m * a ∉ S := by
  simp [allowedShifts, mem_badShifts_iff M S hM a]

omit [Fintype F] in
lemma card_badShifts_le (M S : Finset F) :
    (badShifts M S).card ≤ M.card * S.card := by
  exact card_biUnion_le_card_mul M _ S.card fun _ _ => card_image_le

lemma card_le_allowedShifts_add (M S : Finset F) :
    Fintype.card F ≤ (allowedShifts M S).card + M.card * S.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (badShifts M S))
  rw [card_univ] at h
  calc
    Fintype.card F = (allowedShifts M S).card + (badShifts M S).card := h.symm
    _ ≤ _ := Nat.add_le_add_left (card_badShifts_le M S) _

end FiniteField

def integerWindow (q R : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc (-(R : ℤ)) (R : ℤ)).image fun z : ℤ => (z : ZMod q)

lemma card_integerWindow_le (q R : ℕ) :
    (integerWindow q R).card ≤ 2 * R + 1 := by
  classical
  calc
    (integerWindow q R).card ≤ (Icc (-(R : ℤ)) (R : ℤ)).card := by
      unfold integerWindow
      exact card_image_le
    _ = 2 * R + 1 := by rw [Int.card_Icc]; omega

lemma intCast_mem_integerWindow (q R : ℕ) (z : ℤ)
    (hz : |z| ≤ (R : ℤ)) : (z : ZMod q) ∈ integerWindow q R := by
  classical
  unfold integerWindow
  apply mem_image.mpr
  exact ⟨z, mem_Icc.mpr (abs_le.mp hz), rfl⟩

def positiveMultipliers (q H : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc 1 (3 * H)).image fun m : ℕ => (m : ZMod q)

lemma card_positiveMultipliers_le (q H : ℕ) :
    (positiveMultipliers q H).card ≤ 3 * H := by
  classical
  calc
    (positiveMultipliers q H).card ≤ (Icc 1 (3 * H)).card := by
      unfold positiveMultipliers
      exact card_image_le
    _ = 3 * H := by simp

lemma positiveMultipliers_ne_zero (q H : ℕ) (hq : 3 * H < q) :
    ∀ m ∈ positiveMultipliers q H, m ≠ 0 := by
  classical
  intro m hm
  unfold positiveMultipliers at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  intro hz
  exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hn).1
    (lt_of_le_of_lt (mem_Icc.mp hn).2 hq) ((ZMod.natCast_eq_zero_iff n q).mp hz)

lemma card_allowed_auxiliary_shifts (q H w : ℕ) [Fact q.Prime] :
    q ≤ (allowedShifts (positiveMultipliers q H) (integerWindow q (3 * H * w))).card +
      3 * H * (6 * H * w + 1) := by
  classical
  have h := card_le_allowedShifts_add (positiveMultipliers q H)
    (integerWindow q (3 * H * w))
  rw [ZMod.card] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    (positiveMultipliers q H).card * (integerWindow q (3 * H * w)).card
        ≤ (3 * H) * (2 * (3 * H * w) + 1) :=
      Nat.mul_le_mul (card_positiveMultipliers_le q H)
        (card_integerWindow_le q (3 * H * w))
    _ = _ := by ring

lemma auxiliary_bad_count_lt_half (q H w : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q) :
    2 * (3 * H * (6 * H * w + 1)) < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  have hprod : 0 ≤ H ^ 2 * w := Nat.zero_le _
  nlinarith

lemma auxiliary_multiplier_range (q H : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) : 3 * H < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  nlinarith

lemma auxiliary_allowed_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q < 2 * (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by
  have hc := card_allowed_auxiliary_shifts q H w
  have hb := auxiliary_bad_count_lt_half q H w hH hq hw
  omega

lemma exists_auxiliary_allowed_shift (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉ integerWindow q (3 * H * w) := by
  classical
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hp : 0 < (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hp
  refine ⟨a, ?_⟩
  have ha' := (mem_allowedShifts_iff _ _
    (positiveMultipliers_ne_zero q H (auxiliary_multiplier_range q H hH hq)) a).mp ha
  intro m hm1 hmH
  apply ha'
  unfold positiveMultipliers
  exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmH⟩, rfl⟩

lemma neg_mem_integerWindow {q R : ℕ} {a : ZMod q}
    (ha : a ∈ integerWindow q R) : -a ∈ integerWindow q R := by
  classical
  unfold integerWindow at *
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨-z, ?_, by simp⟩
  apply mem_Icc.mpr
  have hz' := abs_le.mpr (mem_Icc.mp hz)
  exact abs_le.mp (by simpa only [abs_neg] using hz')

lemma int_mul_not_mem_integerWindow (q H R : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q R)
    (m : ℤ) (hm0 : m ≠ 0) (hm : |m| ≤ (3 * H : ℕ)) :
    (m : ZMod q) * a ∉ integerWindow q R := by
  have hn0 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
  have hnH : m.natAbs ≤ 3 * H := by
    have h : (m.natAbs : ℤ) ≤ (3 * H : ℕ) := by
      simpa only [Int.natCast_natAbs] using hm
    exact_mod_cast h
  have hne := ha m.natAbs hn0 hnH
  by_cases hnonneg : 0 ≤ m
  · have heq : (m.natAbs : ZMod q) = (m : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) (Int.natAbs_of_nonneg hnonneg)
      simpa using h
    simpa only [heq] using hne
  · have heq : (m.natAbs : ZMod q) = -(m : ZMod q) := by
      have h : (m.natAbs : ℤ) = -m := by
        rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnonneg)]
      have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
      simpa using h'
    intro hmem
    apply hne
    rw [heq, neg_mul]
    exact neg_mem_integerWindow hmem

lemma abs_sum_three_le (f : Fin 3 → ℤ) (B : ℤ)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 3 * B := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, B := sum_le_sum fun i _ => hf i
    _ = 3 * B := by simp

lemma shifted_scalar_short_relation_ne_zero (q H w : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q (3 * H * w))
    (x v : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0) :
    (∑ i, (x i : ZMod q) * (a + (v i : ZMod q))) ≠ 0 := by
  intro hrel
  have hm : |∑ i, x i| ≤ (3 * H : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_sum_three_le x (H : ℤ) hx
  have hforbid := int_mul_not_mem_integerWindow q H (3 * H * w) a ha
    (∑ i, x i) hsum hm
  have hb : |∑ i, x i * v i| ≤ (3 * H * w : ℕ) := by
    have hb' := abs_sum_three_le (fun i => x i * v i) ((H : ℤ) * w) (by
      intro i
      rw [abs_mul, abs_of_nonneg (hv i).1]
      exact mul_le_mul (hx i) (hv i).2 (hv i).1 (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb'
  have heq : ((∑ i, x i : ℤ) : ZMod q) * a =
      ((-(∑ i, x i * v i) : ℤ) : ZMod q) := by
    push_cast
    rw [eq_neg_iff_add_eq_zero]
    simpa only [sum_mul, mul_add, sum_add_distrib] using hrel
  apply hforbid
  rw [heq]
  apply intCast_mem_integerWindow
  simpa only [abs_neg] using hb

lemma exists_auxiliary_allowed_shift_div (q H : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉
        integerWindow q (3 * H * (q / (1000 * H ^ 2))) := by
  exact exists_auxiliary_allowed_shift q H _ hH hq (Nat.mul_div_le _ _)

lemma shifted_vector_short_relation_ne_zero (q H w : ℕ)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ integerWindow q (3 * H * w))
    (x : Fin 3 → ℤ) (v : Fin 3 → Fin 3 → ℤ)
    (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i 0 ∧ v i 0 ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (∑ i, (x i : ZMod q) • G (a + fun j => (v i j : ZMod q))) ≠ 0 := by
  intro hrel
  have hrel' : (∑ i, (x i : ZMod q) • (a + fun j => (v i j : ZMod q))) = 0 := by
    apply G.injective
    simpa only [map_sum, map_smul, map_zero] using hrel
  have hzero := congrFun hrel' 0
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hzero
  exact shifted_scalar_short_relation_ne_zero q H w (a 0) ha x (fun i => v i 0)
    hx hv hsum hzero

section VectorShifts

variable {F : Type*} [Fintype F] [DecidableEq F]

def vectorShifts (S : Finset F) : Finset (Fin 3 → F) :=
  (S.product (univ.product univ)).image fun p : F × F × F => ![p.1, p.2.1, p.2.2]

lemma mem_vectorShifts_iff (S : Finset F) (a : Fin 3 → F) :
    a ∈ vectorShifts S ↔ a 0 ∈ S := by
  unfold vectorShifts
  constructor
  · rintro h
    obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := mem_image.mp h
    exact (mem_product.mp hxyz).1
  · intro ha
    refine mem_image.mpr ⟨(a 0, a 1, a 2), by simp [ha], ?_⟩
    funext i
    fin_cases i <;> rfl

lemma card_vectorShifts (S : Finset F) :
    (vectorShifts S).card = S.card * Fintype.card F ^ 2 := by
  unfold vectorShifts
  rw [card_image_of_injective]
  · simp [pow_two]
  · intro p r h
    apply Prod.ext
    · simpa using congrFun h (0 : Fin 3)
    · apply Prod.ext
      · simpa using congrFun h (1 : Fin 3)
      · simpa using congrFun h (2 : Fin 3)

end VectorShifts

lemma auxiliary_allowed_vector_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q ^ 3 < 2 * (vectorShifts (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w)))).card := by
  rw [card_vectorShifts, ZMod.card]
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have h := Nat.mul_lt_mul_of_pos_right hc (pow_pos hqpos 2)
  nlinarith

end Problem355.Auxiliary

end

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.TranslateAverage`. -/

namespace OAI


open scoped BigOperators

namespace Problem355.TranslateAverage

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in

theorem image_inter_card (S B : Finset G) (a : G) :
    ((S.image (a + ·)) ∩ B).card = (S.filter (fun x => a + x ∈ B)).card := by
  have hset : (S.image (a + ·)) ∩ B =
      (S.filter (fun x => a + x ∈ B)).image (a + ·) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hB⟩
      exact ⟨y, ⟨hy, hB⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hB⟩
  rw [hset, Finset.card_image_of_injective]
  exact (Equiv.addLeft a).injective

theorem sum_image_inter_card (S B : Finset G) :
    ∑ a : G, ((S.image (a + ·)) ∩ B).card = S.card * B.card := by
  simp_rw [image_inter_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hin : ∀ x : G, (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) = B.card := by
    intro x
    calc
      (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) =
          ∑ a : G, if a ∈ B then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => if a ∈ B then (1 : ℕ) else 0)
      _ = B.card := by simp
  simp_rw [hin]
  simp

theorem exists_large_image_inter (S B : Finset G) :
    ∃ a : G, S.card * B.card ≤ Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
  have hsum : (∑ _a : G, S.card * B.card) ≤
      ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
    calc
      (∑ _a : G, S.card * B.card) = Fintype.card G * (S.card * B.card) := by simp
      _ = Fintype.card G * (∑ a : G, ((S.image (a + ·)) ∩ B).card) := by
        rw [sum_image_inter_card]
      _ ≤ ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
        rw [Finset.mul_sum]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨a, ha⟩

theorem exists_large_image_inter_real (S B : Finset G) :
    ∃ a : G, (S.card : ℝ) * B.card / Fintype.card G ≤
      (((S.image (a + ·)) ∩ B).card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter S B
  refine ⟨a, (div_le_iff₀ ?_).2 ?_⟩
  · exact_mod_cast Fintype.card_pos
  · have h : (S.card : ℝ) * B.card ≤
        (Fintype.card G : ℝ) * ((S.image (a + ·)) ∩ B).card := by
      exact_mod_cast ha
    simpa only [mul_comm] using h

theorem exists_subset_image_inter (S B : Finset G) :
    ∃ (a : G) (T : Finset G), T ⊆ B ∧ T ⊆ S.image (a + ·) ∧
      (S.card : ℝ) * B.card / Fintype.card G ≤ (T.card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter_real S B
  exact ⟨a, (S.image (a + ·)) ∩ B, Finset.inter_subset_right,
    Finset.inter_subset_left, ha⟩

end Problem355.TranslateAverage

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.CapInBox`. -/

namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F] [Fintype F]

theorem exists_cap_subset (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      B.card ≤ Fintype.card F * S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  classical
  obtain ⟨G, hG, hcap⟩ := exists_finset_cap hF
  obtain ⟨a, ha⟩ := TranslateAverage.exists_large_image_inter G B
  refine ⟨G.image (a + ·) ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · rw [hG, Fintype.card_fun, Fintype.card_fin] at ha
    have hmul : Fintype.card F ^ 2 * B.card ≤
        Fintype.card F ^ 2 *
          (Fintype.card F * (G.image (a + ·) ∩ B).card) := by
      simpa [pow_succ, mul_assoc] using ha
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos 2)
  · apply (hcap.translate a).mono
    intro p hp
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp).1
    exact ⟨q, hq, heq⟩

theorem exists_cap_subset_real (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      (B.card : ℝ) / Fintype.card F ≤ S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_subset hF B
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := F))).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : B.card ≤ S.card * Fintype.card F)

noncomputable def residueInterval (q w : ℕ) : Finset (ZMod q) := by
  classical
  exact (Finset.range w).image (fun x : ℕ => (x : ZMod q))

theorem card_residueInterval {q w : ℕ} (hw : w ≤ q) :
    (residueInterval q w).card = w := by
  classical
  calc
    (residueInterval q w).card = (Finset.range w).card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      have hav : a < q := lt_of_lt_of_le (Finset.mem_range.mp ha) hw
      have hbv : b < q := lt_of_lt_of_le (Finset.mem_range.mp hb) hw
      have hv := congrArg ZMod.val hab
      simpa [ZMod.val_natCast_of_lt hav, ZMod.val_natCast_of_lt hbv] using hv
    _ = w := Finset.card_range w

@[simp] theorem mem_residueInterval {q w : ℕ} [NeZero q] (hw : w ≤ q) (x : ZMod q) :
    x ∈ residueInterval q w ↔ x.val < w := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have haw := Finset.mem_range.mp ha
    simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le haw hw)] using haw
  · intro hx
    exact Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr hx, ZMod.natCast_zmod_val x⟩

noncomputable def residueBox (q w : ℕ) : Finset (Fin 3 → ZMod q) :=
  Fintype.piFinset (fun _ => residueInterval q w)

@[simp] theorem card_residueBox {q w : ℕ} (hw : w ≤ q) :
    (residueBox q w).card = w ^ 3 := by
  rw [residueBox, Fintype.card_piFinset_const, card_residueInterval hw]

@[simp] theorem mem_residueBox {q w : ℕ} [NeZero q] (hw : w ≤ q)
    (p : Fin 3 → ZMod q) : p ∈ residueBox q w ↔ ∀ i, (p i).val < w := by
  simp [residueBox, Fintype.mem_piFinset, mem_residueInterval hw]

theorem exists_cap_in_residueBox {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ w ^ 3 ≤ q * S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hq
  obtain ⟨S, hSB, hcard, hcap⟩ := exists_cap_subset hchar (residueBox q w)
  refine ⟨S, ?_, ?_, hcap⟩
  · intro p hp
    exact (mem_residueBox hw p).mp (hSB hp)
  · simpa [card_residueBox hw, ZMod.card] using hcard

theorem exists_cap_in_residueBox_real {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ (w : ℝ) ^ 3 / q ≤ S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_in_residueBox hq hw
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast (Fact.out : q.Prime).pos)).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : w ^ 3 ≤ S.card * q)

end Problem355.AuxiliaryCap

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.AuxiliarySet`. -/

namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

variable {F : Type*} [Field F]

theorem affineIndependent_of_mem_cap
    {S : Set (Fin 3 → F)} (hS : AuxiliaryCap.IsCap S)
    {p : Fin 3 → (Fin 3 → F)} (hp : ∀ i, p i ∈ S)
    (hinj : Function.Injective p) : AffineIndependent F p := by
  have hcol := hS (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have h := affineIndependent_iff_not_collinear_set.mpr hcol
  convert h using 1
  funext i
  fin_cases i <;> rfl

noncomputable def transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : Finset (Fin 3 → F) := by
  classical
  exact S.image (fun v => G (a + v))

@[simp] theorem mem_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    u ∈ transformed S a G ↔ ∃ v ∈ S, G (a + v) = u := by
  classical
  simp [transformed]

@[simp] theorem card_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (transformed S a G).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro v hv w hw heq
  exact add_left_cancel (G.injective heq)

theorem isCap_transformed {S : Finset (Fin 3 → F)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → F)))
    (a : Fin 3 → F) (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → F)) := by
  have h := (hS.translate a).image G.toAffineEquiv.toAffineMap G.injective
  convert h using 1
  ext v
  simp only [Finset.mem_coe, mem_transformed, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a + w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem zero_not_mem_transformed {S : Finset (Fin 3 → F)} {a : Fin 3 → F}
    (ha : ∀ v ∈ S, a + v ≠ 0)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (0 : Fin 3 → F) ∉ transformed S a G := by
  rintro h
  obtain ⟨v, hv, hzero⟩ := (mem_transformed S a G 0).mp h
  exact ha v hv (G.map_eq_zero_iff.mp hzero)

theorem short_sum_zero_relation_excluded
    {q H : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (a : Fin 3 → ZMod q)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  exact ShortRelations.sum_smul_ne_zero_of_bounded_coefficients
    (affineIndependent_of_mem_cap (isCap_transformed hS a G) hp hinj)
    hsum hshort hHq hne

theorem short_nonzero_sum_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i ≠ 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  choose v hv heq using fun i => (mem_transformed S a G (p i)).mp (hp i)
  let z : Fin 3 → Fin 3 → ℤ := fun i j => (v i j).val
  have hz : ∀ i, (fun j => (z i j : ZMod q)) = v i := by
    intro i
    funext j
    simp [z]
  have hb : ∀ i, 0 ≤ z i 0 ∧ z i 0 ≤ (w : ℤ) := by
    intro i
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [z]
      exact_mod_cast (hbox (v i) (hv i)).le
  have h := Auxiliary.shifted_vector_short_relation_ne_zero q H w a ha x z
    hshort hb hsum G
  simpa only [hz, heq] using h

theorem zero_not_mem_of_allowed
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (0 : Fin 3 → ZMod q) ∉ transformed S a G := by
  intro hzero
  have h := short_nonzero_sum_relation_excluded hbox a ha G
    (p := fun _ => 0) (fun _ => hzero) (x := ![1, 0, 0])
    (by norm_num [Fin.sum_univ_succ])
    (by
      intro i
      fin_cases i
      · simpa using (show (1 : ℤ) ≤ H by exact_mod_cast hH)
      · simp
      · simp)
  exact h (by simp)

theorem short_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hshort : ∀ i, |x i| ≤ (H : ℤ))
    (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  by_cases hsum : ∑ i, x i = 0
  · exact short_sum_zero_relation_excluded hS a G hp hinj hsum hshort hHq hne
  · exact short_nonzero_sum_relation_excluded hbox a ha G hp hsum hshort

theorem transformed_properties
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (transformed S a G).card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ transformed S a G ∧
      AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ transformed S a G) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  refine ⟨card_transformed S a G, zero_not_mem_of_allowed hH hbox a ha G,
    isCap_transformed hS a G, ?_⟩
  intro p hp hinj x hx hne
  exact short_relation_excluded hS hbox a ha G hp hinj hx hHq hne

theorem exists_set_excluding_short_relations
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w) :
    ∃ V : Finset (Fin 3 → ZMod q), V.card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := Auxiliary.exists_auxiliary_allowed_shift q H w hH hq hw
  let a : Fin 3 → ZMod q := ![a₀, 0, 0]
  let G := LinearEquiv.refl (ZMod q) (Fin 3 → ZMod q)
  refine ⟨transformed S a G, transformed_properties hH ?_ hS hbox a ?_ G⟩
  · have h := Auxiliary.auxiliary_multiplier_range q H hH hq
    omega
  · simpa only [a, Matrix.cons_val_zero] using ha₀

theorem le_twice_mul_div {q d : ℕ} (hd : 0 < d) (hdq : d ≤ q) :
    q ≤ 2 * d * (q / d) := by
  have hquot : 1 ≤ q / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdq)
  have hrem := Nat.mod_lt q hd
  have hsplit := Nat.mod_add_div q d
  have hprod : d ≤ d * (q / d) := by
    simpa using Nat.mul_le_mul_left d hquot
  nlinarith

theorem exists_large_auxiliary_set
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * V.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  let w := q / (1000 * H ^ 2)
  have hHsq : 1 ≤ H ^ 2 := by nlinarith
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hq2 : q ≠ 2 := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  obtain ⟨V, hcard, hzero, hVcap, hrel⟩ :=
    exists_set_excluding_short_relations hH hq hw hcap (fun v hv => hbox v hv 0)
  refine ⟨V, ?_, hzero, hVcap, hrel⟩
  rw [hcard]
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
  have hmul : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
    calc
      q * q ^ 2 = q ^ 3 := by ring
      _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
      _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
      _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
      _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : q.Prime).pos

theorem exists_large_auxiliary_set_real
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      (q : ℝ) ^ 2 / (2000 ^ 3 * (H : ℝ) ^ 6) ≤ V.card ∧ V.Nonempty ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨V, hsize, hzero, hcap, hrel⟩ := exists_large_auxiliary_set hH hq
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsizeR : (q : ℝ) ^ 2 ≤ (2000 ^ 3 * (H : ℝ) ^ 6) * V.card := by
    exact_mod_cast hsize
  have hVpos : 0 < V.card := by
    by_contra hnot
    have hv : V.card = 0 := by omega
    have hqp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hv, mul_zero] at hsize
    omega
  refine ⟨V, ?_, Finset.card_pos.mp hVpos, hzero, hcap, hrel⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsizeR)

end Problem355.AuxiliarySet

end OAI


