-- Prove2me | solution 1 for ProdMomentConc.negAssoc_subset_indicators
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:54:10.543+00:00
-- url     : https://prove2.me/submissions/0ff0b9b4-e190-4e71-91c8-b1297bcedd14

import Mathlib
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_46.hex_fa.Def_ProdMomentConc_IsNegAssoc


open MeasureTheory ProbabilityTheory

section -- SampleAnalytic


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Sampling

theorem opposite_weighted (T : Finset ℕ) (w a b : ℕ → ℝ) (hw : ∀ t ∈ T, 0 ≤ w t)
    (ha : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → a i ≤ a j)
    (hb : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → b j ≤ b i) :
    (∑ i ∈ T, w i) * (∑ i ∈ T, w i * (a i * b i)) ≤
      (∑ i ∈ T, w i * a i) * (∑ i ∈ T, w i * b i) := by
  let W := ∑ j ∈ T, w j
  let A := ∑ j ∈ T, w j * a j
  let B := ∑ j ∈ T, w j * b j
  let AB := ∑ j ∈ T, w j * (a j * b j)
  let term (i j : ℕ) := w i * w j * ((a j - a i) * (b i - b j))
  have hnonneg : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, term i j := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (ha i hi j hj h)) (sub_nonneg.mpr (hb i hi j hj h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (ha j hj i hi h)) (sub_nonpos.mpr (hb j hj i hi h))
  have hi (i : ℕ) : (∑ j ∈ T, term i j) =
      (w i * b i) * A + (w i * a i) * B - w i * AB - (w i * (a i * b i)) * W := by
    calc
      _ = ∑ j ∈ T, ((w i * b i) * (w j * a j) + (w i * a i) * (w j * b j) -
          w i * (w j * (a j * b j)) - (w i * (a i * b i)) * w j) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [term]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, W, A, B, AB]
  simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hnonneg
  change 0 ≤ B*A + A*B - W*AB - AB*W at hnonneg
  change W*AB ≤ A*B
  nlinarith only [hnonneg]

theorem integral_kSubset_eq (n k : ℕ) (f : Finset (Fin n) → ℝ) :
    (∫ S, f S ∂(kSubsetLaw n k)) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S) /
        (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℝ) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  have hA : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext x
    simp [A, Finset.mem_powersetCard]
  have hf : IntegrableOn f (A : Set (Finset (Fin n))) Measure.count := Integrable.of_finite.integrableOn
  change (∫ S, f S ∂(kSubsetLaw n k)) = (∑ S ∈ A, f S) / (A.card : ℝ)
  rw [kSubsetLaw, hA, uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset A hf]
  simp [Measure.count_apply_finset, ENNReal.toReal_inv, count_real_singleton, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem indicator_mono {n : ℕ} (I : Finset (Fin n)) :
    Monotone (fun S : Finset (Fin n) => (fun i : I =>
      if (i : Fin n) ∈ S then (1:ℝ) else 0)) := by
  intro S T h i
  by_cases hS : (i : Fin n) ∈ S
  · have hT := h hS
    simp [hS, hT]
  · by_cases hT : (i : Fin n) ∈ T <;> simp [hS, hT]

#print axioms opposite_weighted
#print axioms integral_kSubset_eq
end ProdMomentConc.Sampling

end

section -- SliceMean


namespace ProdMomentConc.Sampling

open scoped BigOperators

variable {α : Type*}

/-- The mean of a real-valued function over the size-`k` subsets of a finite set. -/
noncomputable def sliceMean (U : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard k, f S) / ((U.powersetCard k).card : ℝ)

/-- A uniform subset of size `l` has at least the mean of a uniform subset of size
`k ≤ l` for any increasing function. The incidence relation between the two
slices has constant degree on each side. -/
theorem sliceMean_mono (U : Finset α) (f : Finset α → ℝ) (hf : Monotone f)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ U.card) :
    sliceMean U k f ≤ sliceMean U l f := by
  classical
  let A := U.powersetCard k
  let B := U.powersetCard l
  let c := (U.card - k).choose (l - k)
  let d := l.choose k
  have hA : 0 < (A.card : ℝ) := by
    exact_mod_cast (show 0 < A.card by
      simpa only [A, Finset.card_powersetCard] using Nat.choose_pos (hkl.trans hl))
  have hB : 0 < (B.card : ℝ) := by
    exact_mod_cast (show 0 < B.card by
      simpa only [B, Finset.card_powersetCard] using Nat.choose_pos hl)
  have hc : 0 < (c : ℝ) := by
    exact_mod_cast (show 0 < c from Nat.choose_pos (Nat.sub_le_sub_right hl k))
  have hdegrees : (B.card : ℝ) * (d : ℝ) = (A.card : ℝ) * (c : ℝ) := by
    exact_mod_cast (show B.card * d = A.card * c by
      simpa only [A, B, c, d, Finset.card_powersetCard] using
        (Nat.choose_mul (n := U.card) hkl))
  have hsup (S : Finset α) (hS : S ∈ A) : (B.filter (S ⊆ ·)).card = c := by
    obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hS
    simpa only [B, c, hSk] using
      Finset.card_filter_powersetCard_subset S U l hSU (hSk ▸ hkl)
  have hsub (T : Finset α) (hT : T ∈ B) : (A.filter (· ⊆ T)).card = d := by
    obtain ⟨hTU, hTl⟩ := Finset.mem_powersetCard.mp hT
    have hfilter : A.filter (· ⊆ T) = T.powersetCard k := by
      ext S
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hSk⟩, hST⟩ => ⟨hST, hSk⟩,
        fun ⟨hST, hSk⟩ => ⟨⟨hST.trans hTU, hSk⟩, hST⟩⟩
    simp only [hfilter, Finset.card_powersetCard, hTl, d]
  have hweighted : (c : ℝ) * (∑ S ∈ A, f S) ≤ (d : ℝ) * (∑ T ∈ B, f T) := by
    calc
      (c : ℝ) * (∑ S ∈ A, f S) = ∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f S else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsup S hS]
      _ ≤ ∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f T else 0 := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
        split_ifs with hST
        · exact hf hST
        · rfl
      _ = ∑ T ∈ B, ∑ S ∈ A, if S ⊆ T then f T else 0 := Finset.sum_comm
      _ = (d : ℝ) * (∑ T ∈ B, f T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsub T hT]
  change (∑ S ∈ A, f S) / (A.card : ℝ) ≤ (∑ T ∈ B, f T) / (B.card : ℝ)
  apply (div_le_div_iff₀ hA hB).mpr
  apply (mul_le_mul_iff_of_pos_left hc).mp
  calc
    (c : ℝ) * ((∑ S ∈ A, f S) * (B.card : ℝ)) =
        ((c : ℝ) * (∑ S ∈ A, f S)) * (B.card : ℝ) := by ring
    _ ≤ ((d : ℝ) * (∑ T ∈ B, f T)) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hweighted hB.le
    _ = (∑ T ∈ B, f T) * ((B.card : ℝ) * (d : ℝ)) := by ring
    _ = (c : ℝ) * ((∑ T ∈ B, f T) * (A.card : ℝ)) := by rw [hdegrees]; ring

#print axioms sliceMean_mono

end ProdMomentConc.Sampling

end

section -- SliceFactor


open scoped BigOperators

namespace ProdMomentConc.Sampling

open Finset

variable {α : Type*} [DecidableEq α]

private theorem split_union_inter {U I A B : Finset α}
    (hA : A ⊆ I) (hB : B ⊆ U \ I) : (A ∪ B) ∩ I = A := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hxA | hxB, hxI⟩
    · exact hxA
    · exact ((mem_sdiff.mp (hB hxB)).2 hxI).elim
  · intro hxA
    exact ⟨Or.inl hxA, hA hxA⟩

private theorem split_union_sdiff {U I A B : Finset α}
    (hA : A ⊆ I) (hB : B ⊆ U \ I) : (A ∪ B) \ I = B := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hxA | hxB, hxI⟩
    · exact (hxI (hA hxA)).elim
    · exact hxB
  · intro hxB
    exact ⟨Or.inr hxB, (mem_sdiff.mp (hB hxB)).2⟩

theorem split_sum (U I : Finset α) (hI : I ⊆ U) (k : ℕ) (f g : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
      ∑ t ∈ (Finset.range (k + 1)).filter (fun t => t ≤ I.card ∧ k - t ≤ (U \ I).card),
        (∑ A ∈ I.powersetCard t, f A) * (∑ B ∈ (U \ I).powersetCard (k - t), g B) := by
  let sizes := (Finset.range (k + 1)).filter (fun t => t ≤ I.card ∧ k - t ≤ (U \ I).card)
  have inside_subset (S : Finset α) : S ∩ I ⊆ I := inter_subset_right
  have outside_subset {S : Finset α} (hS : S ⊆ U) : S \ I ⊆ U \ I := by
    intro x hx
    obtain ⟨hxS, hxI⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hS hxS, hxI⟩
  have split_card {S : Finset α} (hS : S ∈ U.powersetCard k) :
      (S ∩ I).card + (S \ I).card = k :=
    (card_inter_add_card_sdiff S I).trans (mem_powersetCard.mp hS).2
  have maps_to_sizes : ∀ S ∈ U.powersetCard k, (S ∩ I).card ∈ sizes := by
    intro S hS
    have hcard := split_card hS
    have hins := card_le_card (inside_subset S)
    have hout := card_le_card (outside_subset (mem_powersetCard.mp hS).1)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hins, by omega⟩
  calc
    (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
        ∑ t ∈ sizes, ∑ S ∈ (U.powersetCard k).filter (fun S => (S ∩ I).card = t),
          f (S ∩ I) * g (S \ I) :=
      (sum_fiberwise_of_maps_to maps_to_sizes (fun S => f (S ∩ I) * g (S \ I))).symm
    _ = _ := by
      refine sum_congr rfl ?_
      intro t ht
      have htk : t ≤ k := by
        have ht' := mem_range.mp (mem_filter.mp ht).1
        omega
      rw [sum_mul_sum, ← sum_product']
      refine sum_nbij' (fun S => (S ∩ I, S \ I)) (fun P => P.1 ∪ P.2)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSk, hSt⟩ := mem_filter.mp hS
        have hcard := split_card hSk
        exact mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨inside_subset S, hSt⟩,
           mem_powersetCard.mpr ⟨outside_subset (mem_powersetCard.mp hSk).1, by
             change (S \ I).card = k - t
             omega⟩⟩
      · intro P hP
        obtain ⟨⟨hA, hAt⟩, ⟨hB, hBt⟩⟩ :=
          And.imp mem_powersetCard.mp mem_powersetCard.mp (mem_product.mp hP)
        have hdisj : Disjoint P.1 P.2 := by
          rw [disjoint_left]
          intro x hxA hxB
          exact (mem_sdiff.mp (hB hxB)).2 (hA hxA)
        exact mem_filter.mpr
          ⟨mem_powersetCard.mpr
             ⟨union_subset (hA.trans hI) (hB.trans sdiff_subset),
              (card_union_of_disjoint hdisj).trans (by omega)⟩,
           (congrArg card (split_union_inter hA hB)).trans hAt⟩
      · intro S _
        exact (union_comm _ _).trans (sdiff_union_inter S I)
      · intro P hP
        obtain ⟨⟨hA, _⟩, ⟨hB, _⟩⟩ :=
          And.imp mem_powersetCard.mp mem_powersetCard.mp (mem_product.mp hP)
        exact Prod.ext (split_union_inter hA hB) (split_union_sdiff hA hB)
      · intro S _
        rfl

end ProdMomentConc.Sampling

#print axioms ProdMomentConc.Sampling.split_sum

end

section -- SamplingNA


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Sampling

theorem split_covariance {α : Type*} [DecidableEq α] (U I : Finset α) (hI : I ⊆ U)
    (k : ℕ) (f g : Finset α → ℝ) (hf : Monotone f) (hg : Monotone g) :
    ((U.powersetCard k).card : ℝ) * (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) ≤
      (∑ S ∈ U.powersetCard k, f (S ∩ I)) * (∑ S ∈ U.powersetCard k, g (S \ I)) := by
  let V := U \ I
  let K := (Finset.range (k+1)).filter (fun t => t ≤ I.card ∧ k-t ≤ V.card)
  let w (t : ℕ) : ℝ := ((I.powersetCard t).card : ℝ) * ((V.powersetCard (k-t)).card : ℝ)
  let a (t : ℕ) := sliceMean I t f
  let b (t : ℕ) := sliceMean V (k-t) g
  have hw : ∀ t ∈ K, 0 ≤ w t := by intro t _; dsimp [w]; positivity
  have ha (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K) (h : i ≤ j) : a i ≤ a j :=
    sliceMean_mono I f hf h (Finset.mem_filter.mp hj).2.1
  have hb (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K) (h : i ≤ j) : b j ≤ b i :=
    sliceMean_mono V g hg (Nat.sub_le_sub_left h k) (Finset.mem_filter.mp hi).2.2
  have normalize (t : ℕ) (ht : t ∈ K) :
      ((I.powersetCard t).card : ℝ) * a t = ∑ A ∈ I.powersetCard t, f A ∧
      ((V.powersetCard (k-t)).card : ℝ) * b t = ∑ B ∈ V.powersetCard (k-t), g B := by
    have ht' := (Finset.mem_filter.mp ht).2
    have X : ((I.powersetCard t).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.powersetCard_nonempty.mpr ht'.1))
    have Y : ((V.powersetCard (k-t)).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.powersetCard_nonempty.mpr ht'.2))
    constructor
    · simp only [a, sliceMean]
      field_simp
    · simp only [b, sliceMean]
      field_simp
  have prodEq : (∑ S ∈ U.powersetCard k, f (S ∩ I) * g (S \ I)) =
      ∑ t ∈ K, w t * (a t * b t) := by
    rw [split_sum U I hI k f g]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← (normalize t ht).1, ← (normalize t ht).2]
    dsimp [w,V]
    ring
  have leftEq : (∑ S ∈ U.powersetCard k, f (S ∩ I)) = ∑ t ∈ K, w t * a t := by
    calc
      _ = ∑ S ∈ U.powersetCard k, f (S ∩ I) * (1:ℝ) := by simp
      _ = ∑ t ∈ K, (∑ A ∈ I.powersetCard t, f A) * ((V.powersetCard (k-t)).card : ℝ) := by
        simpa [K,V] using (split_sum U I hI k f (fun _ => (1:ℝ)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← (normalize t ht).1]
        dsimp [w]
        ring
  have rightEq : (∑ S ∈ U.powersetCard k, g (S \ I)) = ∑ t ∈ K, w t * b t := by
    calc
      _ = ∑ S ∈ U.powersetCard k, (1:ℝ) * g (S \ I) := by simp
      _ = ∑ t ∈ K, ((I.powersetCard t).card : ℝ) * (∑ B ∈ V.powersetCard (k-t), g B) := by
        simpa [K,V] using (split_sum U I hI k (fun _ => (1:ℝ)) g)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← (normalize t ht).2]
        dsimp [w]
        ring
  have countEq : ((U.powersetCard k).card : ℝ) = ∑ t ∈ K, w t := by
    simpa [w,K,V] using (split_sum U I hI k (fun _ => (1:ℝ)) (fun _ => (1:ℝ)))
  rw [prodEq,leftEq,rightEq,countEq]
  exact opposite_weighted K w a b hw ha hb

theorem subset_covariance_mono (n k : ℕ) (hkn : k ≤ n) (I : Finset (Fin n))
    (f g : Finset (Fin n) → ℝ)
    (hf : Monotone f) (hg : Monotone g)
    (hfI : ∀ S, f (S ∩ I) = f S) (hgJ : ∀ S, g (S \ I) = g S) :
    (∫ S, f S * g S ∂(kSubsetLaw n k)) ≤ (∫ S, f S ∂(kSubsetLaw n k)) *
      ∫ S, g S ∂(kSubsetLaw n k) := by
  let U := (Finset.univ : Finset (Fin n))
  have hkU : k ≤ U.card := by simpa [U] using hkn
  have hcard : 0 < ((U.powersetCard k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hkU)
  have h := split_covariance U I (Finset.subset_univ _) k f g hf hg
  simp_rw [hfI, hgJ] at h
  simp only [integral_kSubset_eq]
  change (∑ S ∈ U.powersetCard k, f S * g S) / ((U.powersetCard k).card : ℝ) ≤
    ((∑ S ∈ U.powersetCard k, f S) / ((U.powersetCard k).card : ℝ)) *
    ((∑ S ∈ U.powersetCard k, g S) / ((U.powersetCard k).card : ℝ))
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hcard (mul_pos hcard hcard)).mpr
  calc
    _ = (((U.powersetCard k).card : ℝ) * (∑ S ∈ U.powersetCard k, f S * g S)) *
      ((U.powersetCard k).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hcard.le

theorem sampling_neg_assoc (n k : ℕ) (hkn : k ≤ n) :
    IsNegAssoc (fun (i : Fin n) (S : Finset (Fin n)) => if i ∈ S then (1 : ℝ) else 0)
      (kSubsetLaw n k) := by
  classical
  intro I J hIJ f g hmove _ _ _
  let F (S : Finset (Fin n)) := f (fun i : I => if (i : Fin n) ∈ S then (1:ℝ) else 0)
  let G (S : Finset (Fin n)) := g (fun j : J => if (j : Fin n) ∈ S then (1:ℝ) else 0)
  have Fproj (S : Finset (Fin n)) : F (S ∩ I) = F S := by
    unfold F
    congr 1
    funext i
    simp [Finset.mem_inter, i.property]
  have Gproj (S : Finset (Fin n)) : G (S \ I) = G S := by
    unfold G
    congr 1
    funext j
    have hj : (j : Fin n) ∉ I := fun h => (Finset.disjoint_left.mp hIJ h j.property)
    simp [Finset.mem_sdiff, hj]
  change (∫ S, F S * G S ∂(kSubsetLaw n k)) ≤ (∫ S, F S ∂(kSubsetLaw n k)) *
    ∫ S, G S ∂(kSubsetLaw n k)
  rcases hmove with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · exact subset_covariance_mono n k hkn I F G
      (hf.comp (indicator_mono I)) (hg.comp (indicator_mono J)) Fproj Gproj
  · have Fa : Monotone (fun x => -F x) := by
      intro S T h
      exact neg_le_neg (hf (indicator_mono I h))
    have Ga : Monotone (fun x => -G x) := by
      intro S T h
      exact neg_le_neg (hg (indicator_mono J h))
    have h := subset_covariance_mono n k hkn I (fun S => -F S) (fun S => -G S) Fa Ga
      (fun S => congrArg Neg.neg (Fproj S)) (fun S => congrArg Neg.neg (Gproj S))
    simpa only [neg_mul_neg, integral_neg] using h

#print axioms sampling_neg_assoc
end ProdMomentConc.Sampling

end

namespace ProdMomentConc

/-- **The indicators of a uniformly random `k`-subset are negatively associated** (§A.2, [JP83]).
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), §A.2, p.36: "the indicators (1_{i∈I})_{i∈[n]} are negatively associated, since I is sampled
without replacement [JP83]".

For `I` a uniformly random `k`-subset of `[n]` (`k ≤ n`), the family `(1[i ∈ I])_{i ∈ [n]}` is
negatively associated in the sense of Definition 2.10 (`IsNegAssoc`).

**Formalization Note.** The sample space is `Finset (Fin n)` with the law `kSubsetLaw n k`; the
`i`-th variable is `1` if `i ∈ I` and `0` otherwise. -/
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) :
    IsNegAssoc (fun (i : Fin n) (S : Finset (Fin n)) => if i ∈ S then (1 : ℝ) else 0)
      (kSubsetLaw n k) := @ProdMomentConc.Sampling.sampling_neg_assoc n k hkn

end ProdMomentConc

#print axioms solution
