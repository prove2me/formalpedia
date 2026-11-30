-- Prove2me | Definitions.hex_31.hex_e0.Def_RSLDCap2
-- name    : RSLDCap2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:37.179082+00:00
-- url     : https://prove2.me/theorems/31e094ba-93e1-4353-9f16-ee900fd6d1dd
-- title:
--   RS list decoding library, part 2
-- statement:
--   Part 2 of a library formalizing the interpolation step (Section 3) of the capacity-achieving list decoder for Reed–Solomon codes.
--
--   This part contains the lattice-point counting behind the dimension estimates (Section 3.2 of the source). For $z>0$ it studies the number $\Lambda(z)$ of exponent vectors $(b_0,\dots,b_{d})\in\mathbb N^{d+1}$ in the scaled weighted simplex
--   $$S_z=\Big\{\,b : \sum_{j} w_j\, b_j\le z\Big\},$$
--   comparing it with the volume of $S_z$ through unions of lattice cubes, and derives two-sided bounds and the growth estimates of $\Lambda(z)$ (Lemma 3.3), discrete versions of the scaled-shell estimates, and the threshold arguments that choose the order $d$ large enough.
--
--   It builds on Part 1; all statements are proved, without additional axioms.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_95.hex_02.Def_RSLDCap1

section
namespace RSListDecoding

open scoped BigOperators

@[simp]
theorem mem_scaledExponentBox {d z : ℕ} {c : ScaledExponent d} :
    c ∈ scaledExponentBox d z ↔ ∀ i, c i ≤ z := by
  simp only [scaledExponentBox, Fintype.mem_piFinset, Finset.mem_range]
  exact forall_congr' fun _ ↦ Nat.lt_succ_iff

theorem scaledExponent_coordinate_le_weight {d : ℕ} (c : ScaledExponent d)
    (i : Fin (d - 1)) :
    c i ≤ scaledWeight c := by
  calc
    c i ≤ (i.val + 1) * c i :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ ≤ ∑ j, (j.val + 1) * c j :=
      Finset.single_le_sum (f := fun j : Fin (d - 1) ↦ (j.val + 1) * c j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = scaledWeight c := rfl

@[simp]
theorem mem_scaledExponentFinset {d z : ℕ} {c : ScaledExponent d} :
    c ∈ scaledExponentFinset d z ↔ scaledWeight c ≤ z := by
  rw [scaledExponentFinset, Finset.mem_filter, mem_scaledExponentBox]
  constructor
  · exact And.right
  · intro hc
    exact ⟨fun i ↦ (scaledExponent_coordinate_le_weight c i).trans hc, hc⟩

@[simp]
theorem mem_goodScaledExponentFinset {d z S : ℕ} {c : ScaledExponent d} :
    c ∈ goodScaledExponentFinset d z S ↔
      scaledWeight c ≤ z ∧ scaledOrdinaryDegree c ≤ S := by
  simp [goodScaledExponentFinset]

theorem goodScaledExponentFinset_subset (d z S : ℕ) :
    goodScaledExponentFinset d z S ⊆ scaledExponentFinset d z := by
  intro c hc
  exact (Finset.mem_filter.mp hc).1

theorem goodScaledExponentCount_le (d z S : ℕ) :
    goodScaledExponentCount d z S ≤ scaledExponentCount d z := by
  exact Finset.card_le_card (goodScaledExponentFinset_subset d z S)

theorem scaledExponentFinset_mono (d : ℕ) {z z' : ℕ} (hzz' : z ≤ z') :
    scaledExponentFinset d z ⊆ scaledExponentFinset d z' := by
  intro c hc
  exact mem_scaledExponentFinset.mpr
    ((mem_scaledExponentFinset.mp hc).trans hzz')

theorem scaledExponentCount_mono (d : ℕ) {z z' : ℕ} (hzz' : z ≤ z') :
    scaledExponentCount d z ≤ scaledExponentCount d z' := by
  exact Finset.card_le_card (scaledExponentFinset_mono d hzz')

theorem goodScaledExponentFinset_mono (d : ℕ) {z z' S S' : ℕ}
    (hzz' : z ≤ z') (hSS' : S ≤ S') :
    goodScaledExponentFinset d z S ⊆ goodScaledExponentFinset d z' S' := by
  intro c hc
  rw [mem_goodScaledExponentFinset] at hc ⊢
  exact ⟨hc.1.trans hzz', hc.2.trans hSS'⟩

theorem goodScaledExponentCount_mono (d : ℕ) {z z' S S' : ℕ}
    (hzz' : z ≤ z') (hSS' : S ≤ S') :
    goodScaledExponentCount d z S ≤ goodScaledExponentCount d z' S' := by
  exact Finset.card_le_card
    (goodScaledExponentFinset_mono d hzz' hSS')

theorem scaledOrdinaryDegree_le_scaledWeight {d : ℕ} (c : ScaledExponent d) :
    scaledOrdinaryDegree c ≤ scaledWeight c := by
  unfold scaledOrdinaryDegree scaledWeight
  exact Finset.sum_le_sum fun i _ ↦
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem goodScaledExponentFinset_eq_of_le {d z S : ℕ} (hzS : z ≤ S) :
    goodScaledExponentFinset d z S = scaledExponentFinset d z := by
  apply Finset.filter_eq_self.mpr
  intro c hc
  exact (scaledOrdinaryDegree_le_scaledWeight c).trans
    ((mem_scaledExponentFinset.mp hc).trans hzS)

theorem goodScaledExponentCount_eq_of_le {d z S : ℕ} (hzS : z ≤ S) :
    goodScaledExponentCount d z S = scaledExponentCount d z := by
  simp [goodScaledExponentCount, scaledExponentCount,
    goodScaledExponentFinset_eq_of_le hzS]

private def ExactSimplex (r z : ℕ) :=
  {a : Fin (r + 1) → ℕ // ∑ i, a i = z}

private def ordinaryToExact (r z : ℕ) (a : OrdinarySimplex r z) :
    ExactSimplex r z :=
  ⟨Fin.lastCases (z - ∑ i, a.1 i) a.1, by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact Nat.add_sub_of_le a.2⟩

private def exactToOrdinary (r z : ℕ) (a : ExactSimplex r z) :
    OrdinarySimplex r z :=
  ⟨fun (i : Fin r) ↦ a.1 i.castSucc, by
    change (∑ i : Fin r, a.1 i.castSucc) ≤ z
    have ha := a.2
    rw [Fin.sum_univ_castSucc] at ha
    omega⟩

noncomputable def ordinarySimplexEquivSym (r z : ℕ) :
    OrdinarySimplex r z ≃ Sym (Fin (r + 1)) z :=
  (Equiv.trans {
    toFun := ordinaryToExact r z
    invFun := exactToOrdinary r z
    left_inv := fun a ↦ by
      apply Subtype.ext
      funext i
      simp [ordinaryToExact, exactToOrdinary]
    right_inv := fun a ↦ by
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [ordinaryToExact, exactToOrdinary, Fin.lastCases_last]
        have ha := a.2
        rw [Fin.sum_univ_castSucc] at ha
        omega
      · simp [ordinaryToExact, exactToOrdinary]
  } (Sym.equivNatSumOfFintype _ _).symm)

noncomputable instance ordinarySimplexFintype (r z : ℕ) :
    Fintype (OrdinarySimplex r z) :=
  Fintype.ofEquiv (Sym (Fin (r + 1)) z)
    (ordinarySimplexEquivSym r z).symm

theorem card_ordinarySimplex (r z : ℕ) :
    Fintype.card (OrdinarySimplex r z) = (z + r).choose r := by
  rw [Fintype.card_congr (ordinarySimplexEquivSym r z),
    Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have hbase : r + 1 + z - 1 = z + r := by omega
  rw [hbase]
  exact Nat.choose_symm_add

noncomputable def scaledExponentEquivHigherJet (d : ℕ) :
    ScaledExponent d ≃ HigherJetExponent d :=
  Finsupp.equivFunOnFinite.symm

@[simp]
theorem scaledExponentEquivHigherJet_apply (d : ℕ)
    (c : ScaledExponent d) (i : Fin (d - 1)) :
    scaledExponentEquivHigherJet d c i = c i := by
  simp [scaledExponentEquivHigherJet]

@[simp]
theorem scaledExponentEquivHigherJet_weight {d : ℕ}
    (c : ScaledExponent d) :
    higherJetWeight (scaledExponentEquivHigherJet d c) = scaledWeight c := by
  rw [higherJetWeight, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ by simp)]
  simp [scaledWeight, scaledExponentEquivHigherJet, smul_eq_mul, mul_comm]

@[simp]
theorem scaledExponentEquivHigherJet_degree {d : ℕ}
    (c : ScaledExponent d) :
    higherJetDegree (scaledExponentEquivHigherJet d c) =
      scaledOrdinaryDegree c := by
  simp [higherJetDegree, scaledOrdinaryDegree, Finsupp.degree_eq_sum,
    scaledExponentEquivHigherJet]

noncomputable def goodScaledExponentEquivGoodHigher (d W C : ℕ) :
    GoodScaledExponent d W C ≃ ↥(goodHigherExponents d W C) :=
  (scaledExponentEquivHigherJet d).subtypeEquiv fun c ↦ by
    simp [GoodHigherExponent]

theorem goodScaledExponentCount_eq_card_goodHigherExponents (d W C : ℕ) :
    goodScaledExponentCount d W C = (goodHigherExponents d W C).card := by
  rw [goodScaledExponentCount, ← Fintype.card_coe,
    ← Fintype.card_coe]
  exact Fintype.card_congr (goodScaledExponentEquivGoodHigher d W C)

theorem card_scaledResidue (d : ℕ) :
    Fintype.card (ScaledResidue d) = (d - 1).factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    (∏ i : Fin (d - 1), (i.val + 1)) =
        ∏ i ∈ Finset.range (d - 1), (i + 1) := by
      simpa using
        Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ i + 1) (d - 1)
    _ = (d - 1).factorial :=
      Finset.prod_range_add_one_eq_factorial (d - 1)

def ordinaryToScaledWithResidue (d z : ℕ)
    (a : OrdinarySimplex (d - 1) z) :
    BoundedScaledExponent d z × ScaledResidue d :=
  ⟨⟨fun i ↦ a.1 i / (i.val + 1), by
      apply mem_scaledExponentFinset.mpr
      calc
        scaledWeight (fun i ↦ a.1 i / (i.val + 1)) =
            ∑ i, (i.val + 1) * (a.1 i / (i.val + 1)) := rfl
        _ ≤ ∑ i, a.1 i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_div_le (a.1 i) (i.val + 1)
        _ ≤ z := a.2⟩,
    fun i ↦ ⟨a.1 i % (i.val + 1),
      Nat.mod_lt _ (Nat.succ_pos i.val)⟩⟩

theorem ordinaryToScaledWithResidue_injective (d z : ℕ) :
    Function.Injective (ordinaryToScaledWithResidue d z) := by
  intro a b hab
  apply Subtype.ext
  funext i
  apply (Nat.divModEquiv (i.val + 1)).injective
  apply Prod.ext
  · simpa [ordinaryToScaledWithResidue] using
      congrArg (fun p ↦ p.1.1 i) hab
  · apply Fin.ext
    simpa [ordinaryToScaledWithResidue] using
      congrArg (fun p ↦ (p.2 i).val) hab

theorem card_ordinarySimplex_le_scaled_mul_factorial (d z : ℕ) :
    Fintype.card (OrdinarySimplex (d - 1) z) ≤
      scaledExponentCount d z * (d - 1).factorial := by
  calc
    Fintype.card (OrdinarySimplex (d - 1) z) ≤
        Fintype.card (BoundedScaledExponent d z × ScaledResidue d) :=
      Fintype.card_le_of_injective _
        (ordinaryToScaledWithResidue_injective d z)
    _ = scaledExponentCount d z * (d - 1).factorial := by
      rw [Fintype.card_prod, card_scaledResidue]
      simp [scaledExponentCount]

def scaledWithResidueToOrdinary (d z : ℕ)
    (p : BoundedScaledExponent d z × ScaledResidue d) :
    OrdinarySimplex (d - 1) (z + scaledRemainderSlack d) :=
  ⟨fun i ↦ (Nat.divModEquiv (i.val + 1)).symm (p.1.1 i, p.2 i), by
    change (∑ i : Fin (d - 1),
      (Nat.divModEquiv (i.val + 1)).symm (p.1.1 i, p.2 i)) ≤ _
    simp only [Nat.divModEquiv_symm_apply]
    rw [Finset.sum_add_distrib]
    apply Nat.add_le_add
    · simpa [scaledWeight, Nat.mul_comm] using
        (mem_scaledExponentFinset.mp p.1.2)
    · unfold scaledRemainderSlack
      exact Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (p.2 i).2⟩

theorem scaledWithResidueToOrdinary_injective (d z : ℕ) :
    Function.Injective (scaledWithResidueToOrdinary d z) := by
  rintro ⟨c, r⟩ ⟨c', r'⟩ h
  have hfun :
      (scaledWithResidueToOrdinary d z (c, r)).1 =
        (scaledWithResidueToOrdinary d z (c', r')).1 :=
    congrArg Subtype.val h
  apply Prod.ext
  · apply Subtype.ext
    funext i
    have hi := congrFun hfun i
    have hp : (c.1 i, r i) = (c'.1 i, r' i) :=
      (Nat.divModEquiv (i.val + 1)).symm.injective hi
    exact congrArg Prod.fst hp
  · funext i
    have hi := congrFun hfun i
    have hp : (c.1 i, r i) = (c'.1 i, r' i) :=
      (Nat.divModEquiv (i.val + 1)).symm.injective hi
    exact congrArg Prod.snd hp

theorem scaled_mul_factorial_le_card_ordinarySimplex (d z : ℕ) :
    scaledExponentCount d z * (d - 1).factorial ≤
      Fintype.card
        (OrdinarySimplex (d - 1) (z + scaledRemainderSlack d)) := by
  calc
    scaledExponentCount d z * (d - 1).factorial =
        Fintype.card (BoundedScaledExponent d z × ScaledResidue d) := by
      rw [Fintype.card_prod, card_scaledResidue]
      simp [scaledExponentCount]
    _ ≤ Fintype.card
          (OrdinarySimplex (d - 1) (z + scaledRemainderSlack d)) :=
      Fintype.card_le_of_injective _
        (scaledWithResidueToOrdinary_injective d z)

theorem scaledRemainderSlack_add_dimension (d : ℕ) :
    scaledRemainderSlack d + (d - 1) = d * (d - 1) / 2 := by
  cases d with
  | zero => simp [scaledRemainderSlack]
  | succ k =>
      change (∑ i : Fin k, i.val) + k = (k + 1) * k / 2
      calc
        (∑ i : Fin k, i.val) + k =
            (∑ i ∈ Finset.range k, i) + k := by
          congr 1
          simpa using Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) k
        _ = ∑ i ∈ Finset.range (k + 1), i := by
          rw [Finset.sum_range_succ]
        _ = (k + 1) * k / 2 := by
          simpa using Finset.sum_range_id (k + 1)

theorem pow_le_factorial_mul_card_ordinarySimplex (r z : ℕ) :
    z ^ r ≤ r.factorial * Fintype.card (OrdinarySimplex r z) := by
  rw [card_ordinarySimplex,
    ← Nat.ascFactorial_eq_factorial_mul_choose z r,
    Nat.ascFactorial_eq_prod_range]
  calc
    z ^ r = ∏ _i ∈ Finset.range r, z := by simp
    _ ≤ ∏ i ∈ Finset.range r, (z + 1 + i) := by
      exact Finset.prod_le_prod' fun i hi ↦ by
        have hir : i < r := Finset.mem_range.mp hi
        omega

theorem factorial_mul_card_ordinarySimplex_le_pow (r z : ℕ) :
    r.factorial * Fintype.card (OrdinarySimplex r z) ≤ (z + r) ^ r := by
  rw [card_ordinarySimplex,
    ← Nat.ascFactorial_eq_factorial_mul_choose z r,
    Nat.ascFactorial_eq_prod_range]
  calc
    (∏ i ∈ Finset.range r, (z + 1 + i)) ≤
        ∏ _i ∈ Finset.range r, (z + r) := by
      exact Finset.prod_le_prod' fun i hi ↦ by
        have hir : i < r := Finset.mem_range.mp hi
        omega
    _ = (z + r) ^ r := by simp

theorem pow_le_scaledExponentCount_mul_factorial_sq (d z : ℕ) :
    z ^ (d - 1) ≤
      scaledExponentCount d z * ((d - 1).factorial ^ 2) := by
  calc
    z ^ (d - 1) ≤
        (d - 1).factorial *
          Fintype.card (OrdinarySimplex (d - 1) z) :=
      pow_le_factorial_mul_card_ordinarySimplex (d - 1) z
    _ ≤ (d - 1).factorial *
          (scaledExponentCount d z * (d - 1).factorial) :=
      Nat.mul_le_mul_left _
        (card_ordinarySimplex_le_scaled_mul_factorial d z)
    _ = scaledExponentCount d z * ((d - 1).factorial ^ 2) := by
      simp [pow_two, Nat.mul_assoc, Nat.mul_comm]

theorem scaledExponentCount_mul_factorial_sq_le_pow (d z : ℕ) :
    scaledExponentCount d z * ((d - 1).factorial ^ 2) ≤
      (z + d * (d - 1) / 2) ^ (d - 1) := by
  calc
    scaledExponentCount d z * ((d - 1).factorial ^ 2) =
        (scaledExponentCount d z * (d - 1).factorial) *
          (d - 1).factorial := by
      simp [pow_two, Nat.mul_assoc]
    _ ≤ Fintype.card
          (OrdinarySimplex (d - 1) (z + scaledRemainderSlack d)) *
            (d - 1).factorial :=
      Nat.mul_le_mul_right _
        (scaled_mul_factorial_le_card_ordinarySimplex d z)
    _ = (d - 1).factorial *
          Fintype.card
            (OrdinarySimplex (d - 1) (z + scaledRemainderSlack d)) := by
      rw [Nat.mul_comm]
    _ ≤ (z + scaledRemainderSlack d + (d - 1)) ^ (d - 1) :=
      factorial_mul_card_ordinarySimplex_le_pow
        (d - 1) (z + scaledRemainderSlack d)
    _ = (z + d * (d - 1) / 2) ^ (d - 1) := by
      rw [Nat.add_assoc, scaledRemainderSlack_add_dimension]

theorem scaledExponentCount_factorial_sq_sandwich (d z : ℕ) :
    z ^ (d - 1) ≤
        scaledExponentCount d z * ((d - 1).factorial ^ 2) ∧
      scaledExponentCount d z * ((d - 1).factorial ^ 2) ≤
        (z + d * (d - 1) / 2) ^ (d - 1) :=
  ⟨pow_le_scaledExponentCount_mul_factorial_sq d z,
    scaledExponentCount_mul_factorial_sq_le_pow d z⟩

end RSListDecoding
end

section
namespace RSListDecoding

open scoped BigOperators

private def partitionDifferences : List ℕ → List ℕ
  | [] => []
  | a :: l => (a - l.headD 0) :: partitionDifferences l

private theorem length_partitionDifferences (l : List ℕ) :
    (partitionDifferences l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [partitionDifferences, ih]

private def weightedListSum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | w, a :: l => w * a + weightedListSum (w + 1) l

private theorem weightedListSum_succ (w : ℕ) (l : List ℕ) :
    weightedListSum (w + 1) l = weightedListSum w l + l.sum := by
  induction l generalizing w with
  | nil => simp [weightedListSum]
  | cons a l ih =>
      simp only [weightedListSum, List.sum_cons, ih]
      ring

private theorem sum_partitionDifferences_of_sorted :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) →
      (partitionDifferences l).sum = l.headD 0 := by
  intro l hl
  induction l with
  | nil => simp [partitionDifferences]
  | cons a l ih =>
      cases l with
      | nil => simp [partitionDifferences]
      | cons b l =>
          have hba : b ≤ a := (List.pairwise_cons.mp hl).1 b (by simp)
          have htail : (b :: l).Pairwise (· ≥ ·) := hl.tail
          rw [partitionDifferences, List.sum_cons, ih htail]
          simp only [List.headD_cons]
          exact Nat.sub_add_cancel hba

private theorem weighted_partitionDifferences_of_sorted :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) →
      weightedListSum 1 (partitionDifferences l) = l.sum := by
  intro l hl
  induction l with
  | nil => simp [partitionDifferences, weightedListSum]
  | cons a l ih =>
      cases l with
      | nil => simp [partitionDifferences, weightedListSum]
      | cons b l =>
          have hba : b ≤ a := (List.pairwise_cons.mp hl).1 b (by simp)
          have htail : (b :: l).Pairwise (· ≥ ·) := hl.tail
          have hsum : (partitionDifferences (b :: l)).sum = b := by
            simpa using sum_partitionDifferences_of_sorted htail
          have hweight : weightedListSum 1
              (partitionDifferences (b :: l)) = (b :: l).sum := ih htail
          calc
            weightedListSum 1 (partitionDifferences (a :: b :: l)) =
                (a - b) +
                  (weightedListSum 1 (partitionDifferences (b :: l)) +
                    (partitionDifferences (b :: l)).sum) := by
              rw [partitionDifferences, weightedListSum,
                weightedListSum_succ]
              simp
            _ = (a - b) + ((b :: l).sum + b) := by
              rw [hweight, hsum]
            _ = (a :: b :: l).sum := by
              simp only [List.sum_cons]
              omega

private theorem partitionDifferences_injective_of_sorted :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· ≥ ·) →
      l₂.Pairwise (· ≥ ·) →
      partitionDifferences l₁ = partitionDifferences l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ _ h
      cases l₂ <;> simp [partitionDifferences] at h ⊢
  | cons a l₁ ih =>
      intro l₂ hs₁ hs₂ h
      cases l₂ with
      | nil => simp [partitionDifferences] at h
      | cons b l₂ =>
          have htailDiff : partitionDifferences l₁ =
              partitionDifferences l₂ := by
            simpa [partitionDifferences] using congrArg List.tail h
          have htail : l₁ = l₂ := ih hs₁.tail hs₂.tail htailDiff
          subst l₂
          cases l₁ with
          | nil =>
              simpa [partitionDifferences] using h
          | cons c l =>
              have hca : c ≤ a :=
                (List.pairwise_cons.mp hs₁).1 c (by simp)
              have hcb : c ≤ b :=
                (List.pairwise_cons.mp hs₂).1 c (by simp)
              have hab : a - c = b - c := by
                simpa [partitionDifferences] using
                  congrArg (fun l ↦ l.headD 0) h
              have : a = b := by omega
              subst b
              rfl

private def partitionMultiplicity {r : ℕ} (y : Fin r → ℕ) : Fin r → ℕ :=
  fun i ↦
    (partitionDifferences (List.ofFn y)).get
      ⟨i.val, by
        rw [length_partitionDifferences, List.length_ofFn]
        exact i.isLt⟩

private theorem ofFn_partitionMultiplicity {r : ℕ} (y : Fin r → ℕ) :
    List.ofFn (partitionMultiplicity y) =
      partitionDifferences (List.ofFn y) := by
  apply List.ext_get
  · simp [length_partitionDifferences]
  · intro i hi₁ hi₂
    simp [partitionMultiplicity]

private theorem weightedListSum_ofFn (w : ℕ) :
    ∀ {r : ℕ} (f : Fin r → ℕ),
      weightedListSum w (List.ofFn f) =
        ∑ i, (w + i.val) * f i := by
  intro r
  induction r generalizing w with
  | zero => intro f; simp [weightedListSum]
  | succ r ih =>
      intro f
      rw [List.ofFn_succ, weightedListSum, Fin.sum_univ_succ]
      rw [ih (w := w + 1)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ]
      congr 1
      omega

private theorem sum_partitionMultiplicity {r : ℕ}
    (y : Fin r → ℕ) (hy : Antitone y) :
    (∑ i, partitionMultiplicity y i) =
      (List.ofFn y).headD 0 := by
  rw [← List.sum_ofFn,
    ofFn_partitionMultiplicity]
  exact sum_partitionDifferences_of_sorted
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hy hij.le)

private theorem weighted_partitionMultiplicity {r : ℕ}
    (y : Fin r → ℕ) (hy : Antitone y) :
    (∑ i, (i.val + 1) * partitionMultiplicity y i) = ∑ i, y i := by
  have hrewrite :
      (∑ i, (i.val + 1) * partitionMultiplicity y i) =
        ∑ i, (1 + i.val) * partitionMultiplicity y i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm]
  rw [hrewrite, ← weightedListSum_ofFn 1,
    ofFn_partitionMultiplicity,
    weighted_partitionDifferences_of_sorted
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hy hij.le),
    List.sum_ofFn]

private theorem scaledOrdinaryDegree_partitionMultiplicity {d : ℕ}
    (y : Fin (d - 1) → ℕ) (hy : Antitone y) :
    scaledOrdinaryDegree (partitionMultiplicity y) =
      (List.ofFn y).headD 0 := by
  exact sum_partitionMultiplicity y hy

private theorem scaledWeight_partitionMultiplicity {d : ℕ}
    (y : Fin (d - 1) → ℕ) (hy : Antitone y) :
    scaledWeight (partitionMultiplicity y) = ∑ i, y i := by
  exact weighted_partitionMultiplicity y hy

private theorem partitionMultiplicity_injective_of_antitone {r : ℕ}
    {y₁ y₂ : Fin r → ℕ} (hy₁ : Antitone y₁) (hy₂ : Antitone y₂)
    (h : partitionMultiplicity y₁ = partitionMultiplicity y₂) : y₁ = y₂ := by
  apply List.ofFn_injective
  apply partitionDifferences_injective_of_sorted
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hy₁ hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hy₂ hij.le)
  rw [← ofFn_partitionMultiplicity, ← ofFn_partitionMultiplicity, h]

private abbrev CappedOrdinarySimplex (r W S : ℕ) :=
  {a : OrdinarySimplex r W // ∀ i, a.1 i ≤ S}

private noncomputable def descendingSortPerm {r : ℕ} (a : Fin r → ℕ) :
    Equiv.Perm (Fin r) :=
  Tuple.sort (fun i ↦ OrderDual.toDual (a i))

private theorem descendingSort_antitone {r : ℕ} (a : Fin r → ℕ) :
    Antitone (a ∘ descendingSortPerm a) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun i ↦ OrderDual.toDual (a i)) hij
  simpa [descendingSortPerm, Function.comp_def] using h

private theorem sum_descendingSort {r : ℕ} (a : Fin r → ℕ) :
    ∑ i, (a ∘ descendingSortPerm a) i = ∑ i, a i := by
  exact Equiv.sum_comp (descendingSortPerm a) a

private theorem headD_ofFn_le {r S : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, a i ≤ S) : (List.ofFn a).headD 0 ≤ S := by
  cases r with
  | zero => simp
  | succ r =>
      rw [List.ofFn_succ]
      simpa using ha 0

private noncomputable def cappedOrdinaryToGoodWithPerm (d W S : ℕ) :
    CappedOrdinarySimplex (d - 1) W S →
      GoodScaledExponent d W S × Equiv.Perm (Fin (d - 1)) :=
  fun a ↦
    let σ := descendingSortPerm a.1.1
    let y := a.1.1 ∘ σ
    let c := partitionMultiplicity y
    ⟨⟨c, mem_goodScaledExponentFinset.mpr ⟨by
          rw [scaledWeight_partitionMultiplicity y
            (descendingSort_antitone a.1.1), sum_descendingSort]
          exact a.1.2,
        by
          rw [scaledOrdinaryDegree_partitionMultiplicity y
            (descendingSort_antitone a.1.1)]
          apply headD_ofFn_le
          intro i
          exact a.2 (σ i)⟩⟩,
      σ⟩

private theorem cappedOrdinaryToGoodWithPerm_injective (d W S : ℕ) :
    Function.Injective (cappedOrdinaryToGoodWithPerm d W S) := by
  intro a b hab
  have hperm : descendingSortPerm a.1.1 = descendingSortPerm b.1.1 :=
    congrArg Prod.snd hab
  have hc :
      partitionMultiplicity (a.1.1 ∘ descendingSortPerm a.1.1) =
        partitionMultiplicity (b.1.1 ∘ descendingSortPerm b.1.1) := by
    simpa [cappedOrdinaryToGoodWithPerm] using
      congrArg (fun p ↦ p.1.1) hab
  have hy : a.1.1 ∘ descendingSortPerm a.1.1 =
      b.1.1 ∘ descendingSortPerm b.1.1 :=
    partitionMultiplicity_injective_of_antitone
      (descendingSort_antitone a.1.1) (descendingSort_antitone b.1.1) hc
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi := congrFun hy ((descendingSortPerm a.1.1).symm i)
  simpa [hperm] using hi

private noncomputable instance cappedOrdinarySimplexFintype
    (r W S : ℕ) : Fintype (CappedOrdinarySimplex r W S) :=
  Fintype.ofFinite _

theorem card_cappedOrdinarySimplex_le_good_mul_factorial (d W S : ℕ) :
    Fintype.card (CappedOrdinarySimplex (d - 1) W S) ≤
      goodScaledExponentCount d W S * (d - 1).factorial := by
  calc
    Fintype.card (CappedOrdinarySimplex (d - 1) W S) ≤
        Fintype.card
          (GoodScaledExponent d W S × Equiv.Perm (Fin (d - 1))) :=
      Fintype.card_le_of_injective _
        (cappedOrdinaryToGoodWithPerm_injective d W S)
    _ = goodScaledExponentCount d W S * (d - 1).factorial := by
      rw [Fintype.card_prod, Fintype.card_perm]
      simp [goodScaledExponentCount]

private def subtractOrdinaryCoordinate {r W t : ℕ}
    (i : Fin r) (a : OrdinarySimplex r W) (hi : t ≤ a.1 i) :
    OrdinarySimplex r (W - t) :=
  ⟨Function.update a.1 i (a.1 i - t), by
    have hsum : ∑ j, Function.update a.1 i (a.1 i - t) j =
        (∑ j, a.1 j) - t := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
      rw [Finset.sdiff_singleton_eq_erase]
      have hdecomp := Finset.sum_erase_add Finset.univ a.1
        (Finset.mem_univ i)
      omega
    rw [hsum]
    exact Nat.sub_le_sub_right a.2 t⟩

private theorem subtractOrdinaryCoordinate_injective {r W t : ℕ}
    (i : Fin r) :
    Function.Injective
      (fun a : {a : OrdinarySimplex r W // t ≤ a.1 i} ↦
        subtractOrdinaryCoordinate i a.1 a.2) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hji : j = i
  · subst j
    have hval := congrArg (fun x ↦ x.1 i) hab
    simp [subtractOrdinaryCoordinate] at hval
    omega
  · have hval := congrArg (fun x ↦ x.1 j) hab
    simpa [subtractOrdinaryCoordinate, Function.update, hji] using hval

private def restoreOrdinaryCoordinate {r W t : ℕ}
    (p : Fin r × OrdinarySimplex r (W - t)) : Fin r → ℕ :=
  Function.update p.2.1 p.1 (p.2.1 p.1 + t)

private theorem restore_subtractOrdinaryCoordinate {r W t : ℕ}
    (i : Fin r) (a : OrdinarySimplex r W) (hi : t ≤ a.1 i) :
    restoreOrdinaryCoordinate (i, subtractOrdinaryCoordinate i a hi) = a.1 := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [restoreOrdinaryCoordinate, subtractOrdinaryCoordinate,
      Function.update]
    omega
  · simp [restoreOrdinaryCoordinate, subtractOrdinaryCoordinate,
      Function.update, hji]

private noncomputable def splitOrdinaryAtCap (r W S : ℕ) :
    OrdinarySimplex r W →
      CappedOrdinarySimplex r W S ⊕
        (Fin r × OrdinarySimplex r (W - (S + 1))) :=
  fun a ↦
    if h : ∀ i, a.1 i ≤ S then
      Sum.inl ⟨a, h⟩
    else
      let i := Classical.choose (not_forall.mp h)
      have hi : S + 1 ≤ a.1 i := by
        have hnot := Classical.choose_spec (not_forall.mp h)
        exact Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hnot)
      Sum.inr ⟨i, subtractOrdinaryCoordinate i a hi⟩

private theorem splitOrdinaryAtCap_injective (r W S : ℕ) :
    Function.Injective (splitOrdinaryAtCap r W S) := by
  intro a b hab
  by_cases ha : ∀ i, a.1 i ≤ S
  · by_cases hb : ∀ i, b.1 i ≤ S
    · simpa [splitOrdinaryAtCap, ha, hb] using hab
    · simp [splitOrdinaryAtCap, ha, hb] at hab
  · by_cases hb : ∀ i, b.1 i ≤ S
    · simp [splitOrdinaryAtCap, ha, hb] at hab
    · simp only [splitOrdinaryAtCap, ha, hb, dite_false] at hab
      have hp := Sum.inr.inj hab
      have hrecovered := congrArg
        (restoreOrdinaryCoordinate (W := W) (t := S + 1)) hp
      rw [restore_subtractOrdinaryCoordinate,
        restore_subtractOrdinaryCoordinate] at hrecovered
      exact Subtype.ext hrecovered

theorem card_ordinarySimplex_le_capped_add_bad (r W S : ℕ) :
    Fintype.card (OrdinarySimplex r W) ≤
      Fintype.card (CappedOrdinarySimplex r W S) +
        r * Fintype.card (OrdinarySimplex r (W - (S + 1))) := by
  calc
    Fintype.card (OrdinarySimplex r W) ≤
        Fintype.card
          (CappedOrdinarySimplex r W S ⊕
            (Fin r × OrdinarySimplex r (W - (S + 1)))) :=
      Fintype.card_le_of_injective _ (splitOrdinaryAtCap_injective r W S)
    _ = Fintype.card (CappedOrdinarySimplex r W S) +
          r * Fintype.card (OrdinarySimplex r (W - (S + 1))) := by
      rw [Fintype.card_sum, Fintype.card_prod]
      simp

theorem pow_le_good_mul_factorial_sq_add_bad
    (d W S : ℕ) :
    W ^ (d - 1) ≤
      goodScaledExponentCount d W S * ((d - 1).factorial ^ 2) +
        (d - 1) *
          (W - (S + 1) + (d - 1)) ^ (d - 1) := by
  let r := d - 1
  calc
    W ^ r ≤ r.factorial * Fintype.card (OrdinarySimplex r W) :=
      pow_le_factorial_mul_card_ordinarySimplex r W
    _ ≤ r.factorial *
          (Fintype.card (CappedOrdinarySimplex r W S) +
            r * Fintype.card (OrdinarySimplex r (W - (S + 1)))) :=
      Nat.mul_le_mul_left _ (card_ordinarySimplex_le_capped_add_bad r W S)
    _ ≤ r.factorial *
          (goodScaledExponentCount d W S * r.factorial +
            r * Fintype.card (OrdinarySimplex r (W - (S + 1)))) := by
      gcongr
      exact card_cappedOrdinarySimplex_le_good_mul_factorial d W S
    _ = goodScaledExponentCount d W S * (r.factorial ^ 2) +
          r * (r.factorial *
            Fintype.card (OrdinarySimplex r (W - (S + 1)))) := by ring
    _ ≤ goodScaledExponentCount d W S * (r.factorial ^ 2) +
          r * ((W - (S + 1) + r) ^ r) := by
      gcongr
      exact factorial_mul_card_ordinarySimplex_le_pow r (W - (S + 1))

theorem pow_le_two_mul_good_mul_factorial_sq
    (d W S : ℕ)
    (hbad :
      2 * ((d - 1) *
        (W - (S + 1) + (d - 1)) ^ (d - 1)) ≤ W ^ (d - 1)) :
    W ^ (d - 1) ≤
      2 * goodScaledExponentCount d W S * ((d - 1).factorial ^ 2) := by
  have hmain := pow_le_good_mul_factorial_sq_add_bad d W S
  let G := goodScaledExponentCount d W S * ((d - 1).factorial ^ 2)
  let E := (d - 1) * (W - (S + 1) + (d - 1)) ^ (d - 1)
  change W ^ (d - 1) ≤ G + E at hmain
  change 2 * E ≤ W ^ (d - 1) at hbad
  have hresult : W ^ (d - 1) ≤ 2 * G := by omega
  simpa [G, Nat.mul_assoc] using hresult

theorem two_mul_good_mul_shell_pow_ge
    (d W S m R : ℕ)
    (hbad :
      2 * ((d - 1) *
        (W - (S + 1) + (d - 1)) ^ (d - 1)) ≤ W ^ (d - 1))
    (hratio :
      2 * (W + m + d * (d - 1) / 2) ^ (d - 1) ≤
        R * W ^ (d - 1)) :
    2 * scaledExponentCount d (W + m) ≤
      R * (2 * goodScaledExponentCount d W S) := by
  have hupper := scaledExponentCount_mul_factorial_sq_le_pow d (W + m)
  have hlower := pow_le_two_mul_good_mul_factorial_sq d W S hbad
  have hfac : 0 < (d - 1).factorial ^ 2 := pow_pos (Nat.factorial_pos _) _
  refine Nat.le_of_mul_le_mul_right ?_ hfac
  calc
    2 * scaledExponentCount d (W + m) * ((d - 1).factorial ^ 2) ≤
        2 * (W + m + d * (d - 1) / 2) ^ (d - 1) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hupper
    _ ≤ R * W ^ (d - 1) := hratio
    _ ≤ R *
          (2 * goodScaledExponentCount d W S * ((d - 1).factorial ^ 2)) :=
      Nat.mul_le_mul_left R hlower
    _ = R * (2 * goodScaledExponentCount d W S) *
          ((d - 1).factorial ^ 2) := by ring

theorem scaledExponentCount_shell_le_mul_goodScaledExponentCount
    (d W S m R : ℕ)
    (hbad :
      2 * ((d - 1) *
        (W - (S + 1) + (d - 1)) ^ (d - 1)) ≤ W ^ (d - 1))
    (hratio :
      2 * (W + m + d * (d - 1) / 2) ^ (d - 1) ≤
        R * W ^ (d - 1)) :
    scaledExponentCount d (W + m) ≤
      R * goodScaledExponentCount d W S := by
  have h := two_mul_good_mul_shell_pow_ge d W S m R hbad hratio
  have h' :
      2 * scaledExponentCount d (W + m) ≤
        2 * (R * goodScaledExponentCount d W S) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (by omega)

end RSListDecoding
end

section
namespace RSListDecoding

noncomputable def manuscriptEpsilonBound (θ : ℝ) : ℝ :=
  (θ ^ 3 * (1 - θ) / 768) ^ ((5 + θ) / (1 - θ))

theorem manuscriptEpsilonBound_pos {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    0 < manuscriptEpsilonBound θ := by
  unfold manuscriptEpsilonBound
  exact Real.rpow_pos_of_pos (by positivity) _

noncomputable def derivativeOrderCutoff (θ : ℝ) (D : ℕ) : ℝ :=
  ((D + 1 : ℕ) : ℝ) ^ (-θ / 3)

theorem derivativeOrderCutoff_pos {θ : ℝ} (D : ℕ) :
    0 < derivativeOrderCutoff θ D := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem le_derivativeOrder_of_lt_cutoff
    {ε θ : ℝ} {D : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ)
    (hcut : ε < derivativeOrderCutoff θ D) :
    D ≤ derivativeOrder ε θ := by
  have hexp : -3 / θ < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hθ
  have hanti := Real.rpow_lt_rpow_of_neg hε hcut hexp
  have hbase : 0 < (((D + 1 : ℕ) : ℝ)) := by positivity
  have hcollapse :
      (derivativeOrderCutoff θ D) ^ (-3 / θ) = (((D + 1 : ℕ) : ℝ)) := by
    rw [derivativeOrderCutoff, ← Real.rpow_mul hbase.le]
    have hθne : θ ≠ 0 := ne_of_gt hθ
    have hexponents : (-θ / 3) * (-3 / θ) = (1 : ℝ) := by
      field_simp
    rw [hexponents, Real.rpow_one]
  rw [hcollapse] at hanti
  rw [derivativeOrder]
  have hDreal : (D : ℝ) ≤ ε ^ (-3 / θ) := by
    exact (Nat.cast_le.mpr (Nat.le_add_right D 1)).trans hanti.le
  have hceil := hDreal.trans (Nat.le_ceil (ε ^ (-3 / θ)))
  exact_mod_cast hceil

theorem exists_epsilonZero_with_derivativeOrder_threshold
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (D : ℕ) :
    ∃ ε₀ : ℝ,
      0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ε₀ ≤ manuscriptEpsilonBound θ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → D ≤ derivativeOrder ε θ := by
  let ε₀ := min 1 (min (manuscriptEpsilonBound θ)
    (derivativeOrderCutoff θ D))
  refine ⟨ε₀, ?_, min_le_left _ _, ?_, ?_⟩
  · dsimp [ε₀]
    exact lt_min (by norm_num) <| lt_min
      (manuscriptEpsilonBound_pos hθ hθ₁)
      (derivativeOrderCutoff_pos D)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · intro ε hε hε₀
    apply le_derivativeOrder_of_lt_cutoff hε hθ
    exact hε₀.trans_le <| (min_le_right _ _).trans (min_le_right _ _)

theorem exists_epsilonZero_below_with_derivativeOrder_threshold
    {θ bound : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hbound : 0 < bound) (D : ℕ) :
    ∃ ε₀ : ℝ,
      0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ε₀ ≤ manuscriptEpsilonBound θ ∧ ε₀ ≤ bound ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → D ≤ derivativeOrder ε θ := by
  let ε₀ := min bound <| min 1 <| min (manuscriptEpsilonBound θ)
    (derivativeOrderCutoff θ D)
  refine ⟨ε₀, ?_, ?_, ?_, min_le_left _ _, ?_⟩
  · dsimp [ε₀]
    exact lt_min hbound <| lt_min (by norm_num) <| lt_min
      (manuscriptEpsilonBound_pos hθ hθ₁)
      (derivativeOrderCutoff_pos D)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
  · intro ε hε hε₀
    apply le_derivativeOrder_of_lt_cutoff hε hθ
    exact hε₀.trans_le <| (min_le_right _ _).trans <|
      (min_le_right _ _).trans (min_le_right _ _)

end RSListDecoding
end

section
namespace RSListDecoding

open Filter Asymptotics

noncomputable def scaledShellExponent (θ : ℝ) : ℝ :=
  (5 - θ) / (5 + θ)

noncomputable def scaledShellFactor (θ : ℝ) (d : ℕ) : ℕ :=
  ⌈(d : ℝ) ^ scaledShellExponent θ⌉₊

noncomputable def scaledShellWeight (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊((1 + θ / 2) * (d : ℝ) * ((d ^ 3 : ℕ) : ℝ)) /
      (1 + Real.log (d : ℝ))⌋₊

noncomputable def scaledShellDegree (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊(1 + 3 * θ / 4) * ((d ^ 3 : ℕ) : ℝ)⌋₊

@[simp]
theorem scaledShellWeight_derivativeOrder (ε θ : ℝ) :
    scaledShellWeight θ (derivativeOrder ε θ) =
      interpolationWeightBudget ε θ := by
  simp [scaledShellWeight, interpolationWeightBudget, multiplicity]

@[simp]
theorem scaledShellDegree_derivativeOrder (ε θ : ℝ) :
    scaledShellDegree θ (derivativeOrder ε θ) =
      higherJetDegreeBudget ε θ := by
  simp [scaledShellDegree, higherJetDegreeBudget, multiplicity]

private noncomputable def shellA (θ : ℝ) : ℝ := 1 + θ / 2
private noncomputable def shellB (θ : ℝ) : ℝ := 1 + 3 * θ / 4
private noncomputable def shellAInv (θ : ℝ) : ℝ := (shellA θ)⁻¹
private noncomputable def shellGap (θ : ℝ) : ℝ :=
  scaledShellExponent θ - shellAInv θ
private noncomputable def shellGamma₁ (θ : ℝ) : ℝ :=
  shellAInv θ + shellGap θ / 4
private noncomputable def shellGamma₂ (θ : ℝ) : ℝ :=
  shellAInv θ + shellGap θ / 2

private noncomputable def shellB₁ (θ : ℝ) : ℝ :=
  shellA θ + 3 * (shellB θ - shellA θ) / 4

private noncomputable def shellBadDecay (θ : ℝ) : ℝ :=
  (1 + shellB₁ θ / shellA θ) / 2

private theorem shellA_pos {θ : ℝ} (hθ : 0 < θ) : 0 < shellA θ := by
  unfold shellA
  linarith

private theorem shellB_pos {θ : ℝ} (hθ : 0 < θ) : 0 < shellB θ := by
  unfold shellB
  linarith

private theorem scaledShellExponent_pos {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    0 < scaledShellExponent θ := by
  unfold scaledShellExponent
  exact div_pos (by linarith) (by linarith)

private theorem shellGap_eq {θ : ℝ} (hθ : 0 < θ) :
    shellGap θ = θ * (1 - θ) / ((5 + θ) * (2 + θ)) := by
  have h5 : 5 + θ ≠ 0 := by linarith
  have h2 : 2 + θ ≠ 0 := by linarith
  unfold shellGap shellAInv shellA scaledShellExponent
  field_simp
  ring

private theorem shellGap_pos {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) : 0 < shellGap θ := by
  rw [shellGap_eq hθ]
  positivity

private theorem shellGamma₁_pos {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) : 0 < shellGamma₁ θ := by
  have ha := shellA_pos hθ
  have hg := shellGap_pos hθ hθ₁
  unfold shellGamma₁ shellAInv
  positivity

private theorem shellAInv_lt_gamma₁ {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    shellAInv θ < shellGamma₁ θ := by
  unfold shellGamma₁
  linarith [shellGap_pos hθ hθ₁]

private theorem shellGamma₁_lt_gamma₂ {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    shellGamma₁ θ < shellGamma₂ θ := by
  unfold shellGamma₁ shellGamma₂
  linarith [shellGap_pos hθ hθ₁]

private theorem shellGamma₂_lt_exponent {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    shellGamma₂ θ < scaledShellExponent θ := by
  have hg := shellGap_pos hθ hθ₁
  have heq : scaledShellExponent θ = shellAInv θ + shellGap θ := by
    unfold shellGap
    ring
  rw [heq]
  unfold shellGamma₂
  linarith

private theorem inv_gamma₁_lt_shellA {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    (shellGamma₁ θ)⁻¹ < shellA θ := by
  have ha := shellA_pos hθ
  have hg := shellGamma₁_pos hθ hθ₁
  rw [inv_lt_comm₀ hg ha]
  simpa [shellAInv] using shellAInv_lt_gamma₁ hθ hθ₁

private theorem shellA_lt_b₁ {θ : ℝ} (hθ : 0 < θ) :
    shellA θ < shellB₁ θ := by
  unfold shellB₁ shellB shellA
  linarith

private theorem shellB₁_lt_b {θ : ℝ} (hθ : 0 < θ) :
    shellB₁ θ < shellB θ := by
  unfold shellB₁ shellB shellA
  linarith

private theorem one_lt_shellBadDecay {θ : ℝ} (hθ : 0 < θ) :
    1 < shellBadDecay θ := by
  have ha := shellA_pos hθ
  have hab := shellA_lt_b₁ hθ
  unfold shellBadDecay
  have : 1 < shellB₁ θ / shellA θ :=
    (lt_div_iff₀ ha).2 (by simpa using hab)
  linarith

private theorem badTupleEstimate
    {θ : ℝ} (hθ : 0 < θ)
    {d W S : ℕ} (hd : 2 ≤ d)
    (hSW : S + 1 ≤ W)
    (hrS : d - 1 ≤ S + 1)
    (ht : shellB₁ θ * (d : ℝ) ^ 3 ≤
      ((S + 1 - (d - 1) : ℕ) : ℝ))
    (hW : (W : ℝ) ≤
      shellA θ * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)))
    (hcoefficient : shellBadDecay θ * shellA θ * (d : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * shellB₁ θ)
    (hlog : Real.log 2 + Real.log (d : ℝ) ≤
      shellBadDecay θ * (1 + Real.log (d : ℝ))) :
    2 * ((d - 1) *
      (W - (S + 1) + (d - 1)) ^ (d - 1)) ≤ W ^ (d - 1) := by
  let r := d - 1
  let t := S + 1 - r
  have hd0 : 0 < d := by omega
  have hr0 : 0 < r := by omega
  have htW : t ≤ W := by
    dsimp [t, r]
    omega
  have hW0 : 0 < W := lt_of_lt_of_le (by omega : 0 < S + 1) hSW
  have hL0 : 0 < 1 + Real.log (d : ℝ) := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd0)
    linarith
  have hraw :
      (W : ℝ) * (1 + Real.log (d : ℝ)) ≤
        shellA θ * (d : ℝ) ^ 4 :=
    (le_div_iff₀ hL0).mp hW
  have hscaled :
      shellBadDecay θ * (W : ℝ) *
          (1 + Real.log (d : ℝ)) ≤
        (r : ℝ) * (t : ℝ) := by
    calc
      shellBadDecay θ * (W : ℝ) *
          (1 + Real.log (d : ℝ)) ≤
          shellBadDecay θ * (shellA θ * (d : ℝ) ^ 4) := by
            have hc : 0 < shellBadDecay θ :=
              (one_lt_shellBadDecay hθ).trans' zero_lt_one
            nlinarith
      _ = (shellBadDecay θ * shellA θ * (d : ℝ)) *
          (d : ℝ) ^ 3 := by ring
      _ ≤ ((r : ℝ) * shellB₁ θ) * (d : ℝ) ^ 3 := by
        gcongr
      _ ≤ (r : ℝ) * (t : ℝ) := by
        dsimp [t, r] at ht ⊢
        nlinarith [ht]
  have hu : shellBadDecay θ * (1 + Real.log (d : ℝ)) ≤
      (r : ℝ) * (t : ℝ) / (W : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hW0)]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
  have htwo : (2 : ℝ) * (r : ℝ) ≤
      Real.exp ((r : ℝ) * (t : ℝ) / (W : ℝ)) := by
    calc
      (2 : ℝ) * (r : ℝ) ≤ 2 * (d : ℝ) := by
        gcongr
        exact_mod_cast Nat.sub_le d 1
      _ = Real.exp (Real.log (2 * (d : ℝ))) := by
        symm
        apply Real.exp_log
        positivity
      _ = Real.exp (Real.log 2 + Real.log (d : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by exact_mod_cast hd0.ne')]
      _ ≤ Real.exp
          (shellBadDecay θ * (1 + Real.log (d : ℝ))) := by
        exact Real.exp_le_exp.mpr hlog
      _ ≤ Real.exp ((r : ℝ) * (t : ℝ) / (W : ℝ)) :=
        Real.exp_le_exp.mpr hu
  have hdecay :
      (1 - (t : ℝ) / (W : ℝ)) ^ r ≤
        Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ))) := by
    have hbase : 0 ≤ 1 - (t : ℝ) / (W : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hW0)]
      exact_mod_cast htW
    calc
      (1 - (t : ℝ) / (W : ℝ)) ^ r ≤
          (Real.exp (-((t : ℝ) / (W : ℝ)))) ^ r := by
        gcongr
        exact Real.one_sub_le_exp_neg _
      _ = Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hexp : (2 : ℝ) * (r : ℝ) *
      Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ))) ≤ 1 := by
    calc
      (2 : ℝ) * (r : ℝ) *
          Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ))) ≤
          Real.exp ((r : ℝ) * (t : ℝ) / (W : ℝ)) *
            Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ))) := by
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hbaseEq :
      (((W - t : ℕ) : ℝ)) =
        (W : ℝ) * (1 - (t : ℝ) / (W : ℝ)) := by
    rw [Nat.cast_sub htW]
    field_simp
  have hreal :
      (2 : ℝ) * (r : ℝ) * (((W - t : ℕ) : ℝ) ^ r) ≤
        (W : ℝ) ^ r := by
    rw [hbaseEq, mul_pow]
    calc
      (2 : ℝ) * (r : ℝ) *
          ((W : ℝ) ^ r * (1 - (t : ℝ) / (W : ℝ)) ^ r) ≤
          (2 : ℝ) * (r : ℝ) *
            ((W : ℝ) ^ r *
              Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ)))) := by
        gcongr
      _ = (W : ℝ) ^ r *
          ((2 : ℝ) * (r : ℝ) *
            Real.exp (-((r : ℝ) * (t : ℝ) / (W : ℝ)))) := by ring
      _ ≤ (W : ℝ) ^ r * 1 := by gcongr
      _ = (W : ℝ) ^ r := by ring
  have hbaseNat : W - (S + 1) + (d - 1) = W - t := by
    dsimp [t, r]
    omega
  rw [hbaseNat]
  have hnat : 2 * r * (W - t) ^ r ≤ W ^ r := by
    exact_mod_cast hreal
  simpa [r, Nat.mul_assoc] using hnat

private theorem shellRatioEstimate
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    {d W : ℕ} (hd : 2 ≤ d)
    (hWlower : (d : ℝ) ^ 4 ≤
      shellGamma₁ θ * (1 + Real.log (d : ℝ)) * (W : ℝ))
    (hnumerator : shellGamma₁ θ * ((d - 1 : ℕ) : ℝ) *
      (((d ^ 3 + d * (d - 1) / 2 : ℕ) : ℝ)) ≤
        shellGamma₂ θ * (d : ℝ) ^ 4)
    (hlog : Real.log 2 +
        shellGamma₂ θ * (1 + Real.log (d : ℝ)) ≤
      scaledShellExponent θ * Real.log (d : ℝ)) :
    2 * (W + d ^ 3 + d * (d - 1) / 2) ^ (d - 1) ≤
      scaledShellFactor θ d * W ^ (d - 1) := by
  let r := d - 1
  let N := d ^ 3 + d * (d - 1) / 2
  have hd0 : 0 < d := by omega
  have hg1 := shellGamma₁_pos hθ hθ₁
  have hL0 : 0 < 1 + Real.log (d : ℝ) := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd0)
    linarith
  have hW0 : 0 < W := by
    by_contra h
    have hWz : W = 0 := Nat.eq_zero_of_not_pos h
    rw [hWz, Nat.cast_zero, mul_zero] at hWlower
    have : 0 < (d : ℝ) ^ 4 := by positivity
    linarith
  have hu : (r : ℝ) * (N : ℝ) / (W : ℝ) ≤
      shellGamma₂ θ * (1 + Real.log (d : ℝ)) := by
    rw [div_le_iff₀ (by exact_mod_cast hW0)]
    have hmain : shellGamma₁ θ * ((r : ℝ) * (N : ℝ)) ≤
        shellGamma₂ θ * (d : ℝ) ^ 4 := by
      simpa [r, N, mul_assoc] using hnumerator
    have hscaled := mul_le_mul_of_nonneg_left hWlower
      (show 0 ≤ shellGamma₂ θ from
        (shellGamma₁_pos hθ hθ₁).le.trans
          (shellGamma₁_lt_gamma₂ hθ hθ₁).le)
    calc
      (r : ℝ) * (N : ℝ) ≤
          (shellGamma₂ θ * (d : ℝ) ^ 4) / shellGamma₁ θ := by
        rw [le_div_iff₀ hg1]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
      _ ≤ shellGamma₂ θ *
          ((1 + Real.log (d : ℝ)) * (W : ℝ)) := by
        rw [div_le_iff₀ hg1]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
      _ = shellGamma₂ θ * (1 + Real.log (d : ℝ)) * (W : ℝ) := by ring
  have hpRatio :
      ((W + N : ℕ) : ℝ) ^ r / (W : ℝ) ^ r ≤
        Real.exp (shellGamma₂ θ * (1 + Real.log (d : ℝ))) := by
    have hbase :
        ((W + N : ℕ) : ℝ) / (W : ℝ) =
          1 + (N : ℝ) / (W : ℝ) := by
      push_cast
      field_simp
    rw [← div_pow, hbase]
    calc
      (1 + (N : ℝ) / (W : ℝ)) ^ r ≤
          (Real.exp ((N : ℝ) / (W : ℝ))) ^ r := by
        gcongr
        simpa [add_comm] using Real.add_one_le_exp ((N : ℝ) / (W : ℝ))
      _ = Real.exp ((r : ℝ) * (N : ℝ) / (W : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (shellGamma₂ θ * (1 + Real.log (d : ℝ))) :=
        Real.exp_le_exp.mpr hu
  have hratioReal :
      (2 : ℝ) * (((W + N : ℕ) : ℝ) ^ r / (W : ℝ) ^ r) ≤
        (d : ℝ) ^ scaledShellExponent θ := by
    calc
      (2 : ℝ) * (((W + N : ℕ) : ℝ) ^ r / (W : ℝ) ^ r) ≤
          2 * Real.exp
            (shellGamma₂ θ * (1 + Real.log (d : ℝ))) := by gcongr
      _ = Real.exp (Real.log 2 +
          shellGamma₂ θ * (1 + Real.log (d : ℝ))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (scaledShellExponent θ * Real.log (d : ℝ)) :=
        Real.exp_le_exp.mpr hlog
      _ = (d : ℝ) ^ scaledShellExponent θ := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast hd0)]
        congr 1
        ring
  have hceil : (d : ℝ) ^ scaledShellExponent θ ≤
      (scaledShellFactor θ d : ℝ) := by
    exact Nat.le_ceil _
  have hcrossReal :
      (2 : ℝ) * (((W + N : ℕ) : ℝ) ^ r) ≤
        (scaledShellFactor θ d : ℝ) * (W : ℝ) ^ r := by
    have hpow : 0 < (W : ℝ) ^ r := by positivity
    rw [← div_le_iff₀ hpow]
    calc
      (2 : ℝ) * ((W + N : ℕ) : ℝ) ^ r / (W : ℝ) ^ r =
          2 * (((W + N : ℕ) : ℝ) ^ r / (W : ℝ) ^ r) := by ring
      _ ≤ (d : ℝ) ^ scaledShellExponent θ := hratioReal
      _ ≤ (scaledShellFactor θ d : ℝ) := hceil
  dsimp [r, N] at hcrossReal ⊢
  have hnat :
      2 * (W + (d ^ 3 + d * (d - 1) / 2)) ^ (d - 1) ≤
        scaledShellFactor θ d * W ^ (d - 1) := by
    exact_mod_cast hcrossReal
  simpa [Nat.add_assoc] using hnat

private theorem tendsto_one_add_log_div_natCast :
    Tendsto (fun d : ℕ ↦
      (1 + Real.log (d : ℝ)) / (d : ℝ)) atTop (nhds 0) := by
  have hconst : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦
      (1 + Real.log x) / x) atTop (nhds 0) := by
    convert hconst.add hlog using 1 <;> simp [add_div]
  exact hsum.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_natCast_atTop :
    Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scaledShellFactor_cast_le_two_rpow
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    {d : ℕ} (hd : 1 ≤ d) :
    (scaledShellFactor θ d : ℝ) ≤
      2 * (d : ℝ) ^ scaledShellExponent θ := by
  have hpow : 1 ≤ (d : ℝ) ^ scaledShellExponent θ := by
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.one_le_rpow hdreal
      (scaledShellExponent_pos hθ hθ₁).le
  have hnonneg : 0 ≤ (d : ℝ) ^ scaledShellExponent θ :=
    Real.rpow_nonneg (by positivity) _
  have hceil : (scaledShellFactor θ d : ℝ) <
      (d : ℝ) ^ scaledShellExponent θ + 1 := by
    exact Nat.ceil_lt_add_one hnonneg
  linarith

set_option maxHeartbeats 500000 in

theorem eventually_scaledShell_discreteHypotheses
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∀ᶠ d : ℕ in atTop,
      2 * ((d - 1) *
          (scaledShellWeight θ d - (scaledShellDegree θ d + 1) +
            (d - 1)) ^ (d - 1)) ≤
          scaledShellWeight θ d ^ (d - 1) ∧
      2 * (scaledShellWeight θ d + d ^ 3 + d * (d - 1) / 2) ^ (d - 1) ≤
          scaledShellFactor θ d *
            scaledShellWeight θ d ^ (d - 1) := by
  let a := shellA θ
  let b := shellB θ
  let a' := (shellGamma₁ θ)⁻¹
  let b' := shellB₁ θ
  let c := shellBadDecay θ
  let γ₁ := shellGamma₁ θ
  let γ₂ := shellGamma₂ θ
  let β := scaledShellExponent θ
  have ha : 0 < a := shellA_pos hθ
  have hb : 0 < b := shellB_pos hθ
  have hγ₁ : 0 < γ₁ := shellGamma₁_pos hθ hθ₁
  have hγ₂ : 0 < γ₂ :=
    hγ₁.trans (shellGamma₁_lt_gamma₂ hθ hθ₁)
  have ha' : 0 < a' := by dsimp [a']; positivity
  have hc : 1 < c := one_lt_shellBadDecay hθ
  have hfloorGap : 0 < a - a' := by
    dsimp [a, a']
    exact sub_pos.mpr (inv_gamma₁_lt_shellA hθ hθ₁)
  have hdegreeGap : 0 < b - b' := by
    dsimp [b, b']
    exact sub_pos.mpr (shellB₁_lt_b hθ)
  have hdecayGap : 0 < b' - c * a := by
    have hab : 0 < a := ha
    have hba : a < b' := by
      dsimp [a, b']
      exact shellA_lt_b₁ hθ
    dsimp [c, shellBadDecay]
    rw [sub_pos]
    calc
      ((1 + b' / a) / 2) * a = (a + b') / 2 := by
        field_simp [ha.ne']
      _ < b' := by linarith
  have hgammaGap : 0 < γ₂ - γ₁ := by
    exact sub_pos.mpr (shellGamma₁_lt_gamma₂ hθ hθ₁)
  have hexponentGap : 0 < β - γ₂ := by
    exact sub_pos.mpr (shellGamma₂_lt_exponent hθ hθ₁)
  have hsmallFloor : ∀ᶠ d : ℕ in atTop,
      (1 + Real.log (d : ℝ)) / (d : ℝ) < a - a' :=
    tendsto_one_add_log_div_natCast.eventually_lt_const hfloorGap
  have hsmallDegree : ∀ᶠ d : ℕ in atTop,
      (1 + Real.log (d : ℝ)) / (d : ℝ) < a' / (b + 1) := by
    apply tendsto_one_add_log_div_natCast.eventually_lt_const
    positivity
  have hlargeDegree : ∀ᶠ d : ℕ in atTop,
      (b - b')⁻¹ ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hlargeDecay : ∀ᶠ d : ℕ in atTop,
      b' / (b' - c * a) ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hlargeNumerator : ∀ᶠ d : ℕ in atTop,
      γ₁ / (2 * (γ₂ - γ₁)) ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hlargeBadLog : ∀ᶠ d : ℕ in atTop,
      (Real.log 2 - c) / (c - 1) ≤ Real.log (d : ℝ) :=
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop _)
  have hlargeRatioLog : ∀ᶠ d : ℕ in atTop,
      (Real.log 2 + γ₂) / (β - γ₂) ≤ Real.log (d : ℝ) :=
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmallFloor,
      hsmallDegree, hlargeDegree, hlargeDecay, hlargeNumerator,
      hlargeBadLog, hlargeRatioLog] with d hd hsmallFloorD
      hsmallDegreeD hlargeDegreeD hlargeDecayD hlargeNumeratorD
      hlargeBadLogD hlargeRatioLogD
  let W := scaledShellWeight θ d
  let S := scaledShellDegree θ d
  let r := d - 1
  have hd0 : 0 < d := by omega
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hdreal1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd0
  have hlognonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdreal1
  have hL : 0 < 1 + Real.log (d : ℝ) := by linarith
  have hd_le_d4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc
      (d : ℝ) = (d : ℝ) ^ 1 := by ring
      _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hdreal1 (by omega)
  have hfloorLoss : 1 < (a - a') * (d : ℝ) ^ 4 /
      (1 + Real.log (d : ℝ)) := by
    have hsmall' : 1 + Real.log (d : ℝ) < (a - a') * (d : ℝ) :=
      (div_lt_iff₀ hdreal).mp hsmallFloorD
    have hmain : 1 + Real.log (d : ℝ) <
        (a - a') * (d : ℝ) ^ 4 :=
      hsmall'.trans_le (mul_le_mul_of_nonneg_left hd_le_d4 hfloorGap.le)
    exact (lt_div_iff₀ hL).2 (by simpa using hmain)
  have hWstrict : a' * (d : ℝ) ^ 4 /
      (1 + Real.log (d : ℝ)) < (W : ℝ) := by
    have hfloor := Nat.sub_one_lt_floor
      ((a * (d : ℝ) ^ 4) / (1 + Real.log (d : ℝ)))
    have hraw : W = ⌊(a * (d : ℝ) ^ 4) /
        (1 + Real.log (d : ℝ))⌋₊ := by
      dsimp [W, scaledShellWeight, a, shellA]
      congr 1
      push_cast
      ring
    rw [← hraw] at hfloor
    have hcompare : a' * (d : ℝ) ^ 4 /
          (1 + Real.log (d : ℝ)) <
        a * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) - 1 := by
      rw [lt_sub_iff_add_lt]
      calc
        a' * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) + 1 <
            a' * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) +
              (a - a') * (d : ℝ) ^ 4 /
                (1 + Real.log (d : ℝ)) := by linarith
        _ = a * (d : ℝ) ^ 4 /
              (1 + Real.log (d : ℝ)) := by ring
    exact hcompare.trans hfloor
  have hWlower : (d : ℝ) ^ 4 ≤
      γ₁ * (1 + Real.log (d : ℝ)) * (W : ℝ) := by
    have h := hWstrict.le
    have ha'eq : a' * γ₁ = 1 := by
      dsimp [a', γ₁]
      exact inv_mul_cancel₀ hγ₁.ne'
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hγ₁.le hL.le)
    calc
      (d : ℝ) ^ 4 = γ₁ * (1 + Real.log (d : ℝ)) *
          (a' * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ))) := by
        field_simp [hL.ne']
        nlinarith
      _ ≤ γ₁ * (1 + Real.log (d : ℝ)) * (W : ℝ) := this
  have hWupper : (W : ℝ) ≤
      a * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) := by
    have hrawnonneg : 0 ≤
        a * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) := by positivity
    have h := Nat.floor_le hrawnonneg
    have hraw : W = ⌊(a * (d : ℝ) ^ 4) /
        (1 + Real.log (d : ℝ))⌋₊ := by
      dsimp [W, scaledShellWeight, a, shellA]
      congr 1
      push_cast
      ring
    simpa [hraw] using h
  have hSupper : (S : ℝ) ≤ b * (d : ℝ) ^ 3 := by
    have hrawnonneg : 0 ≤ b * (d : ℝ) ^ 3 := by positivity
    have h := Nat.floor_le hrawnonneg
    have hraw : S = ⌊b * (d : ℝ) ^ 3⌋₊ := by
      dsimp [S, scaledShellDegree, b, shellB]
      congr 1
      push_cast
      rfl
    simpa [hraw] using h
  have hSlower : b * (d : ℝ) ^ 3 < (S : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (b * (d : ℝ) ^ 3)
    have hraw : S = ⌊b * (d : ℝ) ^ 3⌋₊ := by
      dsimp [S, scaledShellDegree, b, shellB]
      congr 1
      push_cast
      rfl
    simpa [hraw] using h
  have hrS : r ≤ S + 1 := by
    have hb1 : 1 < b := by
      dsimp [b, shellB]
      linarith
    have hdr : (r : ℝ) < b * (d : ℝ) ^ 3 := by
      have hrle : (r : ℝ) ≤ (d : ℝ) := by
        dsimp [r]
        exact_mod_cast Nat.sub_le d 1
      have hdd3 : (d : ℝ) < b * (d : ℝ) ^ 3 := by
        have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
          calc
            (d : ℝ) = (d : ℝ) ^ 1 := by ring
            _ ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hdreal1 (by omega)
        exact hd3.trans_lt (lt_mul_of_one_lt_left (by positivity) hb1)
      exact hrle.trans_lt hdd3
    exact_mod_cast (hdr.trans hSlower).le
  have htLower : b' * (d : ℝ) ^ 3 ≤
      ((S + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hrS]
    have hgapD : 1 ≤ (b - b') * (d : ℝ) := by
      calc
        (1 : ℝ) = (b - b') * (b - b')⁻¹ := by
          rw [mul_inv_cancel₀ hdegreeGap.ne']
        _ ≤ (b - b') * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hlargeDegreeD hdegreeGap.le
    have hrle : (r : ℝ) ≤ (b - b') * (d : ℝ) ^ 3 := by
      have hrled : (r : ℝ) ≤ (d : ℝ) := by
        dsimp [r]
        exact_mod_cast Nat.sub_le d 1
      have hdle : (d : ℝ) ≤ (b - b') * (d : ℝ) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hgapD
          (show 0 ≤ (d : ℝ) ^ 2 by positivity)
        calc
          (d : ℝ) ≤ 1 * (d : ℝ) ^ 2 := by
            simpa using pow_le_pow_right₀ hdreal1 (by omega : 1 ≤ 2)
          _ ≤ ((b - b') * (d : ℝ)) * (d : ℝ) ^ 2 := by gcongr
          _ = (b - b') * (d : ℝ) ^ 3 := by ring
      exact hrled.trans hdle
    push_cast
    linarith
  have hSW : S + 1 ≤ W := by
    have hsmall' : (b + 1) * (1 + Real.log (d : ℝ)) < a' * (d : ℝ) := by
      have hbp : 0 < b + 1 := by positivity
      have := (div_lt_iff₀ hdreal).mp hsmallDegreeD
      have hmul := mul_lt_mul_of_pos_left this hbp
      field_simp [hbp.ne'] at hmul
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    have hcompare : (b + 1) * (d : ℝ) ^ 3 <
        a' * (d : ℝ) ^ 4 / (1 + Real.log (d : ℝ)) := by
      rw [lt_div_iff₀ hL]
      nlinarith
    have hSone : ((S + 1 : ℕ) : ℝ) ≤ (b + 1) * (d : ℝ) ^ 3 := by
      push_cast
      have hd3one : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hdreal1
      nlinarith
    exact_mod_cast hSone.trans_lt (hcompare.trans hWstrict) |>.le
  have hcoefficient : c * a * (d : ℝ) ≤ (r : ℝ) * b' := by
    have hgapD : b' ≤ (b' - c * a) * (d : ℝ) := by
      calc
        b' = (b' - c * a) * (b' / (b' - c * a)) := by
          field_simp [hdecayGap.ne']
        _ ≤ (b' - c * a) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hlargeDecayD hdecayGap.le
    have hrcast : (r : ℝ) = (d : ℝ) - 1 := by
      dsimp [r]
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      norm_num
    rw [hrcast]
    nlinarith only [hgapD]
  have hbadLog : Real.log 2 + Real.log (d : ℝ) ≤
      c * (1 + Real.log (d : ℝ)) := by
    have hcgap : 0 < c - 1 := by linarith
    have := (div_le_iff₀ hcgap).mp hlargeBadLogD
    linarith
  have hnumSmall : γ₁ * (1 + 1 / (2 * (d : ℝ))) ≤ γ₂ := by
    have hden : 0 < 2 * (γ₂ - γ₁) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlargeNumeratorD hden.le
    have hbase : γ₁ ≤ 2 * (γ₂ - γ₁) * (d : ℝ) := by
      calc
        γ₁ = (2 * (γ₂ - γ₁)) *
            (γ₁ / (2 * (γ₂ - γ₁))) := by
          field_simp [hden.ne']
        _ ≤ (2 * (γ₂ - γ₁)) * (d : ℝ) := hmul
    have hdiv : γ₁ / (2 * (d : ℝ)) ≤ γ₂ - γ₁ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hbase
    calc
      γ₁ * (1 + 1 / (2 * (d : ℝ))) =
          γ₁ + γ₁ / (2 * (d : ℝ)) := by ring
      _ ≤ γ₁ + (γ₂ - γ₁) := by gcongr
      _ = γ₂ := by ring
  have htri : ((d * (d - 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
    calc
      ((d * (d - 1) / 2 : ℕ) : ℝ) ≤
      ((d * (d - 1) : ℕ) : ℝ) / (2 : ℝ) := Nat.cast_div_le
      _ ≤ (d : ℝ) ^ 2 / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        nlinarith
  have hnumerator : γ₁ * (r : ℝ) *
      (((d ^ 3 + d * (d - 1) / 2 : ℕ) : ℝ)) ≤
        γ₂ * (d : ℝ) ^ 4 := by
    have hrle : (r : ℝ) ≤ (d : ℝ) := by
      dsimp [r]
      exact_mod_cast Nat.sub_le d 1
    have hN : (((d ^ 3 + d * (d - 1) / 2 : ℕ) : ℝ)) ≤
        (d : ℝ) ^ 3 + (d : ℝ) ^ 2 / 2 := by
      push_cast
      simpa using add_le_add_left htri ((d : ℝ) ^ 3)
    calc
      γ₁ * (r : ℝ) *
          (((d ^ 3 + d * (d - 1) / 2 : ℕ) : ℝ)) ≤
          γ₁ * (d : ℝ) *
            ((d : ℝ) ^ 3 + (d : ℝ) ^ 2 / 2) := by gcongr
      _ = (γ₁ * (1 + 1 / (2 * (d : ℝ)))) * (d : ℝ) ^ 4 := by
        field_simp
      _ ≤ γ₂ * (d : ℝ) ^ 4 := by gcongr
  have hratioLog : Real.log 2 + γ₂ * (1 + Real.log (d : ℝ)) ≤
      β * Real.log (d : ℝ) := by
    have hgap : 0 < β - γ₂ := hexponentGap
    have := (div_le_iff₀ hgap).mp hlargeRatioLogD
    linarith
  constructor
  · exact badTupleEstimate hθ hd hSW hrS htLower hWupper
      hcoefficient hbadLog
  · exact shellRatioEstimate hθ hθ₁ hd hWlower hnumerator hratioLog

theorem exists_scaledShellThreshold
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      2 * ((d - 1) *
          (scaledShellWeight θ d - (scaledShellDegree θ d + 1) +
            (d - 1)) ^ (d - 1)) ≤
          scaledShellWeight θ d ^ (d - 1) ∧
      2 * (scaledShellWeight θ d + d ^ 3 + d * (d - 1) / 2) ^ (d - 1) ≤
          scaledShellFactor θ d *
            scaledShellWeight θ d ^ (d - 1) :=
  eventually_atTop.mp (eventually_scaledShell_discreteHypotheses hθ hθ₁)

theorem scaledShell_cardinality_bound
    {θ : ℝ} {d : ℕ}
    (hbad :
      2 * ((d - 1) *
          (scaledShellWeight θ d - (scaledShellDegree θ d + 1) +
            (d - 1)) ^ (d - 1)) ≤
        scaledShellWeight θ d ^ (d - 1))
    (hratio :
      2 * (scaledShellWeight θ d + d ^ 3 + d * (d - 1) / 2) ^ (d - 1) ≤
        scaledShellFactor θ d * scaledShellWeight θ d ^ (d - 1)) :
    scaledExponentCount d (scaledShellWeight θ d + d ^ 3) ≤
      scaledShellFactor θ d *
        goodScaledExponentCount d
          (scaledShellWeight θ d) (scaledShellDegree θ d) := by
  exact scaledExponentCount_shell_le_mul_goodScaledExponentCount
    d (scaledShellWeight θ d) (scaledShellDegree θ d) (d ^ 3)
      (scaledShellFactor θ d) hbad hratio

theorem eventually_scaledShell_cardinality_bound
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∀ᶠ d : ℕ in atTop,
      scaledExponentCount d (scaledShellWeight θ d + d ^ 3) ≤
        scaledShellFactor θ d *
          goodScaledExponentCount d
            (scaledShellWeight θ d) (scaledShellDegree θ d) := by
  filter_upwards [eventually_scaledShell_discreteHypotheses hθ hθ₁] with d hd
  exact scaledShell_cardinality_bound hd.1 hd.2

theorem exists_scaledShellThreshold_for_roundedParameters
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ d₀ : ℕ, ∀ ε : ℝ, 0 < ε →
      d₀ ≤ derivativeOrder ε θ →
      2 * ((derivativeOrder ε θ - 1) *
          (interpolationWeightBudget ε θ -
              (higherJetDegreeBudget ε θ + 1) +
            (derivativeOrder ε θ - 1)) ^
              (derivativeOrder ε θ - 1)) ≤
          interpolationWeightBudget ε θ ^
            (derivativeOrder ε θ - 1) ∧
      2 * (interpolationWeightBudget ε θ + multiplicity ε θ +
          derivativeOrder ε θ * (derivativeOrder ε θ - 1) / 2) ^
            (derivativeOrder ε θ - 1) ≤
          scaledShellFactor θ (derivativeOrder ε θ) *
            interpolationWeightBudget ε θ ^
              (derivativeOrder ε θ - 1) ∧
      scaledExponentCount (derivativeOrder ε θ)
          (interpolationWeightBudget ε θ + multiplicity ε θ) ≤
        scaledShellFactor θ (derivativeOrder ε θ) *
          goodScaledExponentCount (derivativeOrder ε θ)
            (interpolationWeightBudget ε θ)
            (higherJetDegreeBudget ε θ) ∧
      (scaledShellFactor θ (derivativeOrder ε θ) : ℝ) ≤
        2 * (derivativeOrder ε θ : ℝ) ^ scaledShellExponent θ := by
  obtain ⟨d₀, hd₀⟩ := exists_scaledShellThreshold hθ hθ₁
  refine ⟨d₀, fun ε hε hd ↦ ?_⟩
  let d := derivativeOrder ε θ
  have hp := hd₀ d hd
  have hbad := hp.1
  have hratio := hp.2
  have hcount := scaledShell_cardinality_bound hbad hratio
  have hfactor := scaledShellFactor_cast_le_two_rpow hθ hθ₁
    (show 1 ≤ d from derivativeOrder_pos θ hε)
  dsimp [d] at hbad hratio hcount hfactor
  simpa [multiplicity] using And.intro hbad <|
    And.intro hratio <| And.intro hcount hfactor

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

open Filter

@[simp] theorem scaledShellWeight_eq_interpolationWeightBudgetAt
    (θ : ℝ) (d : ℕ) :
    scaledShellWeight θ d = interpolationWeightBudgetAt θ d := by
  simp [scaledShellWeight, interpolationWeightBudgetAt, multiplicityAt]

@[simp] theorem scaledShellDegree_eq_higherJetDegreeBudgetAt
    (θ : ℝ) (d : ℕ) :
    scaledShellDegree θ d = higherJetDegreeBudgetAt θ d := by
  simp [scaledShellDegree, higherJetDegreeBudgetAt, multiplicityAt]

theorem half_unroundedAmbient_le_ambientDimension_sub_one_of_two_le_order
    {ε θ : ℝ} {d n : ℕ} (hd2 : 2 ≤ d)
    (hdK : d < ambientDimension ε θ n) :
    ((1 - θ) * ε * (n : ℝ)) / 2 ≤
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) := by
  have hK3 : 3 ≤ ambientDimension ε θ n := by omega
  have hK1 : 1 ≤ ambientDimension ε θ n := hK3.trans' (by omega)
  have hround :
      (1 - θ) * ε * (n : ℝ) < (ambientDimension ε θ n : ℝ) + 1 := by
    simpa [ambientDimension] using
      (Nat.lt_floor_add_one ((1 - θ) * ε * (n : ℝ)))
  rw [Nat.cast_sub hK1]
  have hK3_real : (3 : ℝ) ≤ ambientDimension ε θ n := by exact_mod_cast hK3
  linarith

theorem half_rate_le_ambientDimension_sub_one_div_of_two_le_order
    {ε θ : ℝ} {d n : ℕ} (hd2 : 2 ≤ d)
    (hdK : d < ambientDimension ε θ n) :
    (1 - θ) * ε / 2 ≤
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn : 0 < n := blockLength_pos_of_order_lt_ambientDimension hdK
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn_real]
  have hhalf :=
    half_unroundedAmbient_le_ambientDimension_sub_one_of_two_le_order hd2 hdK
  nlinarith

theorem rankSavingExponent_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < rankSavingExponent θ := by
  unfold rankSavingExponent
  positivity

theorem exists_freeOrderRankThreshold
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      1 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) *
        (d : ℝ) ^ rankSavingExponent θ := by
  have hcoefficient :
      0 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) := by
    positivity
  have hpower :
      Tendsto (fun d : ℕ => (d : ℝ) ^ rankSavingExponent θ)
        atTop atTop :=
    (tendsto_rpow_atTop (rankSavingExponent_pos hθ)).comp
      tendsto_natCast_atTop_atTop
  have hproduct :
      Tendsto
        (fun d : ℕ =>
          ((θ ^ 3 / 262144) * ((1 - θ) * ε / 2)) *
            (d : ℝ) ^ rankSavingExponent θ)
        atTop atTop :=
    hpower.const_mul_atTop hcoefficient
  exact eventually_atTop.mp
    (hproduct.eventually (eventually_gt_atTop (1 : ℝ)))

theorem freeOrder_rank_comparison
    {ε θ : ℝ} {d n : ℕ}
    (hθ : 0 < θ) (hd2 : 2 ≤ d)
    (hdK : d < ambientDimension ε θ n)
    (hlarge :
      1 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) *
        (d : ℝ) ^ rankSavingExponent θ) :
    1 < (θ ^ 3 / 262144) *
      (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (d : ℝ) ^ rankSavingExponent θ := by
  have hratio :=
    half_rate_le_ambientDimension_sub_one_div_of_two_le_order hd2 hdK
  calc
    1 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) *
        (d : ℝ) ^ rankSavingExponent θ := hlarge
    _ ≤ (θ ^ 3 / 262144) *
        (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (d : ℝ) ^ rankSavingExponent θ := by
      gcongr

end RSListDecoding
end
end


