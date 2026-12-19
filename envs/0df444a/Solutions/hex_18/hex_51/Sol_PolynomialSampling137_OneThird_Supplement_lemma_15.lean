-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T04:31:32.121185+00:00
-- url     : https://prove2.me/submissions/793fdddb-e4f1-4f31-9680-0a5732e989c1

import Definitions.hex_14.hex_a2.Def_PolynomialSampling137_OneThird_Supplement_FlatSources

noncomputable section
open PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement
open Finset MvPolynomial
namespace Interp84
variable {k d : ℕ}
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) (ZMod 2)
def pt (S : Finset (Fin k)) : Word k := fun i => if i ∈ S then 1 else 0

def basis (S : Finset (Fin k)) : Poly k := ∏ i ∈ S, X i
lemma diag (S : Finset (Fin k)) : eval (pt S) (basis S) = 1 := by
  rw [basis,map_prod]
  exact prod_eq_one fun i hi => by simp [pt,hi]
lemma off {S T : Finset (Fin k)} (h : ¬ S ⊆ T) : eval (pt T) (basis S) = 0 := by
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
  rw [basis,map_prod]
  exact prod_eq_zero hi (by simp [pt,hn])

lemma interpolate (A : Finset (Finset (Fin k))) (small : ∀ S ∈ A, S.card ≤ d)
    (v : Finset (Fin k) → ZMod 2) :
    ∃ p : Poly k, p.totalDegree ≤ d ∧ (∀ i, degreeOf i p ≤ 1) ∧
      ∀ S ∈ A, eval (pt S) p = v S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨S,hs,hm⟩ := exists_max_image A Finset.card h
      obtain ⟨p,hp,hq,he⟩ := ih (A.erase S) (erase_ssubset hs)
        (fun T ht => small T (mem_of_mem_erase ht))
      let a := v S - eval (pt S) p
      refine ⟨p + C a * basis S, (totalDegree_add _ _).trans (max_le hp ?_),
        fun i => (degreeOf_add_le i _ _).trans (max_le (hq i) ?_),?_⟩
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_C,zero_add]
        refine (totalDegree_finsetProd S (fun i => (X i : Poly k))).trans ?_
        simpa [totalDegree_X] using small S hs
      · apply (degreeOf_C_mul_le _ _ _).trans
        refine (degreeOf_prod_le i S (fun j => (X j : Poly k))).trans ?_
        simp [degreeOf_X]
        split <;> simp
      · intro T ht
        rw [map_add,map_mul,eval_C]
        by_cases e : T = S
        · subst T
          rw [diag,mul_one]
          exact add_sub_cancel _ _
        · have ns : ¬ S ⊆ T := fun hst => e (eq_of_subset_of_card_le hst (hm T ht)).symm
          rw [off ns,mul_zero,add_zero,he T (mem_erase.mpr ⟨e,ht⟩)]
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0,by simp,by simp,by simp⟩

def ball (k d : ℕ) : Finset (Finset (Fin k)) :=
  (range (min k d + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))

lemma size : (ball k d).card = MonomialCount k d := by
  unfold ball MonomialCount
  rw [card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma bound : ∀ S ∈ ball k d, S.card ≤ d := by
  intro S hs
  obtain ⟨j,hj,hS⟩ := mem_biUnion.mp hs
  rw [(mem_powersetCard.mp hS).2]
  exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right _ _)

lemma fit {N : ℕ} (v : Finset (Fin k) → Word N) :
    ∃ Q : Word k → Word N, MapDegreeLE d Q ∧ ∀ S ∈ ball k d, Q (pt S) = v S := by
  choose p hp hq he using fun i : Fin N =>
    interpolate (ball k d) bound (fun S => v S i)
  refine ⟨fun x i => eval x (p i),?_,?_⟩
  · intro i
    exact ⟨p i,hp i,fun m hm j => degreeOf_le_iff.mp (hq i j) m hm,fun _ => rfl⟩
  · intro S hS
    exact funext fun i => he i S hS

lemma point {N : ℕ} (Q : Word k → Word N) (x : Word k) :
    ((2:ℝ)^k)⁻¹ ≤ samplerMass Q (Q x) := by
  unfold samplerMass uniformAverage
  rw [show Fintype.card (Word k) = 2^k by simp [Word,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat,← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans (by simp : (1:ℝ) ≤ if Q x = Q x then 1 else 0)
    (single_le_sum (f := fun y => if Q y = Q x then (1:ℝ) else 0)
      (fun y _ => by split <;> norm_num) (mem_univ x))

end Interp84
open Interp84

theorem solution {N : ℕ} (k d : ℕ) (π : Word N → ℝ) (hπ : Flat k π) :
    BinomialTail k d ≤ BestOverlap d π := by
  classical
  obtain ⟨T,hT,rfl⟩ := hπ
  let e : Finset (Fin k) ≃ ↥T := Fintype.equivOfCardEq (by simp [hT])
  let v := fun S => (e S).val
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨Q,hQ,he⟩ := fit (d := d) v
  let U := (ball k d).image v
  have hU : U.card = MonomialCount k d := (card_image_of_injective _ inj).trans size
  have hi (y : Word N) (hy : y ∈ U) :
      ((2:ℝ)^k)⁻¹ ≤ min (samplerMass Q y) (UniformOn T y) := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hy
    apply le_min
    · rw [← he S hS]
      exact point Q _
    · simp [UniformOn,show v S ∈ T from (e S).property,hT]
  have hn (y : Word N) : 0 ≤ min (samplerMass Q y) (UniformOn T y) := by
    apply le_min
    · unfold samplerMass uniformAverage
      exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
    · unfold UniformOn
      split <;> positivity
  calc
    BinomialTail k d = ∑ _y ∈ U, ((2:ℝ)^k)⁻¹ := by
      rw [BinomialTail,sum_const,hU,nsmul_eq_mul,zpow_neg,zpow_natCast,mul_comm]
    _ ≤ ∑ y ∈ U, min (samplerMass Q y) (UniformOn T y) := sum_le_sum hi
    _ ≤ overlap (samplerMass Q) (UniformOn T) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hn y)
    _ ≤ BestOverlap d (UniformOn T) := by
      unfold BestOverlap
      apply le_csSup _ (show overlap (samplerMass Q) (UniformOn T) ∈
        {w | ∃ μ ∈ PolySources d N, w = overlap μ (UniformOn T)} from
          ⟨samplerMass Q,⟨k,Q,hQ,rfl⟩,rfl⟩)
      refine ⟨∑ y, UniformOn T y,?_⟩
      rintro _ ⟨μ,_,rfl⟩
      exact sum_le_sum fun y _ => min_le_right _ _

end
