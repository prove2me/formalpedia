-- Prove2me | solution 1 for Romaniv2026ClearRings.groupRing_localization_clear
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:39:43.20517+00:00
-- url     : https://prove2.me/submissions/18bd8b4b-040d-47ba-9f09-a7f4689b2067

import Theorems.hex_17.hex_7b.Thm_Romaniv2026ClearRings_isUnitRegular_iff_unit_mul_idem

/-!
O. Romaniv, arXiv:2612.09557v1, Theorem 5.2(ii).
Average over a complement to the Sylow subgroup. This gives one proof
for all primes, including two.
-/
open Romaniv2026ClearRings IsLocalRing

namespace ClearGroupAlgebra

private lemma unit_of_residues {A : Type} [CommRing A] {a : A}
    (h : ∀ M : Ideal A, M.IsMaximal → Ideal.Quotient.mk M a ≠ 0) : IsUnit a := by
  by_contra hn
  obtain ⟨M, hM, ha⟩ := exists_max_ideal_of_mem_nonunits hn
  exact h M hM (Ideal.Quotient.eq_zero_iff_mem.mpr ha)

/-- For a fixed idempotent f choose the multiplying unit simultaneously
in all residue fields. -/
private lemma crt {A : Type} [CommRing A] (hs : IsSemilocal A)
    (x f : A) (hf : IsIdempotentElem f)
    (hw : ∀ M : Ideal A, M.IsMaximal → ∃ w : A, Ideal.Quotient.mk M w ≠ 0 ∧
      Ideal.Quotient.mk M x ≠ Ideal.Quotient.mk M w * Ideal.Quotient.mk M f) :
    IsClear x := by
  classical
  let T := {M : Ideal A // M.IsMaximal}
  have : Finite T := hs.to_subtype
  have hc : Pairwise (Function.onFun IsCoprime fun m : T => m.val) :=
    fun m n h => Ideal.isCoprime_iff_sup_eq.mpr
      (m.property.coprime_of_ne n.property fun e => h (Subtype.ext e))
  choose w hw₁ hw₂ using fun m : T => hw m.val m.property
  obtain ⟨u, hu⟩ := Ideal.exists_forall_sub_mem_ideal hc w
  have hu₁ : IsUnit u := by
    apply unit_of_residues
    intro M hM
    rw [Ideal.Quotient.eq.mpr (hu ⟨M, hM⟩)]
    exact hw₁ ⟨M, hM⟩
  have hu₂ : IsUnit (x - u * f) := by
    apply unit_of_residues
    intro M hM
    rw [map_sub, map_mul, Ideal.Quotient.eq.mpr (hu ⟨M, hM⟩)]
    exact sub_ne_zero.mpr (hw₂ ⟨M, hM⟩)
  exact ⟨u * f, x - u * f,
    (isUnitRegular_iff_unit_mul_idem _).mpr ⟨f, u, hf, hu₁, rfl⟩,
    hu₂, by abel⟩

variable {R G : Type} [CommRing R] [CommGroup G]
open MonoidAlgebra

private lemma average (H : Subgroup G) [Finite H]
    (hu : IsUnit (Nat.card H : MonoidAlgebra R G)) :
    ∃ e : MonoidAlgebra R G, IsIdempotentElem e ∧
      (∀ h ∈ H, of R G h * e = e) ∧
      (∀ M : Ideal (MonoidAlgebra R G), (∀ g, Ideal.Quotient.mk M (of R G g) = 1) →
        Ideal.Quotient.mk M e = 1) := by
  classical
  let _ := Fintype.ofFinite H
  let S := ∑ h : H, of R G h.val
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  let e := u * S
  have he (h : G) (hh : h ∈ H) : of R G h * e = e := by
    have hm : of R G h * S = S := by
      unfold S
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ fun k =>
        (map_mul (of R G) h k.val).symm
    rw [show e = u * S from rfl, mul_left_comm, hm]
  refine ⟨e, ?_, he, ?_⟩
  · have hS : S * e = (Nat.card H : MonoidAlgebra R G) * e := by
      unfold S
      rw [Finset.sum_mul]
      simp_rw [fun h : H => he h.val h.property]
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    change (u * S) * e = e
    rw [mul_assoc, hS, ← mul_assoc, hu, one_mul]
  · intro M hM
    have hS : Ideal.Quotient.mk M S = Ideal.Quotient.mk M (Nat.card H : MonoidAlgebra R G) := by
      unfold S
      rw [map_sum, map_natCast]
      simp_rw [hM]
      simp [Nat.card_eq_fintype_card]
    unfold e
    rw [map_mul, hS, ← map_mul, hu, map_one]

private lemma trivial_on_group (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (H : Subgroup G) (hPH : P.toSubgroup.IsComplement' H)
    (e : MonoidAlgebra R G) (he : ∀ h ∈ H, of R G h * e = e)
    (M : Ideal (MonoidAlgebra R G)) [M.IsMaximal]
    (hp : (p : MonoidAlgebra R G) ∈ M) (hne : Ideal.Quotient.mk M e ≠ 0) :
    ∀ g, Ideal.Quotient.mk M (of R G g) = 1 := by
  let π := Ideal.Quotient.mk M
  let : CharP (MonoidAlgebra R G ⧸ M) p := (CharP.charP_iff_prime_eq_zero
    (Fact.out : p.Prime)).mpr (by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr hp
      rwa [map_natCast] at this)
  intro g
  have hg : g ∈ P.toSubgroup ⊔ H := by rw [hPH.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hg
  have h₁ : π (of R G a) = 1 := by
    obtain ⟨k, hk⟩ := P.isPGroup' (⟨a, ha⟩ : P.toSubgroup)
    have hpow : a ^ p ^ k = 1 := congrArg Subtype.val hk
    have hzero : (π (of R G a) - 1) ^ p ^ k = 0 := by
      rw [sub_pow_char_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
  have h₂ : π (of R G b) = 1 := by
    apply mul_right_cancel₀ hne
    rw [← map_mul, he b hb, one_mul]
  rw [map_mul, map_mul, h₁, h₂, one_mul]

private lemma via_augmentation (M : Ideal (MonoidAlgebra R G))
    (h : ∀ g, Ideal.Quotient.mk M (of R G g) = 1) (x : MonoidAlgebra R G) :
    Ideal.Quotient.mk M x =
      Ideal.Quotient.mk M (algebraMap R _ (lift R R G 1 x)) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [h, lift_of]; change 1 = Ideal.Quotient.mk M (algebraMap R _ 1); rw [map_one, map_one]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]
  | smul r x hx =>
    rw [map_smul (lift R R G 1), smul_eq_mul, Algebra.smul_def, map_mul, hx, map_mul, map_mul]

/-- The nonzero residue of the average detects the augmentation character. -/
private lemma local_group (R : Type) [CommRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ maximalIdeal R)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R)) (G : Type) [CommGroup G] [Finite G] :
    IsClearRing (MonoidAlgebra R G) := by
  classical
  have hs : IsSemilocal (MonoidAlgebra R G) := by
    refine (Algebra.QuasiFinite.finite_primesOver (S := MonoidAlgebra R G)
      (maximalIdeal R)).subset ?_
    intro M hM
    change M.IsMaximal at hM
    exact ⟨hM.isPrime, (Ideal.liesOver_iff M _).mpr
      (eq_maximalIdeal (Ideal.IsMaximal.under R M)).symm⟩
  let P : Sylow p G := Classical.arbitrary _
  obtain ⟨H, hPH⟩ := Subgroup.exists_right_complement'_of_coprime P.card_coprime_index
  have hc : ¬p ∣ Nat.card H := by rw [← hPH.symm.index_eq_card]; exact P.not_dvd_index
  have hunit : IsUnit (Nat.card H : MonoidAlgebra R G) := by
    simpa only [map_natCast] using (hu _ hc).map (algebraMap R (MonoidAlgebra R G))
  obtain ⟨e, he, heH, he₁⟩ := average H hunit
  intro x
  let a := lift R R G 1 x
  let f := if a ∈ maximalIdeal R then (1 : MonoidAlgebra R G) else 1 - e
  have hf : IsIdempotentElem f := by
    unfold f
    split
    · exact IsIdempotentElem.one
    · exact he.one_sub
  apply crt hs x f hf
  intro M hM
  let π := Ideal.Quotient.mk M
  have hres (r : R) : π (algebraMap R _ r) = 0 ↔ r ∈ maximalIdeal R := by
    rw [← eq_maximalIdeal (Ideal.IsMaximal.under R M), Ideal.mem_under]
    exact Ideal.Quotient.eq_zero_iff_mem
  by_cases hzero : π e = 0
  · have hfone : π f = 1 := by
      unfold f
      split <;> simp only [map_one, map_sub, hzero, sub_zero]
    by_cases hx : π x = 1
    · obtain ⟨g, hg⟩ : ∃ g, π (of R G g) ≠ 1 := by
        by_contra! h
        exact zero_ne_one (hzero.symm.trans (he₁ M h))
      refine ⟨of R G g, ?_, ?_⟩
      · exact ((Group.isUnit g).map (of R G) |>.map π).ne_zero
      · rw [hx, hfone, mul_one]
        exact hg.symm
    · exact ⟨1, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul, hfone]; exact hx⟩
  · have hpM : (p : MonoidAlgebra R G) ∈ M := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_natCast] using (hres p).mpr hp
    have hg := trivial_on_group p P H hPH e heH M hpM hzero
    have hex : π e = 1 := he₁ M hg
    have hx : π x = 0 ↔ a ∈ maximalIdeal R := by
      rw [via_augmentation M hg]
      exact hres a
    refine ⟨1, by rw [map_one]; exact one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    unfold f
    split_ifs with ha
    · rw [map_one, hx.mpr ha]
      exact zero_ne_one
    · rw [map_sub, map_one, hex, sub_self]
      exact mt hx.mp ha

end ClearGroupAlgebra

theorem solution (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsPrime]
    (G : Type) [CommGroup G] [Finite G] :
    IsClearRing (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) := by
  let I := Ideal.span {(p : ℤ)}
  let R := Localization.AtPrime I
  have hmem (n : ℕ) : (n : R) ∈ maximalIdeal R ↔ p ∣ n := by
    have ht := IsLocalization.AtPrime.to_map_mem_maximal_iff R I (n : ℤ)
    rw [map_natCast] at ht
    exact ht.trans (Ideal.mem_span_singleton.trans Int.natCast_dvd_natCast)
  exact ClearGroupAlgebra.local_group R p ((hmem p).mpr (dvd_refl _))
    (fun n hn => notMem_maximalIdeal.mp (mt (hmem n).mp hn)) G
