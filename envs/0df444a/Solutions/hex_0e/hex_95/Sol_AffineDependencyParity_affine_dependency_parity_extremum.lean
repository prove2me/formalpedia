-- Prove2me | solution 1 for AffineDependencyParity.affine_dependency_parity_extremum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T23:27:59.698225+00:00
-- url     : https://prove2.me/submissions/023e4252-809b-426b-89c6-dee78ccb89d3

import Definitions.hex_03.hex_02.Def_T69P05AffineParity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Order


noncomputable section

namespace AffineDependencyParity

def affineEvaluation {ell M : ℕ} (x : Fin M → Point ell) :
    (Point ell × ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) where
  toFun z := fun i => (∑ j, z.1 j * x i j) + z.2
  map_add' u v := by
    funext i
    simp [Finset.sum_add_distrib, add_mul, add_assoc, add_left_comm, add_comm]
  map_smul' r u := by
    funext i
    simp [Finset.mul_sum, mul_assoc, mul_add]


def dependencyPairing {M : ℕ} (D : Finset (Fin M)) :
    (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun w := ∑ i, DependencyVector D i * w i
  map_add' u v := by
    simp [Finset.sum_add_distrib, mul_add, add_comm, add_left_comm, add_assoc]
  map_smul' r u := by
    simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

theorem affineEvaluation_injective {ell M : ℕ} (x : Fin M → Point ell)
    (hM : M = ell + 2) (hSpan : AffinelySpans x) :
    Function.Injective (affineEvaluation x) := by
  intro u v huv
  have hzero : affineEvaluation x (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hcoord (i : Fin M) :
      (∑ j, (u.1 j - v.1 j) * x i j) + (u.2 - v.2) = 0 := by
    simpa [affineEvaluation] using congrFun hzero i
  have hcoeff : u.1 = v.1 := by
    by_contra hne
    have hne0 : ∃ k, (u.1 - v.1) k ≠ 0 := by
      by_contra h
      apply hne
      funext k
      have hk : (u.1 - v.1) k = 0 := by
        by_contra hk
        exact h ⟨k, hk⟩
      exact sub_eq_zero.mp hk
    obtain ⟨k, hk⟩ := hne0
    obtain ⟨i, j, hsep⟩ := hSpan (u.1 - v.1) ⟨k, hk⟩
    have hvalues :
        (∑ t, (u.1 t - v.1 t) * x i t) =
        (∑ t, (u.1 t - v.1 t) * x j t) := by
      exact add_right_cancel (hcoord i |>.trans (hcoord j).symm)
    have hsep0 :
        (∑ t, (u.1 t - v.1 t) * (x i t - x j t)) = 0 := by
      calc
        _ = ∑ t, ((u.1 t - v.1 t) * x i t -
            (u.1 t - v.1 t) * x j t) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [mul_sub]
        _ = (∑ t, (u.1 t - v.1 t) * x i t) -
            (∑ t, (u.1 t - v.1 t) * x j t) := by
          rw [Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hvalues
    exact hsep hsep0
  have hMpos : 0 < M := by omega
  have hlast : u.2 - v.2 = 0 := by
    have h := hcoord ⟨0, hMpos⟩
    simpa [hcoeff] using h
  apply sub_eq_zero.mp
  apply Prod.ext
  · exact sub_eq_zero.mpr hcoeff
  · exact hlast
theorem affineEvaluation_range_le_dependencyKer {ell M : ℕ}
    (x : Fin M → Point ell) (D : Finset (Fin M))
    (hDependency : IsAffineDependency x (DependencyVector D)) :
    LinearMap.range (affineEvaluation x) ≤ LinearMap.ker (dependencyPairing D) := by
  rintro w ⟨z, rfl⟩
  apply LinearMap.mem_ker.mpr
  change (∑ i, DependencyVector D i *
    ((∑ j, z.1 j * x i j) + z.2)) = 0
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hconstant :
      (∑ i, DependencyVector D i * z.2) =
        (∑ i, DependencyVector D i) * z.2 := by
    rw [Finset.sum_mul]
  rw [hconstant, hDependency.1, zero_mul, add_zero]
  have hmain :
      (∑ i, DependencyVector D i * (∑ j, z.1 j * x i j)) =
        ∑ j, z.1 j * (∑ i, DependencyVector D i * x i j) := by
    calc
      _ = ∑ i, ∑ j, (DependencyVector D i * z.1 j) * x i j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = ∑ j, ∑ i, z.1 j * (DependencyVector D i * x i j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = ∑ j, z.1 j * (∑ i, DependencyVector D i * x i j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
  rw [hmain]
  simp [hDependency.2]

theorem affineEvaluation_range_eq_dependencyKer {ell M : ℕ}
    (x : Fin M → Point ell) (D : Finset (Fin M))
    (hM : M = ell + 2) (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D)) :
    LinearMap.range (affineEvaluation x) = LinearMap.ker (dependencyPairing D) := by
  let A := affineEvaluation x
  let B := dependencyPairing D
  have hAi : Function.Injective A := affineEvaluation_injective x hM hSpan
  have hAker : LinearMap.ker A = ⊥ := LinearMap.ker_eq_bot.mpr hAi
  have hArank : Module.finrank (ZMod 2) (LinearMap.range A) = ell + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    rw [hAker, finrank_bot] at h
    simpa [A, Module.finrank_prod, Module.finrank_pi] using h
  obtain ⟨i, hi⟩ := hNonzero
  have hbase : B (Pi.single i ((DependencyVector D i)⁻¹)) = 1 := by
    simp [B, dependencyPairing, Pi.single_apply, Finset.sum_ite_eq', hi]
  have hBsurj : Function.Surjective B := by
    intro q
    refine ⟨q • (Pi.single i ((DependencyVector D i)⁻¹)), ?_⟩
    rw [map_smul, hbase]
    simp
  have hBker : Module.finrank (ZMod 2) (LinearMap.ker B) = M - 1 := by
    have hBrange : LinearMap.range B = ⊤ := LinearMap.range_eq_top.mpr hBsurj
    have h := LinearMap.finrank_range_add_finrank_ker B
    rw [hBrange, finrank_top, Module.finrank_pi] at h
    have h' : 1 + Module.finrank (ZMod 2) (LinearMap.ker B) = M := by
      simpa [B, dependencyPairing] using h
    omega
  have hle :
      LinearMap.range A ≤ LinearMap.ker B :=
    affineEvaluation_range_le_dependencyKer x D hDependency
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [hArank, hBker, hM]
  omega

theorem affine_representation_of_dependency_orthogonality
    {ell M : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hM : M = ell + 2) (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D))
    (w : Fin M → ZMod 2)
    (hw : (∑ i, if i ∈ D then w i else 0) = 0) :
    ∃ a : Point ell, ∃ b : ZMod 2,
      ∀ i, (∑ j, a j * x i j) + b = w i := by
  have hp : dependencyPairing D w = 0 := by
    simpa [dependencyPairing, DependencyVector] using hw
  have hwker : w ∈ LinearMap.ker (dependencyPairing D) :=
    LinearMap.mem_ker.mpr hp
  have hwrange : w ∈ LinearMap.range (affineEvaluation x) := by
    rw [affineEvaluation_range_eq_dependencyKer x D hM hSpan
      hDependency hNonzero]
    exact hwker
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hwrange
  refine ⟨z.1, z.2, ?_⟩
  intro i
  exact congrFun hz i

theorem affine_representation_nonconstant
    {ell M : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hM : M = ell + 2) (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D))
    (w : Fin M → ZMod 2)
    (hw : (∑ i, if i ∈ D then w i else 0) = 0)
    (hNonconstant : ∃ i j, w i ≠ w j) :
    ∃ a : Point ell, NonzeroTest ell a ∧ ∃ b : ZMod 2,
      ∀ i, (∑ j, a j * x i j) + b = w i := by
  obtain ⟨a, b, hrep⟩ :=
    affine_representation_of_dependency_orthogonality x D hM hSpan
      hDependency hNonzero w hw
  have htest : NonzeroTest ell a := by
    by_contra hn
    have ha : a = 0 := by
      funext j
      by_contra hj
      exact hn ⟨j, hj⟩
    obtain ⟨i, j, hij⟩ := hNonconstant
    have hi : b = w i := by simpa [ha] using hrep i
    have hj : b = w j := by simpa [ha] using hrep j
    exact hij (hi.symm.trans hj)
  exact ⟨a, htest, b, hrep⟩

/-- The affine-dependency equation forces the support size to be even. -/
theorem dependency_support_card_even {ell M : ℕ} (x : Fin M → Point ell)
    (D : Finset (Fin M))
    (hDependency : IsAffineDependency x (DependencyVector D)) : Even D.card := by
  have hsum : (∑ i, DependencyVector D i) = 0 := hDependency.1
  have hcard : (D.card : ZMod 2) = 0 := by
    simpa [DependencyVector, Finset.sum_boole] using hsum
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff D.card 2).mp hcard)

/-- A nonzero dependency support is nonempty; combined with parity it has at
least two points. -/
theorem dependency_support_card_ge_two {ell M : ℕ} (x : Fin M → Point ell)
    (D : Finset (Fin M))
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D)) : 2 ≤ D.card := by
  obtain ⟨i, hi⟩ := hNonzero
  have hiD : i ∈ D := by
    by_contra h
    apply hi
    simp [DependencyVector, h]
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨i, hiD⟩
  obtain ⟨k, hk⟩ := dependency_support_card_even x D hDependency
  omega

theorem dependency_support_card_ge_four {ell M : ℕ} (x : Fin M → Point ell)
    (D : Finset (Fin M)) (hDistinct : Function.Injective x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D)) : 4 ≤ D.card := by
  have hge2 := dependency_support_card_ge_two x D hDependency hNonzero
  have hne2 : D.card ≠ 2 := by
    intro hcard
    obtain ⟨i, j, hij, hD⟩ := Finset.card_eq_two.mp hcard
    have heq : x i = x j := by
      funext t
      have hcoord := hDependency.2 t
      rw [hD] at hcoord
      simp only [DependencyVector, Finset.mem_insert, Finset.mem_singleton,
        ite_mul, one_mul, zero_mul] at hcoord
      have hsplit (k : Fin M) :
          (if k = i ∨ k = j then x k t else 0) =
            (if k = i then x i t else 0) + (if k = j then x j t else 0) := by
        by_cases hki : k = i
        · subst k
          simp [hij]
        · by_cases hkj : k = j
          · subst k
            simp [hki]
          · simp [hki, hkj]
      have hsum : x i t + x j t = 0 := by
        have hrewrite :
            (∑ k : Fin M, if k = i ∨ k = j then x k t else 0) =
              x i t + x j t := by
          calc
            _ = ∑ k : Fin M,
                ((if k = i then x i t else 0) + (if k = j then x j t else 0)) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hsplit k
            _ = x i t + x j t := by
              simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hrewrite] at hcoord
        exact hcoord
      have hneg : x i t = -x j t := (add_eq_zero_iff_eq_neg).mp hsum
      simpa using hneg
    exact hij (hDistinct heq)
  have heven := dependency_support_card_even x D hDependency
  rcases heven with ⟨k, hk⟩
  omega
end AffineDependencyParity




namespace AffineDependencyParity

/-- Summing every ordered distinct pair converts pair-mass lower bounds to a
lower bound on total mass. -/
theorem pair_sum_lower {α : Type*} [DecidableEq α] (D : Finset α) (p : α → ℝ) (t : ℝ)
    (hcard : 2 ≤ D.card)
    (hpair : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → t ≤ p i + p j) :
    (D.card : ℝ) * t / 2 ≤ ∑ i ∈ D, p i := by
  let r : ℝ := D.card
  let s : ℝ := ∑ i ∈ D, p i
  have hnat : 1 ≤ D.card := by omega
  have hr : 1 < r := by
    dsimp [r]
    exact_mod_cast (show 1 < D.card by omega)
  have hpairSum :
      (∑ i ∈ D, ∑ j ∈ D.erase i, t) ≤
        ∑ i ∈ D, ∑ j ∈ D.erase i, (p i + p j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    exact hpair i hi j hj'.2 hj'.1.symm
  have hleft : (∑ i ∈ D, ∑ j ∈ D.erase i, t) = r * (r - 1) * t := by
    have hinner (i : α) (hi : i ∈ D) :
        (∑ j ∈ D.erase i, t) = (r - 1) * t := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
        Nat.cast_sub hnat]
      simp [r]
    calc
      _ = ∑ _i ∈ D, (r - 1) * t := Finset.sum_congr rfl (fun i hi => hinner i hi)
      _ = r * (r - 1) * t := by simp [Finset.sum_const, nsmul_eq_mul, r]; ring
  have hfirst : (∑ i ∈ D, ∑ _j ∈ D.erase i, p i) = (r - 1) * s := by
    have hinner (i : α) (hi : i ∈ D) :
        (∑ _j ∈ D.erase i, p i) = (r - 1) * p i := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
        Nat.cast_sub hnat]
      simp [r]
    calc
      _ = ∑ i ∈ D, (r - 1) * p i := Finset.sum_congr rfl (fun i hi => hinner i hi)
      _ = (r - 1) * s := by rw [Finset.mul_sum]
  have hsecond : (∑ i ∈ D, ∑ j ∈ D.erase i, p j) = r * s - s := by
    have hinner (i : α) (hi : i ∈ D) :
        (∑ j ∈ D.erase i, p j) = s - p i := by
      have h := Finset.sum_erase_add D p hi
      dsimp [s]
      linarith
    calc
      _ = ∑ i ∈ D, (s - p i) := Finset.sum_congr rfl (fun i hi => hinner i hi)
      _ = (∑ _i ∈ D, s) - ∑ i ∈ D, p i := Finset.sum_sub_distrib _ _
      _ = r * s - s := by simp [Finset.sum_const, nsmul_eq_mul, r, s]
  have hright : (∑ i ∈ D, ∑ j ∈ D.erase i, (p i + p j)) =
      2 * (r - 1) * s := by
    simp_rw [Finset.sum_add_distrib]
    rw [hfirst, hsecond]
    ring
  rw [hleft, hright] at hpairSum
  have hcancel : r * t ≤ 2 * s := by
    apply (mul_le_mul_iff_left₀ (show 0 < r - 1 by linarith)).mp
    nlinarith [hpairSum]
  dsimp [r, s] at hcancel
  linarith

end AffineDependencyParity



namespace AffineDependencyParity

/-- Every nonempty proper subset meeting the unique dependency in even
cardinality is represented by a nonzero affine test. -/
theorem represent_even_dependency_subsets {ell M : ℕ}
    (x : Fin M → Point ell) (D : Finset (Fin M))
    (hM : M = ell + 2) (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hNonzero : IsNonzero (DependencyVector D)) :
    ∀ S : Finset (Fin M), S.Nonempty → S ≠ Finset.univ →
      Even (S ∩ D).card →
      ∃ a, NonzeroTest ell a ∧ ∃ b : ZMod 2, ∀ i,
        (∑ j, a j * x i j) + b = if i ∈ S then (1 : ZMod 2) else 0 := by
  classical
  intro S hnonempty hproper heven
  let w : Fin M → ZMod 2 := fun i => if i ∈ S then 1 else 0
  have hsum : (∑ i, if i ∈ D then w i else 0) = 0 := by
    have hterm (i : Fin M) : (if i ∈ D then w i else 0) =
        (if i ∈ S ∩ D then (1 : ZMod 2) else 0) := by
      by_cases hi : i ∈ D <;> by_cases hs : i ∈ S <;> simp [w, hi, hs]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hf : Finset.univ.filter (fun i : Fin M => i ∈ S ∩ D) = S ∩ D := by
      ext i
      simp
    rw [hf]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp heven)
  obtain ⟨i, hi⟩ := hnonempty
  have hout : ∃ j : Fin M, j ∉ S := by
    by_contra h
    apply hproper
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hout
  have hnonconstant : ∃ i j, w i ≠ w j := by
    refine ⟨i, j, ?_⟩
    simp [w, hi, hj]
  exact affine_representation_nonconstant x D hM hSpan hDependency hNonzero w hsum hnonconstant

end AffineDependencyParity


noncomputable section

namespace AffineDependencyParity

/-- The mass constraints obtained by summing the outside singleton tests and the
pair tests supported on the dependency set. -/
theorem parity_extremum_from_mass_bounds
    (M r : ℕ) (β q t outsideMass dependencyMass : ℝ)
    (hT : (M - r : ℝ) + (r : ℝ) / 2 = q + (r : ℝ) / 2)
    (hq : 0 < q + (r : ℝ) / 2)
    (hBeta : β = 1 - 2 * t)
    (htNonneg : 0 ≤ t)
    (hOutside : (M - r : ℝ) * t ≤ outsideMass)
    (hDependency : (r : ℝ) * t / 2 ≤ dependencyMass)
    (hMass : outsideMass + dependencyMass = 1) :
    1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2) ≤ β := by
  rw [hT, hBeta]
  have hrt : 0 ≤ (r : ℝ) * t := mul_nonneg (Nat.cast_nonneg r) htNonneg
  have hsum : ((M - r : ℝ) + (r : ℝ) / 2) * t ≤ 1 := by
    calc
      _ = (M - r : ℝ) * t + (r : ℝ) * t / 2 := by ring
      _ ≤ outsideMass + dependencyMass := add_le_add hOutside hDependency
      _ = 1 := hMass
  have ht : t ≤ 1 / (q + (r : ℝ) / 2) := by
    rw [le_div_iff₀ hq]
    rw [← hT]
    nlinarith [hsum, hrt]
  have hfrac : 2 / (q + (r : ℝ) / 2) =
      2 * (1 / (q + (r : ℝ) / 2)) := by
    simp [div_eq_mul_inv]
  rw [hfrac]
  linarith [ht]
/-- A test whose odd set has mass `z` has bias `|1 - 2z|`. The bias bound
therefore forces at least `(1 - β)/2` mass on that set. -/
theorem mass_lower_of_parity_bias_bound {z β : ℝ}
    (h : |1 - 2 * z| ≤ β) : (1 - β) / 2 ≤ z := by
  have hlow := (abs_le.mp h).2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
  linarith [hlow]

/-- Singleton-test consequence used for points outside the dependency support. -/
theorem singleton_mass_lower_of_bias_bound {p β : ℝ}
    (h : |1 - 2 * p| ≤ β) : (1 - β) / 2 ≤ p :=
  mass_lower_of_parity_bias_bound h

/-- Two-point-test consequence used for pairs inside the dependency support. -/
theorem pair_mass_lower_of_bias_bound {pᵢ pⱼ β : ℝ}
    (h : |1 - 2 * (pᵢ + pⱼ)| ≤ β) :
    (1 - β) / 2 ≤ pᵢ + pⱼ :=
  mass_lower_of_parity_bias_bound h

/-- Any subset whose extremal mass and complementary mass are both at least
`t` has parity bias at most `1 - 2t`. -/
theorem parity_bias_upper_of_mass_interval {z t : ℝ}
    (ht : 0 ≤ 1 - 2 * t) (hlower : t ≤ z) (hupper : z ≤ 1 - t) :
    |1 - 2 * z| ≤ 1 - 2 * t := by
  rw [abs_le]
  constructor <;> linarith
/-- If a subset and the dependency support both have even intersection size,
every nonempty proper subset and its complement contribute at least two units
to the numerator of the specified-weight mass. -/
theorem even_subset_numerator_bounds
    (q r a d : ℕ) (hEvenR : Even r) (hEvenD : Even d)
    (ha : 0 < a + d) (hproper : a + d < q + r)
    (haLe : a ≤ q) (hdLe : d ≤ r) :
    2 ≤ 2 * a + d ∧ 2 * a + d ≤ 2 * q + r - 2 := by
  have hDcase : d = 0 ∨ 2 ≤ d := by
    obtain ⟨k, hk⟩ := hEvenD
    omega
  have hLower : 2 ≤ 2 * a + d := by
    rcases hDcase with hd0 | hd2
    · omega
    · omega
  have hEvenComplement : Even (r - d) := by
    obtain ⟨k, hk⟩ := hEvenR
    obtain ⟨l, hl⟩ := hEvenD
    have hlk : l ≤ k := by omega
    refine ⟨k - l, ?_⟩
    omega
  have hCompCase : r - d = 0 ∨ 2 ≤ r - d := by
    obtain ⟨k, hk⟩ := hEvenComplement
    omega
  have hCompLower : 2 ≤ 2 * (q - a) + (r - d) := by
    rcases hCompCase with he0 | he2
    · omega
    · omega
  constructor
  · exact hLower
  · omega


/-- The probability weights prescribed by the extremal formula, parametrized
by the common denominator. -/
def prescribedParityWeights {M : ℕ} (D : Finset (Fin M)) (T : ℝ) :
    Weights M :=
  fun i => if i ∈ D then 1 / (2 * T) else 1 / T

theorem prescribedParityWeights_nonneg {M : ℕ} (D : Finset (Fin M))
    (T : ℝ) (hT : 0 < T) :
    ∀ i, 0 ≤ prescribedParityWeights D T i := by
  intro i
  by_cases hi : i ∈ D <;> simp [prescribedParityWeights, hi] <;> positivity

/-- The specified weights have total mass one when the support has size `r`
and `M=q+r`; the mass normalization is `T=q+r/2`. -/
theorem prescribedParityWeights_sum {M q r : ℕ} (D : Finset (Fin M))
    (T : ℝ) (hD : D.card = r) (hM : M = q + r) (hR : 4 ≤ r)
    (hT : T = (q : ℝ) + (r : ℝ) / 2) :
    (∑ i, prescribedParityWeights D T i) = 1 := by
  classical
  have hsubset : D ⊆ Finset.univ := Finset.subset_univ _
  have hcomp : (Finset.univ \ D).card = q := by
    rw [Finset.card_sdiff_of_subset hsubset, Finset.card_univ,
      Fintype.card_fin, hD, hM]
    omega
  have hsplit :
      (∑ i : Fin M, prescribedParityWeights D T i) =
        (∑ i ∈ D, (1 : ℝ) / (2 * T)) +
          ∑ i ∈ Finset.univ \ D, (1 : ℝ) / T := by
    simpa [prescribedParityWeights, Finset.filter_univ_mem,
      Finset.filter_notMem_eq_sdiff] using
        (show (∑ i : Fin M, prescribedParityWeights D T i) =
          (∑ i ∈ D, (1 : ℝ) / (2 * T)) +
            ∑ i ∈ Finset.univ \ D, (1 : ℝ) / T from by
              simp only [prescribedParityWeights, Finset.sum_ite,
                Finset.filter_univ_mem, Finset.filter_notMem_eq_sdiff])
  have hTpos : 0 < T := by rw [hT]; positivity
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul]
  rw [hD, hcomp, hT]
  have hqtpos : 0 < (q : ℝ) + (r : ℝ) / 2 := by
    rw [← hT]
    exact hTpos
  rw [nsmul_eq_mul]
  field_simp [ne_of_gt hqtpos]
  ring


/-- A nontrivial even-intersection subset has extremal-weight mass between
`1/T` and `1-1/T`, provided its mass is the expected cardinality expression. -/
theorem prescribed_subset_mass_interval
    {q r a d : ℕ} {T z : ℝ}
    (hR : 4 ≤ r) (hEvenR : Even r) (hEvenD : Even d)
    (ha : 0 < a + d) (hproper : a + d < q + r)
    (haLe : a ≤ q) (hdLe : d ≤ r)
    (hT : T = (q : ℝ) + (r : ℝ) / 2)
    (hMass : z = (2 * a + d : ℝ) / (2 * T)) :
    1 / T ≤ z ∧ z ≤ 1 - 1 / T := by
  obtain ⟨hnumLower, hnumUpper⟩ :=
    even_subset_numerator_bounds q r a d hEvenR hEvenD ha hproper haLe hdLe
  have hTpos : 0 < T := by rw [hT]; positivity
  have hDenEq : 2 * T = (2 * q + r : ℝ) := by
    rw [hT]
    push_cast
    ring
  have hnumLowerR : (2 * a + d : ℝ) ≥ 2 := by exact_mod_cast hnumLower
  have hnumUpperR : (2 * a + d : ℝ) + 2 ≤ 2 * q + r := by
    have hn : 2 * a + d + 2 ≤ 2 * q + r := by omega
    exact_mod_cast hn
  have hdenPos : 0 ≤ 2 * T := by positivity
  have hlow : (2 : ℝ) / (2 * T) ≤ (2 * a + d : ℝ) / (2 * T) :=
    div_le_div_of_nonneg_right hnumLowerR hdenPos
  have huprhs : (2 * T - 2) / (2 * T) = 1 - 1 / T := by
    field_simp [ne_of_gt hTpos]
  have hnumUpperT : (2 * a + d : ℝ) ≤ 2 * T - 2 := by
    rw [hDenEq]
    linarith [hnumUpperR]
  have hupp : (2 * a + d : ℝ) / (2 * T) ≤ (2 * T - 2) / (2 * T) :=
    div_le_div_of_nonneg_right hnumUpperT hdenPos
  rw [hMass]
  constructor
  · have hrewrite : (1 : ℝ) / T = 2 / (2 * T) := by
      field_simp [ne_of_gt hTpos]
    rw [hrewrite]
    exact hlow
  · rw [← huprhs]
    exact hupp


private theorem zmodTwo_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hv : z.val < 2 := z.val_lt
  have hcases : z.val = 0 ∨ z.val = 1 := by omega
  rcases hcases with hz | hz
  · exact Or.inl ((ZMod.val_eq_zero z).mp hz)
  · exact Or.inr ((ZMod.val_eq_one (by decide : 1 < 2) z).mp hz)
/-- The dependency equations force the odd set of every linear test to meet
`D` in even cardinality. -/
theorem dependency_test_odd_set_even {ell M : ℕ}
    (x : Fin M → Point ell) (D : Finset (Fin M))
    (hDependency : IsAffineDependency x (DependencyVector D))
    (a : Point ell) :
    Even ((D ∩ Finset.univ.filter
      (fun i => (∑ j, a j * x i j) = (1 : ZMod 2))).card) := by
  classical
  let f := fun i : Fin M => ∑ j, a j * x i j
  let S := Finset.univ.filter (fun i => f i = (1 : ZMod 2))
  have hcoord (j : Fin ell) : (∑ i ∈ D, x i j) = 0 := by
    have h := hDependency.2 j
    simpa [DependencyVector, Finset.sum_ite] using h
  have hsum : (∑ i ∈ D, f i) = 0 := by
    dsimp [f]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    calc
      _ = a j * (∑ i ∈ D, x i j) := by rw [Finset.mul_sum]
      _ = 0 := by rw [hcoord j]; simp
  have hbool : (∑ i ∈ D, if f i = (1 : ZMod 2) then (1 : ZMod 2) else 0) = 0 := by
    calc
      _ = ∑ i ∈ D, f i := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases zmodTwo_eq_zero_or_one (f i) with hz | hz
        · simp [hz]
        · simp [hz]
      _ = 0 := hsum
  have hcard : ((D.filter (fun i => f i = (1 : ZMod 2))).card : ZMod 2) = 0 := by
    simpa [Finset.sum_boole] using hbool
  have hset : D.filter (fun i => f i = (1 : ZMod 2)) = D ∩ S := by
    ext i
    simp [S]
  have hcard' : ((D ∩ S).card : ZMod 2) = 0 := by
    rw [← hset]
    exact hcard
  change Even (D ∩ S).card
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcard')

/-- Affine spanning guarantees that each nonzero linear test takes both
values, so its odd set is nonempty and proper. -/
theorem nonzero_test_odd_set_nontrivial {ell M : ℕ}
    (x : Fin M → Point ell) (a : Point ell)
    (hSpan : AffinelySpans x) (ha : NonzeroTest ell a) :
    (Finset.univ.filter
      (fun i => (∑ k, a k * x i k) = (1 : ZMod 2))).Nonempty ∧
      Finset.univ.filter
        (fun i => (∑ k, a k * x i k) = (1 : ZMod 2)) ≠ Finset.univ := by
  let f := fun i : Fin M => ∑ k, a k * x i k
  let S := Finset.univ.filter (fun i => f i = (1 : ZMod 2))
  change S.Nonempty ∧ S ≠ Finset.univ
  obtain ⟨i, j, hsep⟩ := hSpan a ha
  have hdiff : f i ≠ f j := by
    intro heq
    dsimp [f] at heq
    have hsum : (∑ k, a k * x i k) - (∑ k, a k * x j k) = 0 := by
      rw [heq]
      simp
    have hrewrite :
        (∑ k, a k * x i k) - (∑ k, a k * x j k) =
          ∑ k, a k * (x i k - x j k) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    exact hsep (by rw [← hrewrite, hsum])
  have hfi := zmodTwo_eq_zero_or_one (f i)
  have hfj := zmodTwo_eq_zero_or_one (f j)
  rcases hfi with hi0 | hi1 <;> rcases hfj with hj0 | hj1
  · exact (hdiff (hi0.trans hj0.symm)).elim
  · constructor
    · exact ⟨j, by simp [S, hj1]⟩
    · intro h
      have : i ∈ S := by simpa [h]
      simpa [S, hi0] using this
  · constructor
    · exact ⟨i, by simp [S, hi1]⟩
    · intro h
      have : j ∈ S := by simpa [h]
      simpa [S, hj0] using this
  · exact (hdiff (hi1.trans hj1.symm)).elim


/-- The parity-bias sign sum is `1 - 2` times the mass of its odd set. -/
theorem parityBias_eq_of_outcome_subset {ell M : ℕ}
    (x : Fin M → Point ell) (p : Weights M) (a : Point ell)
    (S : Finset (Fin M))
    (hOutcome : ∀ i, ((∑ j, a j * x i j) = (1 : ZMod 2)) ↔ i ∈ S)
    (hProb : ProbabilityWeights p) :
    ParityBias x p a = |1 - 2 * (∑ i ∈ S, p i)| := by
  classical
  have hindicator :
      (∑ i : Fin M, if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    simp [Finset.sum_ite]
  have hsum :
      (∑ i, p i *
        (if (∑ j, a j * x i j) = (1 : ZMod 2) then (-1 : ℝ) else 1)) =
        (∑ i, p i) - 2 * (∑ i ∈ S, p i) := by
    calc
      _ = ∑ i, (p i - 2 * (if i ∈ S then p i else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hOutcome i]
        by_cases his : i ∈ S <;> simp [his] <;> ring
      _ = (∑ i, p i) - 2 *
          (∑ i : Fin M, if i ∈ S then p i else 0) := by
        rw [Finset.sum_sub_distrib]
        have hmul :
            (∑ i : Fin M, 2 * (if i ∈ S then p i else 0)) =
              2 * (∑ i : Fin M, if i ∈ S then p i else 0) := by
          calc
            _ = ∑ i : Fin M, (if i ∈ S then p i else 0) * 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = (∑ i : Fin M, if i ∈ S then p i else 0) * 2 :=
              (Finset.sum_mul Finset.univ
                (fun i => if i ∈ S then p i else 0) 2).symm
            _ = 2 * (∑ i : Fin M, if i ∈ S then p i else 0) := by ring
        rw [hmul]
      _ = (∑ i, p i) - 2 * (∑ i ∈ S, p i) := by rw [hindicator]
  unfold ParityBias
  rw [hsum, hProb.2]

private theorem probability_complement_mass {M : ℕ} (p : Weights M)
    (S : Finset (Fin M)) (hProb : ProbabilityWeights p) :
    (∑ i ∈ Finset.univ \ S, p i) = 1 - (∑ i ∈ S, p i) := by
  have hsplit :
      (∑ i : Fin M, p i) =
        (∑ i ∈ S, p i) + ∑ i ∈ Finset.univ \ S, p i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    simp [Finset.filter_univ_mem, Finset.filter_notMem_eq_sdiff]
  rw [hProb.2] at hsplit
  linarith

/-- An affine representation of a subset or its complement gives the same
absolute parity bias. -/
theorem parityBias_eq_of_affine_subset_representation {ell M : ℕ}
    (x : Fin M → Point ell) (p : Weights M) (a : Point ell)
    (S : Finset (Fin M)) (b : ZMod 2)
    (hRep : ∀ i, (∑ j, a j * x i j) + b =
      if i ∈ S then (1 : ZMod 2) else 0)
    (hProb : ProbabilityWeights p) :
    ParityBias x p a = |1 - 2 * (∑ i ∈ S, p i)| := by
  have hbCases := zmodTwo_eq_zero_or_one b
  rcases hbCases with hb0 | hb1
  · have hOutcome : ∀ i, ((∑ j, a j * x i j) = (1 : ZMod 2)) ↔ i ∈ S := by
      intro i
      have h := hRep i
      simp [hb0] at h
      by_cases hi : i ∈ S <;> simp [hi, h]
    exact parityBias_eq_of_outcome_subset x p a S hOutcome hProb
  · let Sc := Finset.univ \ S
    have hOutcome : ∀ i,
        ((∑ j, a j * x i j) = (1 : ZMod 2)) ↔ i ∈ Sc := by
      intro i
      have h := hRep i
      by_cases hi : i ∈ S
      · have heq : (∑ j, a j * x i j) + 1 = 0 + 1 := by
          simpa [hi, hb1] using h
        have hf0 : (∑ j, a j * x i j) = 0 := add_right_cancel heq
        simp [Sc, hi, hf0]
      · have hf1 : (∑ j, a j * x i j) = 1 := by
          have hzero : (∑ j, a j * x i j) + 1 = 0 :=
            by simpa [hi, hb1] using h
          have hneg := (add_eq_zero_iff_eq_neg.mp hzero)
          simpa using hneg
        simp [Sc, hi, hf1]
    have hbias := parityBias_eq_of_outcome_subset x p a Sc hOutcome hProb
    rw [hbias, probability_complement_mass p S hProb]
    have hneg : 1 - 2 * (1 - (∑ i ∈ S, p i)) =
        -(1 - 2 * (∑ i ∈ S, p i)) := by ring
    rw [hneg, abs_neg]

/-- The finite supremum is bounded once every nonzero test has the claimed
bias bound; zero tests contribute only `-1`. -/
theorem maxParityBias_le_of_test_bounds {ell M : ℕ}
    (x : Fin M → Point ell) (p : Weights M) (B : ℝ)
    (hB : -1 ≤ B)
    (hTests : ∀ a, NonzeroTest ell a → ParityBias x p a ≤ B) :
    MaxParityBias x p ≤ B := by
  unfold MaxParityBias
  apply Finset.sup'_le
  intro a ha
  by_cases h : NonzeroTest ell a
  · simp [h]
    exact hTests a h
  · simp [h]
    exact hB


/-- The mass of a subset under the prescribed weights is determined by its
outside count and its intersection count with `D`. -/
theorem prescribed_subset_mass_formula {M : ℕ} (D S : Finset (Fin M))
    (T : ℝ) (a d : ℕ) (hT : 0 < T)
    (ha : a = (S \ D).card) (hd : d = (S ∩ D).card) :
    (∑ i ∈ S, prescribedParityWeights D T i) =
      (2 * a + d : ℝ) / (2 * T) := by
  classical
  have hsplit :
      (∑ i ∈ S, prescribedParityWeights D T i) =
        (∑ i ∈ S ∩ D, (1 : ℝ) / (2 * T)) +
          ∑ i ∈ S \ D, (1 : ℝ) / T := by
    simp only [prescribedParityWeights, Finset.sum_ite,
      Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
  rw [hsplit, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul]
  rw [ha, hd]
  field_simp [ne_of_gt hT]
  ring
/-- Attainment upper bound from the classification of every nonzero test by
its nontrivial odd set. The classification is supplied by the affine-span and
dependency arguments; this lemma handles the extremal weight calculation. -/
theorem prescribed_maxParityBias_upper
    {ell M q r : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (T : ℝ) (hR : 4 ≤ r) (hEvenR : Even r)
    (hT : T = (q : ℝ) + (r : ℝ) / 2)
    (hTestSubset : ∀ a, NonzeroTest ell a →
      ∃ S : Finset (Fin M), ∃ u d : ℕ,
        0 < u + d ∧ u + d < q + r ∧ Even d ∧
        u ≤ q ∧ d ≤ r ∧ u = (S \ D).card ∧ d = (S ∩ D).card ∧
        ParityBias x (prescribedParityWeights D T) a =
          |1 - 2 * (∑ i ∈ S, prescribedParityWeights D T i)|) :
    MaxParityBias x (prescribedParityWeights D T) ≤ 1 - 2 / T := by
  have hTpos : 0 < T := by rw [hT]; positivity
  have hTge : 2 ≤ T := by
    rw [hT]
    have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR
    have hr : (2 : ℝ) ≤ (r : ℝ) / 2 := by linarith
    linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  have hBnonneg : 0 ≤ 1 - 2 / T := by
    rw [sub_nonneg]
    exact (div_le_iff₀ hTpos).2 (by linarith)
  apply maxParityBias_le_of_test_bounds x (prescribedParityWeights D T)
    (1 - 2 / T) (by linarith [hBnonneg])
  intro a ha
  obtain ⟨S, u, d, hnonempty, hproper, hEvenD, hu, hd, hucard, hdcard, hbias⟩ :=
    hTestSubset a ha
  have hmass := prescribed_subset_mass_formula D S T u d hTpos hucard hdcard
  have hinterval := prescribed_subset_mass_interval hR hEvenR hEvenD
    hnonempty hproper hu hd hT hmass
  have hinterval' :
      T⁻¹ ≤ (∑ i ∈ S, prescribedParityWeights D T i) ∧
        (∑ i ∈ S, prescribedParityWeights D T i) ≤ 1 - T⁻¹ := by
    simpa [one_div] using hinterval
  have hBnonneg' : 0 ≤ 1 - 2 * T⁻¹ := by
    simpa [div_eq_mul_inv] using hBnonneg
  rw [hbias]
  exact parity_bias_upper_of_mass_interval hBnonneg' hinterval'.1 hinterval'.2

/-- Under the original span and dependency hypotheses, the prescribed weights
attain the upper bound. The only numerical inputs are `|D|=r`, `M=q+r`,
`r≥4`, and evenness of `r`. -/
theorem prescribed_maxParityBias_upper_of_geometry
    {ell M q r : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hMqr : M = q + r) (hD : D.card = r)
    (hR : 4 ≤ r) (hEvenR : Even r)
    (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (T : ℝ) (hT : T = (q : ℝ) + (r : ℝ) / 2) :
    MaxParityBias x (prescribedParityWeights D T) ≤ 1 - 2 / T := by
  have hTpos : 0 < T := by rw [hT]; positivity
  have hprob : ProbabilityWeights (prescribedParityWeights D T) :=
    ⟨prescribedParityWeights_nonneg D T hTpos,
      prescribedParityWeights_sum D T hD hMqr hR hT⟩
  apply prescribed_maxParityBias_upper x D T hR hEvenR hT
  intro a ha
  let f := fun i : Fin M => ∑ j, a j * x i j
  let S := Finset.univ.filter (fun i => f i = (1 : ZMod 2))
  have hnontrivial := nonzero_test_odd_set_nontrivial x a hSpan ha
  have hSNonempty : S.Nonempty := by
    simpa [S, f] using hnontrivial.1
  have hSProper : S ≠ Finset.univ := by
    simpa [S, f] using hnontrivial.2
  have hEvenS : Even (S ∩ D).card := by
    have h := dependency_test_odd_set_even x D hDependency a
    simpa [S, Finset.inter_comm] using h
  let u := (S \ D).card
  let d := (S ∩ D).card
  have hsplit : u + d = S.card := by
    simp [u, d, Finset.card_sdiff_add_card_inter]
  have hSlt : S.card < M := by
    have hs : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSProper⟩
    have hc := Finset.card_lt_card hs
    simpa using hc
  have hsumPos : 0 < u + d := by
    rw [hsplit]
    exact Finset.card_pos.mpr hSNonempty
  have hsumLt : u + d < q + r := by
    calc
      u + d = S.card := hsplit
      _ < M := hSlt
      _ = q + r := hMqr
  have houtside : (Finset.univ \ D).card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, hD, hMqr]
    omega
  have hu : u ≤ q := by
    dsimp [u]
    apply le_trans (Finset.card_le_card ?_)
    · rw [houtside]
    intro i hi
    simp only [Finset.mem_sdiff] at hi ⊢
    exact ⟨Finset.mem_univ i, hi.2⟩
  have hd : d ≤ r := by
    dsimp [d]
    exact le_trans (Finset.card_le_card (Finset.inter_subset_right)) (by rw [hD])
  have hbias := parityBias_eq_of_outcome_subset x
    (prescribedParityWeights D T) a S (by
      intro i
      simp [S, f]) hprob
  exact ⟨S, u, d, hsumPos, hsumLt, hEvenS, hu, hd, rfl, rfl, hbias⟩

/-- A represented two-point subset supplies the matching lower bound for the
prescribed weights, so together with the upper theorem the maximum is exact. -/
theorem prescribed_maxParityBias_eq_of_subset_representation
    {ell M q r : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hMqr : M = q + r) (hD : D.card = r)
    (hR : 4 ≤ r) (hEvenR : Even r)
    (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hRepresent : ∀ S : Finset (Fin M), S.Nonempty → S ≠ Finset.univ →
      Even (S ∩ D).card →
      ∃ a, NonzeroTest ell a ∧ ∃ b : ZMod 2, ∀ i,
        (∑ j, a j * x i j) + b =
          if i ∈ S then (1 : ZMod 2) else 0)
    (T : ℝ) (hT : T = (q : ℝ) + (r : ℝ) / 2) :
    MaxParityBias x (prescribedParityWeights D T) = 1 - 2 / T := by
  have hTpos : 0 < T := by rw [hT]; positivity
  have hprob : ProbabilityWeights (prescribedParityWeights D T) :=
    ⟨prescribedParityWeights_nonneg D T hTpos,
      prescribedParityWeights_sum D T hD hMqr hR hT⟩
  have hDpos : 0 < D.card := by omega
  obtain ⟨i, hiD⟩ := Finset.card_pos.mp hDpos
  have hErasePos : 0 < (D.erase i).card := by
    rw [Finset.card_erase_of_mem hiD]
    omega
  obtain ⟨j, hjErase⟩ := Finset.card_pos.mp hErasePos
  have hjD : j ∈ D := (Finset.mem_erase.mp hjErase).2
  have hij : i ≠ j := (Finset.mem_erase.mp hjErase).1.symm
  let S : Finset (Fin M) := {i, j}
  have hScard : S.card = 2 := by simp [S, hij]
  have hSsubset : S ⊆ D := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hki | hkj
    · subst k
      exact hiD
    · subst k
      exact hjD
  have hSinter : S ∩ D = S := Finset.inter_eq_left.mpr hSsubset
  have hsdiff : S \ D = ∅ := by
    ext k
    simp only [Finset.mem_sdiff, Finset.notMem_empty]
    constructor
    · rintro ⟨hkS, hkD⟩
      exact hkD (hSsubset hkS)
    · intro hk
      exact hk.elim
  have hSnonempty : S.Nonempty := ⟨i, by simp [S]⟩
  have hSproper : S ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    simp [hScard, Fintype.card_fin] at hc
    omega
  have hSeven : Even (S ∩ D).card := by
    rw [hSinter, hScard]
    exact ⟨1, rfl⟩
  obtain ⟨a, ha, b, hRep⟩ := hRepresent S hSnonempty hSproper hSeven
  have hmass :
      (∑ k ∈ S, prescribedParityWeights D T k) = 1 / T := by
    have hmassFormula :=
      prescribed_subset_mass_formula D S T 0 2 hTpos
        (by simp [hsdiff]) (by rw [hSinter, hScard])
    rw [hmassFormula]
    field_simp [ne_of_gt hTpos]
    norm_num
  have hbias :
      ParityBias x (prescribedParityWeights D T) a = 1 - 2 / T := by
    rw [parityBias_eq_of_affine_subset_representation
      x (prescribedParityWeights D T) a S b hRep hprob, hmass]
    have hTge : 2 ≤ T := by
      rw [hT]
      have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR
      linarith [hr', show (0 : ℝ) ≤ (q : ℝ) by positivity]
    have hnonneg : 0 ≤ 1 - 2 / T := by
      rw [sub_nonneg]
      exact (div_le_iff₀ hTpos).2 (by linarith)
    have harg : 1 - 2 * (1 / T) = 1 - 2 / T := by
      field_simp [ne_of_gt hTpos]
    rw [harg, abs_of_nonneg hnonneg]
  have htestle : ParityBias x (prescribedParityWeights D T) a ≤
      MaxParityBias x (prescribedParityWeights D T) := by
    classical
    change ParityBias x (prescribedParityWeights D T) a ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun z : Point ell =>
          if NonzeroTest ell z then ParityBias x (prescribedParityWeights D T) z else -1)
    calc
      _ = (if NonzeroTest ell a then
          ParityBias x (prescribedParityWeights D T) a else -1) := by simp [ha]
      _ ≤ _ :=
        Finset.le_sup'
          (f := fun z : Point ell =>
            if NonzeroTest ell z then ParityBias x (prescribedParityWeights D T) z else -1)
          (Finset.mem_univ a)
  have hLower : 1 - 2 / T ≤ MaxParityBias x (prescribedParityWeights D T) := by
    rw [← hbias]
    exact htestle
  have hUpper := prescribed_maxParityBias_upper_of_geometry
    x D hMqr hD hR hEvenR hSpan hDependency T hT
  exact le_antisymm hUpper hLower

/-- Any nonzero test's bias is one of the terms included in the finite
maximum. -/
theorem parityBias_le_MaxParityBias {ell M : ℕ}
    (x : Fin M → Point ell) (p : Weights M) (a : Point ell)
    (ha : NonzeroTest ell a) :
    ParityBias x p a ≤ MaxParityBias x p := by
  classical
  change ParityBias x p a ≤
    Finset.univ.sup' Finset.univ_nonempty
      (fun z : Point ell =>
        if NonzeroTest ell z then ParityBias x p z else -1)
  calc
    _ = (if NonzeroTest ell a then ParityBias x p a else -1) := by simp [ha]
    _ ≤ _ := Finset.le_sup'
      (f := fun z : Point ell =>
        if NonzeroTest ell z then ParityBias x p z else -1)
      (Finset.mem_univ a)

/-- The universal lower bound, reduced to the pair-summing combinatorial
inequality on `D`. Singleton representability supplies the outside mass bound;
the pair aggregate is an independent combinatorial input. -/
theorem affine_dependency_parity_lower_from_pair_aggregate
    {ell M q r : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hMqr : M = q + r) (hD : D.card = r) (hR : 4 ≤ r)
    (hRepresent : ∀ S : Finset (Fin M), S.Nonempty → S ≠ Finset.univ →
      Even (S ∩ D).card →
      ∃ a, NonzeroTest ell a ∧ ∃ b : ZMod 2, ∀ i,
        (∑ j, a j * x i j) + b =
          if i ∈ S then (1 : ZMod 2) else 0)
    (p : Weights M) (hProb : ProbabilityWeights p)
    (β t : ℝ) (hβMax : β = MaxParityBias x p)
    (hBeta : β = 1 - 2 * t) (htNonneg : 0 ≤ t)
    (hPairAggregate : (r : ℝ) * t / 2 ≤ ∑ i ∈ D, p i) :
    1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2) ≤ MaxParityBias x p := by
  have hMge : 4 ≤ M := by omega
  have hSingle : ∀ i, i ∉ D → t ≤ p i := by
    intro i hiD
    let S : Finset (Fin M) := {i}
    have hSnonempty : S.Nonempty := ⟨i, by simp [S]⟩
    have hSproper : S ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      simp [S, Fintype.card_fin] at hc
      omega
    have hSeven : Even (S ∩ D).card := by simp [S, hiD]
    obtain ⟨a, ha, b, hRep⟩ := hRepresent S hSnonempty hSproper hSeven
    have hBias := parityBias_eq_of_affine_subset_representation x p a S b hRep hProb
    have htest := parityBias_le_MaxParityBias x p a ha
    rw [← hβMax] at htest
    rw [hBias] at htest
    have hmass : (∑ k ∈ S, p k) = p i := by simp [S]
    rw [hmass, hBeta] at htest
    have hlow := mass_lower_of_parity_bias_bound htest
    nlinarith
  have hOcard : (Finset.univ \ D).card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, hD]
    omega
  have hOutside : (M - r : ℝ) * t ≤ ∑ i ∈ Finset.univ \ D, p i := by
    have hsum :
        (∑ i ∈ Finset.univ \ D, t) ≤
          ∑ i ∈ Finset.univ \ D, p i :=
      Finset.sum_le_sum (fun i hi => hSingle i (Finset.mem_sdiff.mp hi).2)
    have hsumConst :
        (∑ i ∈ Finset.univ \ D, t) = (q : ℝ) * t := by
      rw [Finset.sum_const, nsmul_eq_mul, hOcard]
    have hMr : M - r = q := by omega
    have hMrReal : (M : ℝ) - (r : ℝ) = (q : ℝ) := by
      rw [← Nat.cast_sub (by omega : r ≤ M)]
      exact_mod_cast hMr
    calc
      (M - r : ℝ) * t = (q : ℝ) * t := by rw [hMrReal]
      _ = ∑ i ∈ Finset.univ \ D, t := hsumConst.symm
      _ ≤ ∑ i ∈ Finset.univ \ D, p i := hsum
  have hMass :
      (∑ i ∈ Finset.univ \ D, p i) + (∑ i ∈ D, p i) = 1 := by
    have hcomp := probability_complement_mass p D hProb
    rw [hcomp]
    ring
  have hMr : M - r = q := by omega
  have hMrReal : (M : ℝ) - (r : ℝ) = (q : ℝ) := by
    rw [← Nat.cast_sub (by omega : r ≤ M)]
    exact_mod_cast hMr
  have hT : (M - r : ℝ) + (r : ℝ) / 2 =
      (q : ℝ) + (r : ℝ) / 2 := by
    rw [hMrReal]
  have hq : 0 < (q : ℝ) + (r : ℝ) / 2 := by
    have hr : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR
    positivity
  have hLower := parity_extremum_from_mass_bounds M r β
    (q : ℝ) t
    (∑ i ∈ Finset.univ \ D, p i) (∑ i ∈ D, p i)
    hT hq hBeta htNonneg hOutside hPairAggregate hMass
  rw [hβMax] at hLower
  exact hLower

/-- Probability weights always have maximum parity bias at most one. -/
theorem maxParityBias_le_one {ell M : ℕ}
    (x : Fin M → Point ell) (p : Weights M)
    (hProb : ProbabilityWeights p) :
    MaxParityBias x p ≤ 1 := by
  apply maxParityBias_le_of_test_bounds x p 1 (by norm_num)
  intro a ha
  unfold ParityBias
  calc
    _ ≤ ∑ i, |p i *
        (if (∑ j, a j * x i j) = (1 : ZMod 2) then (-1 : ℝ) else 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hProb.1 i)]
      split_ifs <;> norm_num
    _ = 1 := hProb.2

/-- Every represented two-point subset gives the pair-mass lower bound
needed by the double-counting argument. -/
theorem represented_pair_mass_lower
    {ell M : ℕ} (x : Fin M → Point ell) (D : Finset (Fin M))
    (hR : 4 ≤ D.card)
    (hRepresent : ∀ S : Finset (Fin M), S.Nonempty → S ≠ Finset.univ →
      Even (S ∩ D).card →
      ∃ a, NonzeroTest ell a ∧ ∃ b : ZMod 2, ∀ i,
        (∑ j, a j * x i j) + b =
          if i ∈ S then (1 : ZMod 2) else 0)
    (p : Weights M) (hProb : ProbabilityWeights p)
    (β t : ℝ) (hβMax : β = MaxParityBias x p)
    (hBeta : β = 1 - 2 * t) :
    ∀ i ∈ D, ∀ j ∈ D, i ≠ j → t ≤ p i + p j := by
  intro i hi j hj hij
  have hMge : 4 ≤ M := by
    have hc : D.card ≤ M := by simpa using Finset.card_le_univ D
    omega
  let S : Finset (Fin M) := {i, j}
  have hScard : S.card = 2 := by simp [S, hij]
  have hSsubset : S ⊆ D := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hki | hkj
    · subst k
      exact hi
    · subst k
      exact hj
  have hSnonempty : S.Nonempty := ⟨i, by simp [S]⟩
  have hSproper : S ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    simp [hScard, Fintype.card_fin] at hc
    omega
  have hSinter : S ∩ D = S := Finset.inter_eq_left.mpr hSsubset
  have hSeven : Even (S ∩ D).card := by
    rw [hSinter, hScard]
    exact ⟨1, rfl⟩
  obtain ⟨a, ha, b, hRep⟩ := hRepresent S hSnonempty hSproper hSeven
  have hBias := parityBias_eq_of_affine_subset_representation x p a S b hRep hProb
  have htest := parityBias_le_MaxParityBias x p a ha
  rw [← hβMax, hBias] at htest
  have hmass : (∑ k ∈ S, p k) = p i + p j := by simp [S, hij]
  rw [hmass, hBeta] at htest
  have hlow := mass_lower_of_parity_bias_bound htest
  nlinarith
theorem proved_affine_dependency_parity_extremum
    (ell r M : ℕ) (x : Fin M → Point ell) (D : Finset (Fin M))
    (hM : M = ell + 2) (hDistinct : Function.Injective x)
    (hSpan : AffinelySpans x)
    (hDependency : IsAffineDependency x (DependencyVector D))
    (hDependencyNonzero : IsNonzero (DependencyVector D))
(hUnique : ∀ c : Fin M → ZMod 2,
      IsAffineDependency x c →
      c = 0 ∨ c = DependencyVector D)
(hD : D.card = r) :
    (∀ p : Weights M, ProbabilityWeights p →
      1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2) ≤ MaxParityBias x p) ∧
    (∃ p₀ : Weights M, ProbabilityWeights p₀ ∧
      (∀ i, p₀ i =
        if i ∈ D then 1 / (2 * ((M - r : ℝ) + (r : ℝ) / 2))
        else 1 / ((M - r : ℝ) + (r : ℝ) / 2)) ∧
      MaxParityBias x p₀ = 1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2)) := by
  let q := M - r
  let T := (M - r : ℝ) + (r : ℝ) / 2
  have hRleM : r ≤ M := by
    have hc : D.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ D
    rw [← hD]
    exact hc
  have hMqr : M = q + r := by
    dsimp [q]
    omega
  have hRepresent := represent_even_dependency_subsets x D hM hSpan
    hDependency hDependencyNonzero
  have hRcardD : 4 ≤ D.card :=
    dependency_support_card_ge_four x D hDistinct hDependency hDependencyNonzero
  have hRcard : 4 ≤ r := by omega
  have hEvenR : Even r := by
    have h := dependency_support_card_even x D hDependency
    simpa [hD] using h
  have hT : T = (q : ℝ) + (r : ℝ) / 2 := by
    dsimp [T, q]
    rw [Nat.cast_sub hRleM]
  constructor
  · intro p hp
    let β := MaxParityBias x p
    let t := (1 - β) / 2
    have hβMax : β = MaxParityBias x p := rfl
    have hBeta : β = 1 - 2 * t := by
      dsimp [t]
      ring
    have hMaxLeOne := maxParityBias_le_one x p hp
    have htNonneg : 0 ≤ t := by
      dsimp [t]
      linarith
    have hpair := represented_pair_mass_lower x D hRcardD hRepresent p hp
      β t hβMax hBeta
    have hpairAgg := pair_sum_lower D p t (by omega) hpair
    have hpairAggR : (r : ℝ) * t / 2 ≤ ∑ i ∈ D, p i := by
      simpa [hD] using hpairAgg
    have hlower := affine_dependency_parity_lower_from_pair_aggregate
      x D hMqr hD hRcard hRepresent p hp β t hβMax hBeta htNonneg hpairAggR
    simpa [T, q, Nat.cast_sub hRleM] using hlower
  · let p₀ := prescribedParityWeights D T
    have hp₀ : ProbabilityWeights p₀ := by
      exact ⟨prescribedParityWeights_nonneg D T (by
        rw [hT]
        positivity), prescribedParityWeights_sum D T hD hMqr hRcard hT⟩
    have hweights : ∀ i, p₀ i =
        if i ∈ D then 1 / (2 * ((M - r : ℝ) + (r : ℝ) / 2))
        else 1 / ((M - r : ℝ) + (r : ℝ) / 2) := by
      intro i
      rfl
    have hmax := prescribed_maxParityBias_eq_of_subset_representation
      x D hMqr hD hRcard hEvenR hSpan hDependency hRepresent T hT
    refine ⟨p₀, hp₀, hweights, ?_⟩
    simpa [p₀, T] using hmax
end AffineDependencyParity


theorem solution (ell r M : ℕ) (x : Fin M → AffineDependencyParity.Point ell) (D : Finset (Fin M)) (hM : M = ell + 2) (hDistinct : Function.Injective x) (hSpan : AffineDependencyParity.AffinelySpans x) (hDependency : AffineDependencyParity.IsAffineDependency x (AffineDependencyParity.DependencyVector D)) (hDependencyNonzero : AffineDependencyParity.IsNonzero (AffineDependencyParity.DependencyVector D)) (hUnique : ∀ c : Fin M → ZMod 2, AffineDependencyParity.IsAffineDependency x c → c = 0 ∨ c = AffineDependencyParity.DependencyVector D) (hD : D.card = r) : (∀ p : AffineDependencyParity.Weights M, AffineDependencyParity.ProbabilityWeights p → 1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2) ≤ AffineDependencyParity.MaxParityBias x p) ∧ (∃ p₀ : AffineDependencyParity.Weights M, AffineDependencyParity.ProbabilityWeights p₀ ∧ (∀ i, p₀ i = if i ∈ D then 1 / (2 * ((M - r : ℝ) + (r : ℝ) / 2)) else 1 / ((M - r : ℝ) + (r : ℝ) / 2)) ∧ AffineDependencyParity.MaxParityBias x p₀ = 1 - 2 / ((M - r : ℝ) + (r : ℝ) / 2)) := by
  exact AffineDependencyParity.proved_affine_dependency_parity_extremum ell r M x D hM hDistinct hSpan hDependency hDependencyNonzero hUnique hD
