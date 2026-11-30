-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.RB.reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:10:11.684304+00:00
-- url     : https://prove2.me/submissions/9d775312-8ad7-4f98-8e1c-609e38444be6

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
import Theorems.hex_44.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_V_mono
import Theorems.hex_de.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_V_eq
import Theorems.hex_e8.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_mem_V_of_lt
import Theorems.hex_5e.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_sub
import Theorems.hex_8a.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_smul
import Theorems.hex_a9.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_V
import Theorems.hex_78.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_self
import Theorems.hex_a0.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section phi
variable {d : ℕ} (u : Fin d → E) (k : Fin d)
private lemma inner_gs_eq_zero_of_mem_V {x : E} (hx : x ∈ V u k.val) : ⟪gs u k, x⟫_ℝ = 0 := by
  have hx' : x ∈ span ℝ (gramSchmidt ℝ u '' Set.Iio k) := by
    rw [span_gramSchmidt_Iio, V_eq]
    exact hx
  have hle : span ℝ (gramSchmidt ℝ u '' Set.Iio k) ≤ (ℝ ∙ gramSchmidt ℝ u k)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact gramSchmidt_orthogonal ℝ u (ne_of_gt hj)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hx')
private lemma sub_gs_mem_V : u k - gs u k ∈ V u k.val := by
  rw [← V_eq, ← span_gramSchmidt_Iio ℝ u k]
  show u k - gramSchmidt ℝ u k ∈ span ℝ (gramSchmidt ℝ u '' Set.Iio k)
  rw [gramSchmidt_def ℝ u k, sub_sub_cancel]
  refine _root_.sum_mem fun i hi => ?_
  have hsub : (ℝ ∙ gramSchmidt ℝ u i) ≤ span ℝ (gramSchmidt ℝ u '' Set.Iio k) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨i, Finset.mem_Iio.1 hi, rfl⟩)
  apply hsub
  first
  | exact Submodule.starProjection_apply_mem _ _
  | (rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _)
  | simp
end phi
private lemma norm_add_smul_sq_of_real_inner_eq_zero (a g : E) (t : ℝ) (h : ⟪g, a⟫_ℝ = 0) :
    ‖a + t • g‖ ^ 2 = ‖a‖ ^ 2 + t ^ 2 * ‖g‖ ^ 2 := by
  have h' : ⟪a, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [norm_add_sq_real, real_inner_smul_right, h', mul_zero, mul_zero, add_zero, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
private lemma norm_gs_sq_le_norm_sq {d : ℕ} (u : Fin d → E) (k : Fin d) : ‖gs u k‖ ^ 2 ≤ ‖u k‖ ^ 2 := by
  have h := norm_add_smul_sq_of_real_inner_eq_zero (u k - gs u k) (gs u k) 1 (inner_gs_eq_zero_of_mem_V u k (sub_gs_mem_V u k))
  rw [one_smul, sub_add_cancel, one_pow, one_mul] at h
  rw [h]
  nlinarith [sq_nonneg ‖u k - gs u k‖]
private lemma exists_lattice_mem_V_norm_sub_sq_le {d : ℕ} (u : Fin d → E) (hu : LinearIndependent ℝ u) (X : Submodule ℤ E)
    (hX : ∀ l, u l ∈ X) (M : ℝ) (N : ℕ) (hN : N ≤ d) (hM : ∀ j : Fin d, j.val < N → ‖u j‖ ^ 2 ≤ M) :
    ∀ n : ℕ, n ≤ N → ∀ w ∈ V u n, ∃ z ∈ X, z ∈ V u n ∧ ‖w - z‖ ^ 2 ≤ n * M := by
  intro n
  induction n with
  | zero =>
    intro _ w hw
    refine ⟨0, X.zero_mem, Submodule.zero_mem _, ?_⟩
    have h0 : V u 0 = ⊥ := by simp [V]
    rw [h0, Submodule.mem_bot] at hw
    simp [hw]
  | succ n ih =>
    intro hn w hw
    have hjn : n < d := by omega
    let j : Fin d := ⟨n, hjn⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |phi u j w - m| ≤ 1 :=
      ⟨round (phi u j w), by have := abs_sub_round (phi u j w); linarith⟩
    have hw1 : w - (m : ℝ) • u j ∈ V u (j.val + 1) :=
      Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (mem_V_of_lt u (Nat.lt_succ_self n)))
    have ht : phi u j (w - (m : ℝ) • u j) = phi u j w - m := by
      rw [phi_sub, phi_smul, phi_self u j hu, mul_one]
    have hw2 : w - (m : ℝ) • u j - phi u j (w - (m : ℝ) • u j) • gs u j ∈ V u n := by
      have h1 := decomp u j hu hw1
      have h2 : phi u j (w - (m : ℝ) • u j) • (u j - gs u j) ∈ V u n :=
        Submodule.smul_mem _ _ (sub_gs_mem_V u j)
      have h3 := Submodule.add_mem _ h1 h2
      have h4 : w - (m : ℝ) • u j - phi u j (w - (m : ℝ) • u j) • gs u j =
          (w - (m : ℝ) • u j - phi u j (w - (m : ℝ) • u j) • u j) +
            phi u j (w - (m : ℝ) • u j) • (u j - gs u j) := by
        rw [smul_sub]; abel
      rw [h4]; exact h3
    obtain ⟨z, hzX, hzV, hz⟩ := ih (by omega) _ hw2
    refine ⟨(m : ℝ) • u j + z, ?_, ?_, ?_⟩
    · rw [Int.cast_smul_eq_zsmul]
      exact X.add_mem (X.smul_mem m (hX j)) hzX
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_V_of_lt u (Nat.lt_succ_self n)))
        (V_mono u (Nat.le_succ n) hzV)
    · have hsplit : w - ((m : ℝ) • u j + z) =
          (w - (m : ℝ) • u j - phi u j (w - (m : ℝ) • u j) • gs u j - z) +
            phi u j (w - (m : ℝ) • u j) • gs u j := by abel
      have horth : ⟪gs u j, w - (m : ℝ) • u j - phi u j (w - (m : ℝ) • u j) • gs u j - z⟫_ℝ = 0 :=
        inner_gs_eq_zero_of_mem_V u j (Submodule.sub_mem _ hw2 hzV)
      rw [hsplit, norm_add_smul_sq_of_real_inner_eq_zero _ _ _ horth]
      have ht2 : phi u j (w - (m : ℝ) • u j) ^ 2 ≤ 1 := by
        rw [ht]
        have := abs_le.1 hm
        nlinarith
      have hMj : ‖u j‖ ^ 2 ≤ M := hM j (show n < N by omega)
      have hprod : phi u j (w - (m : ℝ) • u j) ^ 2 * ‖gs u j‖ ^ 2 ≤ 1 * M :=
        mul_le_mul ht2 ((norm_gs_sq_le_norm_sq u j).trans hMj) (by positivity) zero_le_one
      push_cast
      nlinarith
end ReciprocityTheory.ChartRestriction.G.H1.RB
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
theorem _root_.solution {d : ℕ} (u : Fin d → E) (hu : LinearIndependent ℝ u) (X : Submodule ℤ E)
    (hX : ∀ l, u l ∈ X) (k : Fin d) (hmono : ∀ j : Fin d, j < k → ‖u j‖ ≤ ‖u k‖) {x : E}
    (hxX : x ∈ X) (hxV : x ∈ V u (k.val + 1)) (hphi : |phi u k x| ≤ 1) :
    ∃ y ∈ X, y ∈ V u (k.val + 1) ∧ phi u k y = phi u k x ∧ ‖y‖ ^ 2 ≤ d * ‖u k‖ ^ 2 := by
  have hkd : k.val < d := k.isLt
  have hM : ∀ j : Fin d, j.val < k.val → ‖u j‖ ^ 2 ≤ ‖u k‖ ^ 2 := fun j hj =>
    pow_le_pow_left₀ (norm_nonneg _) (hmono j (Fin.lt_iff_val_lt_val.2 hj)) 2
  have hw2 : x - phi u k x • gs u k ∈ V u k.val := by
    have h1 := decomp u k hu hxV
    have h2 : phi u k x • (u k - gs u k) ∈ V u k.val :=
      Submodule.smul_mem _ _ (sub_gs_mem_V u k)
    have h3 : x - phi u k x • gs u k = (x - phi u k x • u k) + phi u k x • (u k - gs u k) := by
      rw [smul_sub]; abel
    rw [h3]; exact Submodule.add_mem _ h1 h2
  obtain ⟨z, hzX, hzV, hz⟩ :=
    exists_lattice_mem_V_norm_sub_sq_le u hu X hX (‖u k‖ ^ 2) k.val hkd.le hM k.val le_rfl _ hw2
  refine ⟨x - z, X.sub_mem hxX hzX, Submodule.sub_mem _ hxV (V_mono u (Nat.le_succ _) hzV), ?_, ?_⟩
  · rw [phi_sub, phi_V u k hzV, sub_zero]
  · have hsplit : x - z = (x - phi u k x • gs u k - z) + phi u k x • gs u k := by abel
    rw [hsplit, norm_add_smul_sq_of_real_inner_eq_zero _ _ _ (inner_gs_eq_zero_of_mem_V u k (Submodule.sub_mem _ hw2 hzV))]
    have hp2 : phi u k x ^ 2 ≤ 1 := by
      have := abs_le.1 hphi
      nlinarith
    have hprod : phi u k x ^ 2 * ‖gs u k‖ ^ 2 ≤ 1 * ‖u k‖ ^ 2 :=
      mul_le_mul hp2 (norm_gs_sq_le_norm_sq u k) (by positivity) zero_le_one
    have hd : (k.val : ℝ) + 1 ≤ d := by exact_mod_cast hkd
    have hu0 : 0 ≤ ‖u k‖ ^ 2 := by positivity
    nlinarith
end ReciprocityTheory.ChartRestriction.G.H1.RB
