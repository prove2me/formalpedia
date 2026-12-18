-- Prove2me | solution 1 for TensorNP.SymEigen.max_cubicForm_isEigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:12:41.808133+00:00
-- url     : https://prove2.me/submissions/68d3314c-4d1b-4c67-8f46-27ea9fe4b849

import Mathlib
import Definitions.hex_ee.hex_93.Def_TensorNP_SymEigen_Defs
import Definitions.hex_16.hex_98.Def_TensorNP_SymEigen_StabTensor

open TensorNP.SymEigen

namespace TensorSolB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def N (z : ι → ℝ) : ℝ := ∑ i, z i ^ 2

lemma line_apply (z e : ι → ℝ) (t : ℝ) (i : ι) : (z + t • e) i = z i + t * e i := by
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma deriv_cubic_term (K a b c p q r : ℝ) :
    HasDerivAt (fun t : ℝ => K * (a + t * p) * (b + t * q) * (c + t * r))
      (K * (p * b * c + a * q * c + a * b * r)) 0 := by
  have h1 : ∀ a p : ℝ, HasDerivAt (fun t : ℝ => a + t * p) p 0 := by
    intro a p
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const p).const_add a
  have := (((h1 a p).const_mul K).mul (h1 b q)).mul (h1 c r)
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, zero_mul, add_zero]
  ring

lemma hasDerivAt_cubic_line (A : Tensor3 ι) (z e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => cubicForm A (z + t • e))
      (∑ i, ∑ j, ∑ k, A i j k * (e i * z j * z k + z i * e j * z k + z i * z j * e k)) 0 := by
  unfold cubicForm
  simp only [line_apply]
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  apply HasDerivAt.fun_sum; intro k _
  have := deriv_cubic_term (A i j k) (z i) (z j) (z k) (e i) (e j) (e k)
  convert this using 1

lemma hasDerivAt_N_line (z e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => N (z + t • e)) (∑ i, 2 * z i * e i) 0 := by
  unfold N
  simp only [line_apply]
  apply HasDerivAt.fun_sum; intro i _
  have h1 : HasDerivAt (fun t : ℝ => z i + t * e i) (e i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e i)).const_add (z i)
  have := h1.pow 2
  refine this.congr_deriv ?_
  simp only [zero_mul, add_zero]
  push_cast; ring

lemma fderiv_line {F : (ι → ℝ) → ℝ} {F' : StrongDual ℝ (ι → ℝ)} {z : ι → ℝ}
    (hF : HasFDerivAt F F' z) (e : ι → ℝ) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => F (z + t • e)) d 0) : F' e = d := by
  have hline : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
  have hz : z + (0:ℝ) • e = z := by simp
  rw [← hz] at hF
  exact (hF.comp_hasDerivAt (0:ℝ) hline).unique hd

theorem main [Nonempty ι] (A : Tensor3 ι) (hA : IsSymmetric A) :
    ∃ lam : ℝ,
      IsGreatest {t : ℝ | ∃ z : ι → ℝ, l2norm z = 1 ∧ t = cubicForm A z} lam ∧
        IsUnitL2Eigenvalue A lam := by
  set S : Set (ι → ℝ) := {x | N x = 1} with hS
  have hNc : Continuous (N : (ι → ℝ) → ℝ) := by unfold N; fun_prop
  have hFc : Continuous (cubicForm A) := by unfold cubicForm; fun_prop
  have hl2 : ∀ x : ι → ℝ, l2norm x = 1 ↔ N x = 1 := by
    intro x; unfold l2norm N; exact Real.sqrt_eq_one
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_eq hNc continuous_const)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
        (Finset.mem_univ i)
      simp only [hS, Set.mem_setOf_eq, N] at hx
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hSne : (Pi.single i0 1 : ι → ℝ) ∈ S := by
    simp only [hS, Set.mem_setOf_eq, N]
    rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  obtain ⟨z, hzS, hzmax⟩ := hSc.exists_isMaxOn ⟨_, hSne⟩ hFc.continuousOn
  have hz1 : N z = 1 := hzS
  refine ⟨cubicForm A z, ⟨⟨z, (hl2 z).2 hz1, rfl⟩, ?_⟩, ?_⟩
  · rintro t ⟨x, hx, rfl⟩
    exact hzmax ((hl2 x).1 hx)
  -- Lagrange multipliers
  have hFd : ContDiff ℝ 1 (cubicForm A) := by unfold cubicForm; fun_prop
  have hNd : ContDiff ℝ 1 (N : (ι → ℝ) → ℝ) := by unfold N; fun_prop
  have hF' := hFd.contDiffAt.hasStrictFDerivAt one_ne_zero (x := z)
  have hN' := hNd.contDiffAt.hasStrictFDerivAt one_ne_zero (x := z)
  have hextr : IsLocalExtrOn (cubicForm A) {x | N x = N z} z := by
    rw [hz1]
    exact Or.inr (hzmax.localize)
  obtain ⟨a, b, hab, hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d hN' hF'
  set g : ι → ℝ := fun c => ∑ i, ∑ j, A i j c * z i * z j with hg
  have hcomp : ∀ c, a * (2 * z c) + b * (3 * g c) = 0 := by
    intro c
    have h := congrArg (fun L => L (Pi.single c 1)) hlin
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply] at h
    rw [fderiv_line hN'.hasFDerivAt _ (hasDerivAt_N_line z _),
      fderiv_line hF'.hasFDerivAt _ (hasDerivAt_cubic_line A z _)] at h
    have e1 : ∑ i, 2 * z i * (Pi.single c (1:ℝ) : ι → ℝ) i = 2 * z c := by
      rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
    have e2 : (∑ i, ∑ j, ∑ k, A i j k * ((Pi.single c (1:ℝ) : ι → ℝ) i * z j * z k +
        z i * (Pi.single c (1:ℝ) : ι → ℝ) j * z k + z i * z j * (Pi.single c (1:ℝ) : ι → ℝ) k))
        = 3 * g c := by
      set e : ι → ℝ := Pi.single c (1:ℝ) with he
      have hsingle : ∀ f : ι → ℝ, ∑ j, e j * f j = f c := by
        intro f; simp [he, Pi.single_apply]
      have T1 : ∑ i, ∑ j, ∑ k, A i j k * (e i * z j * z k) = ∑ j, ∑ k, A c j k * z j * z k := by
        have : ∀ i, ∑ j, ∑ k, A i j k * (e i * z j * z k) = e i * ∑ j, ∑ k, A i j k * z j * z k := by
          intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
        simp_rw [this]; exact hsingle (fun i => ∑ j, ∑ k, A i j k * z j * z k)
      have T2 : ∑ i, ∑ j, ∑ k, A i j k * (z i * e j * z k) = ∑ i, ∑ k, A i c k * z i * z k := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have : ∀ j, ∑ k, A i j k * (z i * e j * z k) = e j * ∑ k, A i j k * z i * z k := by
          intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
        simp_rw [this]; exact hsingle (fun j => ∑ k, A i j k * z i * z k)
      have T3 : ∑ i, ∑ j, ∑ k, A i j k * (z i * z j * e k) = ∑ i, ∑ j, A i j c * z i * z j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        have : ∀ k, A i j k * (z i * z j * e k) = e k * (A i j k * z i * z j) := by
          intro k; ring
        simp_rw [this]; exact hsingle (fun k => A i j k * z i * z j)
      have s1 : ∑ j, ∑ k, A c j k * z j * z k = ∑ i, ∑ j, A i j c * z i * z j := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
        rw [(hA c j k).2.2.1]
      have s2 : ∑ i, ∑ k, A i c k * z i * z k = ∑ i, ∑ j, A i j c * z i * z j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
        rw [(hA i c k).1]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [T1, T2, T3, s1, s2, hg]; ring
    rw [e1, e2] at h
    linarith
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := by
      intro ha0; exact hab (by simp [ha0, hb0])
    have : ∀ c, z c = 0 := by
      intro c; have := hcomp c; rw [hb0] at this
      have : a * (2 * z c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
    have : N z = 0 := by unfold N; simp [this]
    linarith
  set μ := -(2 * a) / (3 * b)
  have hgc : ∀ c, g c = μ * z c := by
    intro c
    have := hcomp c
    simp only [μ]
    field_simp
    linarith
  have hFz : cubicForm A z = ∑ k, g k * z k := by
    unfold cubicForm
    simp only [hg, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  have hμ : cubicForm A z = μ := by
    rw [hFz]
    simp only [hgc]
    have : ∑ k, μ * z k * z k = μ * N z := by
      unfold N; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this, hz1, mul_one]
  refine ⟨z, (hl2 z).2 hz1, fun k => ?_⟩
  rw [hμ]
  exact hgc k

end TensorSolB

open Classical in
lemma stab_symm {v : ℕ} (G : SimpleGraph (Fin v)) : IsSymmetric (stabTensor G) := by
  have key : ∀ a b c : Idx v, ({a, b, c} : Multiset (Idx v)) = {a, c, b} ∧
      ({a, b, c} : Multiset (Idx v)) = {b, a, c} := by
    intro a b c
    simp only [Multiset.insert_eq_cons]
    constructor
    · congr 1
      rw [← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap]
    · exact Multiset.cons_swap a b _
  have e1 : ∀ a b c, stabTensor G a b c = stabTensor G a c b := by
    intro a b c; unfold stabTensor; rw [(key a b c).1]
  have e2 : ∀ a b c, stabTensor G a b c = stabTensor G b a c := by
    intro a b c; unfold stabTensor; rw [(key a b c).2]
  intro i j k
  refine ⟨e1 i j k, e2 i j k, ?_, ?_, ?_⟩
  · rw [e2 i j k, e1 j i k]
  · rw [e1 i j k, e2 i k j]
  · rw [e1 i j k, e2 i k j, e1 k i j]

theorem solution {v : ℕ} (hv : 0 < v) (G : SimpleGraph (Fin v)) :
    ∃ lam : ℝ,
      IsGreatest {t : ℝ | ∃ z : Idx v → ℝ, l2norm z = 1 ∧ t = cubicForm (stabTensor G) z} lam ∧
        IsUnitL2Eigenvalue (stabTensor G) lam := by
  classical
  have : Nonempty (Idx v) := ⟨Sum.inl ⟨0, hv⟩⟩
  exact TensorSolB.main (stabTensor G) (stab_symm G)
