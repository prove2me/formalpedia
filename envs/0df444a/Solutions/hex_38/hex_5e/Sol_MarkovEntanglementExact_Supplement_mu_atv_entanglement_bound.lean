-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.mu_atv_entanglement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:45:14.888376+00:00
-- url     : https://prove2.me/submissions/37f04aea-fa26-4494-8e0c-8edc993e4fea

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_41.hex_64.Def_markov_entanglement_multi
import Definitions.hex_a4.hex_8a.Def_MarkovEntanglementExact_IsSeparableWitness
import Definitions.hex_23.hex_f9.Def_MarkovEntanglementExact_IsOccupancy
import Definitions.hex_07.hex_6c.Def_MarkovEntanglementExact_Supplement_muInducedNorm
import Definitions.hex_3e.hex_92.Def_MarkovEntanglementExact_Supplement_muATVDistA
import Definitions.hex_ef.hex_6b.Def_MarkovEntanglementExact_Supplement_muATVDistB
import Definitions.hex_0f.hex_a7.Def_MarkovEntanglementExact_Supplement_muEntanglementA
import Definitions.hex_83.hex_f0.Def_MarkovEntanglementExact_Supplement_muEntanglementB

open scoped BigOperators
open MarkovEntanglement

open MarkovEntanglementExact
open MarkovEntanglementExact.Supplement

/-- **Theorem 5** (entanglement measured by `μ`-weighted agent-wise total variation). Let `P` be
a transition matrix on the joint state-action pairs of two agents, `μ` a stationary distribution
of `P` with positive agent marginals, `P^π_A`, `P^π_B` the local transitions of Eq. (2), and
`E_A(P)`, `E_B(P)` the measures of Eq. (4) under the `μ`-weighted agent-wise total variation
distance of Definition 8.

1. For every optimal solution `Q = Σ_j x_j P^(j)_A ⊗ P^(j)_B ∈ P_SEP` of Eq. (4) for agent `A`,
   with `P_A = Σ_j x_j P^(j)_A`: `‖P^π_A − P_A‖_{μ_A,∞} ≤ 2E_A(P)`, where `μ_A` is the
   `A`-marginal of `μ` (the stationary distribution of `P^π_A`, Lemma 5); likewise for `B`.
2. For `0 ≤ γ < 1` and local rewards with `|r_A| ≤ r^A_max`, `|r_B| ≤ r^B_max`:
   `‖Q_AB − (Q_A ⊗ e + e ⊗ Q_B)‖_μ ≤ 4γ(E_A(P) r^A_max + E_B(P) r^B_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 5, p.19, with
Definition 8 and the induced norm `‖·‖_{µ,∞}`, p.19, and Lemma 5, p.38.

**Formalization Note.** `P` is any transition matrix on `XA × XB`; `μ` is stationary
(`IsStationary`) but not assumed unique, and positive only on agent marginals. The paper's
`μ^π_i` is taken to be the agent marginal of `μ`, which Lemma 5 shows is stationary for `P^π_i`
(a stationary distribution of `P^π_i` need not be unique). The optimal solution is quantified
universally; `‖y‖_μ = Σ μ |y|` is the published `muNorm`. -/
theorem solution
    {XA XB : Type*} [Fintype XA] [Fintype XB] [DecidableEq XA] [DecidableEq XB]
    (P : Matrix (XA × XB) (XA × XB) ℝ) (hP : IsTransitionMatrix P)
    (μ : XA × XB → ℝ) (hμ : IsOccupancy μ) (hstat : IsStationary P μ)
    (PπA : Matrix XA XA ℝ) (PπB : Matrix XB XB ℝ)
    (hPπA : IsLocalTransitionA P μ PπA) (hPπB : IsLocalTransitionB P μ PπB) :
    (∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
        (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
        IsSeparableWitness Q K x PAj PBj → IsTransitionMatrix Q →
        muATVDistA μ P Q = muEntanglementA μ P →
          muInducedNorm (marginalA μ) (PπA - ∑ k, x k • PAj k) ≤ 2 * muEntanglementA μ P) ∧
    (∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
        (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
        IsSeparableWitness Q K x PAj PBj → IsTransitionMatrix Q →
        muATVDistB μ P Q = muEntanglementB μ P →
          muInducedNorm (marginalB μ) (PπB - ∑ k, x k • PBj k) ≤ 2 * muEntanglementB μ P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (rA : XA → ℝ) (rB : XB → ℝ) (rAmax rBmax : ℝ),
        (∀ a, |rA a| ≤ rAmax) → (∀ b, |rB b| ≤ rBmax) →
        ∀ (QAB : XA × XB → ℝ) (QA : XA → ℝ) (QB : XB → ℝ),
          IsBellmanQ P (fun p => rA p.1 + rB p.2) γ QAB →
          IsBellmanQ PπA rA γ QA → IsBellmanQ PπB rB γ QB →
          muNorm μ (fun p => QAB p - (QA p.1 + QB p.2)) ≤
            4 * γ * (muEntanglementA μ P * rAmax + muEntanglementB μ P * rBmax) /
              (1 - γ) ^ 2 := by
                obtain ⟨hμ0, hμ1, hμA, hμB⟩ := hμ
                have hne : Nonempty (XA × XB) := by
                  by_contra h
                  rw [not_nonempty_iff] at h
                  simp at hμ1
                have hneA : Nonempty XA := ⟨(Classical.arbitrary (XA × XB)).1⟩
                have hneB : Nonempty XB := ⟨(Classical.arbitrary (XA × XB)).2⟩
                have hPπA_tm : IsTransitionMatrix PπA := by
                  constructor
                  · intro a a'
                    have h : 0 ≤ marginalA μ a * PπA a a' := by
                      rw [hPπA a a']
                      exact Finset.sum_nonneg (fun b _ => mul_nonneg (hμ0 _)
                        (Finset.sum_nonneg (fun b' _ => hP.1 _ _)))
                    exact (mul_nonneg_iff_of_pos_left (hμA a)).mp h
                  · intro a
                    have h : marginalA μ a * ∑ a', PπA a a' = marginalA μ a * 1 := by
                      rw [Finset.mul_sum]
                      simp_rw [hPπA a]
                      rw [Finset.sum_comm, mul_one]
                      unfold marginalA
                      apply Finset.sum_congr rfl
                      intro b _
                      rw [← Finset.mul_sum]
                      have := hP.2 (a, b)
                      rw [Fintype.sum_prod_type] at this
                      rw [this, mul_one]
                    exact mul_left_cancel₀ (hμA a).ne' h
                have hPπB_tm : IsTransitionMatrix PπB := by
                  constructor
                  · intro b b'
                    have h : 0 ≤ marginalB μ b * PπB b b' := by
                      rw [hPπB b b']
                      exact Finset.sum_nonneg (fun a _ => mul_nonneg (hμ0 _)
                        (Finset.sum_nonneg (fun a' _ => hP.1 _ _)))
                    exact (mul_nonneg_iff_of_pos_left (hμB b)).mp h
                  · intro b
                    have h : marginalB μ b * ∑ b', PπB b b' = marginalB μ b * 1 := by
                      rw [Finset.mul_sum]
                      simp_rw [hPπB b]
                      rw [Finset.sum_comm, mul_one]
                      unfold marginalB
                      apply Finset.sum_congr rfl
                      intro a _
                      rw [← Finset.mul_sum]
                      have := hP.2 (a, b)
                      rw [Fintype.sum_prod_type_right] at this
                      rw [this, mul_one]
                    exact mul_left_cancel₀ (hμB b).ne' h
                have hbound : ∀ (M : Matrix (XA × XB) (XA × XB) ℝ) (z : XA × XB → ℝ), (∀ q, |z q| ≤ 1) →
                    muNorm μ (Matrix.mulVec M z) ≤ ∑ p, μ p * ∑ q, |M p q| := by
                  intro M z hz
                  unfold muNorm
                  apply Finset.sum_le_sum
                  intro p _
                  apply mul_le_mul_of_nonneg_left _ (hμ0 p)
                  simp only [Matrix.mulVec, dotProduct]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
                  rw [abs_mul]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hz q)
                have hmuNorm_nonneg : ∀ z : XA × XB → ℝ, 0 ≤ muNorm μ z := fun z =>
                  Finset.sum_nonneg fun p _ => mul_nonneg (hμ0 p) (abs_nonneg _)
                have hATVA_nonneg : ∀ Q, 0 ≤ muATVDistA μ P Q := by
                  intro Q
                  unfold muATVDistA
                  exact mul_nonneg (by norm_num) (Real.iSup_nonneg fun _ => hmuNorm_nonneg _)
                have hATVB_nonneg : ∀ Q, 0 ≤ muATVDistB μ P Q := by
                  intro Q
                  unfold muATVDistB
                  exact mul_nonneg (by norm_num) (Real.iSup_nonneg fun _ => hmuNorm_nonneg _)
                have L1A : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (y : XA → ℝ),
                    muNorm μ (Matrix.mulVec (P - Q) fun q => y q.1) ≤ 2 * muATVDistA μ P Q * ‖y‖ := by
                  intro Q y
                  have hbdd : BddAbove (Set.range fun x : {x : XA → ℝ // ‖x‖ = 1} =>
                      muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.1)) := by
                    refine ⟨∑ p, μ p * ∑ q, |(P - Q) p q|, ?_⟩
                    rintro _ ⟨x, rfl⟩
                    apply hbound
                    intro q
                    have hx := norm_le_pi_norm x.1 q.1
                    rw [x.2] at hx
                    simpa [Real.norm_eq_abs] using hx
                  by_cases hy : ‖y‖ = 0
                  · have : y = 0 := norm_eq_zero.mp hy
                    subst this
                    simp [muNorm, Matrix.mulVec, dotProduct]
                  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
                    let x : {x : XA → ℝ // ‖x‖ = 1} := ⟨‖y‖⁻¹ • y, by
                      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy]⟩
                    have h1 := le_ciSup hbdd x
                    have h2 : muNorm μ (Matrix.mulVec (P - Q) fun q => y q.1) =
                        ‖y‖ * muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.1) := by
                      simp only [muNorm, Matrix.mulVec, dotProduct, x, Pi.smul_apply, smul_eq_mul]
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro p _
                      have : ∑ q, (P - Q) p q * (‖y‖⁻¹ * y q.1) = ‖y‖⁻¹ * ∑ q, (P - Q) p q * y q.1 := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro q _
                        ring
                      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hypos)]
                      field_simp
                    unfold muATVDistA
                    rw [h2]
                    calc ‖y‖ * muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.1)
                        ≤ ‖y‖ * ⨆ x : {x : XA → ℝ // ‖x‖ = 1}, muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.1) :=
                          mul_le_mul_of_nonneg_left h1 hypos.le
                      _ = _ := by ring
                have L1B : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (y : XB → ℝ),
                    muNorm μ (Matrix.mulVec (P - Q) fun q => y q.2) ≤ 2 * muATVDistB μ P Q * ‖y‖ := by
                  intro Q y
                  have hbdd : BddAbove (Set.range fun x : {x : XB → ℝ // ‖x‖ = 1} =>
                      muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.2)) := by
                    refine ⟨∑ p, μ p * ∑ q, |(P - Q) p q|, ?_⟩
                    rintro _ ⟨x, rfl⟩
                    apply hbound
                    intro q
                    have hx := norm_le_pi_norm x.1 q.2
                    rw [x.2] at hx
                    simpa [Real.norm_eq_abs] using hx
                  by_cases hy : ‖y‖ = 0
                  · have : y = 0 := norm_eq_zero.mp hy
                    subst this
                    simp [muNorm, Matrix.mulVec, dotProduct]
                  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
                    let x : {x : XB → ℝ // ‖x‖ = 1} := ⟨‖y‖⁻¹ • y, by
                      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy]⟩
                    have h1 := le_ciSup hbdd x
                    have h2 : muNorm μ (Matrix.mulVec (P - Q) fun q => y q.2) =
                        ‖y‖ * muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.2) := by
                      simp only [muNorm, Matrix.mulVec, dotProduct, x, Pi.smul_apply, smul_eq_mul]
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro p _
                      have : ∑ q, (P - Q) p q * (‖y‖⁻¹ * y q.2) = ‖y‖⁻¹ * ∑ q, (P - Q) p q * y q.2 := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro q _
                        ring
                      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hypos)]
                      field_simp
                    unfold muATVDistB
                    rw [h2]
                    calc ‖y‖ * muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.2)
                        ≤ ‖y‖ * ⨆ x : {x : XB → ℝ // ‖x‖ = 1}, muNorm μ (Matrix.mulVec (P - Q) fun q => x.1 q.2) :=
                          mul_le_mul_of_nonneg_left h1 hypos.le
                      _ = _ := by ring
                have hQrowA : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj →
                    ∀ a b a', ∑ b', Q (a, b) (a', b') = (∑ k, x k • PAj k) a a' := by
                  intro Q K x PAj PBj hW a b a'
                  obtain ⟨hA, hB, hx, hQ⟩ := hW
                  rw [hQ]
                  simp only [Matrix.sum_apply, Matrix.smul_apply, tensorProd, smul_eq_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [← Finset.mul_sum, ← Finset.mul_sum, (hB k).2 b, mul_one]
                have hQrowB : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj →
                    ∀ a b b', ∑ a', Q (a, b) (a', b') = (∑ k, x k • PBj k) b b' := by
                  intro Q K x PAj PBj hW a b b'
                  obtain ⟨hA, hB, hx, hQ⟩ := hW
                  rw [hQ]
                  simp only [Matrix.sum_apply, Matrix.smul_apply, tensorProd, smul_eq_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro k _
                  simp_rw [mul_comm (PAj k a _) (PBj k b b')]
                  rw [← Finset.mul_sum, ← Finset.mul_sum, (hA k).2 a, mul_one]
                have L2A : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj → ∀ y : XA → ℝ,
                    ∑ a, marginalA μ a * |Matrix.mulVec (PπA - ∑ k, x k • PAj k) y a| ≤
                      muNorm μ (Matrix.mulVec (P - Q) fun q => y q.1) := by
                  intro Q K x PAj PBj hW y
                  set PA := ∑ k, x k • PAj k with hPA
                  have e1 : ∀ a a', marginalA μ a * (PπA - PA) a a' =
                      ∑ b, μ (a, b) * ∑ b', (P - Q) (a, b) (a', b') := by
                    intro a a'
                    rw [Matrix.sub_apply, mul_sub, hPπA a a']
                    have : marginalA μ a * PA a a' = ∑ b, μ (a, b) * ∑ b', Q (a, b) (a', b') := by
                      simp_rw [hQrowA Q K x PAj PBj hW]
                      unfold marginalA
                      rw [Finset.sum_mul]
                    rw [this, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro b _
                    rw [← mul_sub, ← Finset.sum_sub_distrib]
                    rfl
                  have hid : ∀ a, marginalA μ a * Matrix.mulVec (PπA - PA) y a =
                      ∑ b, μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.1) (a, b) := by
                    intro a
                    calc marginalA μ a * Matrix.mulVec (PπA - PA) y a
                        = ∑ a', (marginalA μ a * (PπA - PA) a a') * y a' := by
                          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
                      _ = ∑ a', (∑ b, μ (a, b) * ∑ b', (P - Q) (a, b) (a', b')) * y a' := by
                          simp_rw [e1]
                      _ = _ := by
                          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul,
                            Finset.mul_sum]
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro b _
                          apply Finset.sum_congr rfl
                          intro a' _
                          apply Finset.sum_congr rfl
                          intro b' _
                          ring
                  unfold muNorm
                  rw [Fintype.sum_prod_type]
                  apply Finset.sum_le_sum
                  intro a _
                  calc marginalA μ a * |Matrix.mulVec (PπA - PA) y a|
                      = |marginalA μ a * Matrix.mulVec (PπA - PA) y a| := by
                        rw [abs_mul, abs_of_pos (hμA a)]
                    _ = |∑ b, μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.1) (a, b)| := by rw [hid]
                    _ ≤ ∑ b, |μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.1) (a, b)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = _ := Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (hμ0 _)]
                have L2B : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj → ∀ y : XB → ℝ,
                    ∑ b, marginalB μ b * |Matrix.mulVec (PπB - ∑ k, x k • PBj k) y b| ≤
                      muNorm μ (Matrix.mulVec (P - Q) fun q => y q.2) := by
                  intro Q K x PAj PBj hW y
                  set PB := ∑ k, x k • PBj k with hPB
                  have e1 : ∀ b b', marginalB μ b * (PπB - PB) b b' =
                      ∑ a, μ (a, b) * ∑ a', (P - Q) (a, b) (a', b') := by
                    intro b b'
                    rw [Matrix.sub_apply, mul_sub, hPπB b b']
                    have : marginalB μ b * PB b b' = ∑ a, μ (a, b) * ∑ a', Q (a, b) (a', b') := by
                      simp_rw [hQrowB Q K x PAj PBj hW]
                      unfold marginalB
                      rw [Finset.sum_mul]
                    rw [this, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [← mul_sub, ← Finset.sum_sub_distrib]
                    rfl
                  have hid : ∀ b, marginalB μ b * Matrix.mulVec (PπB - PB) y b =
                      ∑ a, μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.2) (a, b) := by
                    intro b
                    calc marginalB μ b * Matrix.mulVec (PπB - PB) y b
                        = ∑ b', (marginalB μ b * (PπB - PB) b b') * y b' := by
                          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
                      _ = ∑ b', (∑ a, μ (a, b) * ∑ a', (P - Q) (a, b) (a', b')) * y b' := by
                          simp_rw [e1]
                      _ = _ := by
                          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_mul,
                            Finset.mul_sum]
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro a _
                          apply Finset.sum_congr rfl
                          intro b' _
                          apply Finset.sum_congr rfl
                          intro a' _
                          ring
                  unfold muNorm
                  rw [Fintype.sum_prod_type_right]
                  apply Finset.sum_le_sum
                  intro b _
                  calc marginalB μ b * |Matrix.mulVec (PπB - PB) y b|
                      = |marginalB μ b * Matrix.mulVec (PπB - PB) y b| := by
                        rw [abs_mul, abs_of_pos (hμB b)]
                    _ = |∑ a, μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.2) (a, b)| := by rw [hid]
                    _ ≤ ∑ a, |μ (a, b) * (Matrix.mulVec (P - Q) fun q => y q.2) (a, b)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = _ := Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hμ0 _)]
                refine ⟨?_, ?_, ?_⟩
                · intro Q K x PAj PBj hW _ hopt
                  rw [← hopt]
                  unfold muInducedNorm
                  apply Real.iSup_le
                  · intro y
                    have h1 := L2A Q K x PAj PBj hW y.1
                    have h2 := L1A Q y.1
                    rw [y.2, mul_one] at h2
                    unfold muNorm
                    linarith
                  · linarith [hATVA_nonneg Q]
                · intro Q K x PAj PBj hW _ hopt
                  rw [← hopt]
                  unfold muInducedNorm
                  apply Real.iSup_le
                  · intro y
                    have h1 := L2B Q K x PAj PBj hW y.1
                    have h2 := L1B Q y.1
                    rw [y.2, mul_one] at h2
                    unfold muNorm
                    linarith
                  · linarith [hATVB_nonneg Q]
                intro γ hγ0 hγ1 rA rB rAmax rBmax hrA hrB QAB QA QB hQAB hQA hQB
                have GA : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj → ∀ w : XA → ℝ,
                    muNorm μ (fun p => ∑ q, P p q * w q.1 - ∑ a', PπA p.1 a' * w a') ≤
                      4 * muATVDistA μ P Q * ‖w‖ := by
                  intro Q K x PAj PBj hW w
                  have hpt : ∀ p : XA × XB, (∑ q, P p q * w q.1 - ∑ a', PπA p.1 a' * w a') =
                      (Matrix.mulVec (P - Q) fun q => w q.1) p -
                        Matrix.mulVec (PπA - ∑ k, x k • PAj k) w p.1 := by
                    intro p
                    obtain ⟨a, b⟩ := p
                    have hq : ∑ q, Q (a, b) q * w q.1 = ∑ a', (∑ k, x k • PAj k) a a' * w a' := by
                      rw [Fintype.sum_prod_type]
                      apply Finset.sum_congr rfl
                      intro a' _
                      rw [← hQrowA Q K x PAj PBj hW a b a', Finset.sum_mul]
                    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
                    rw [hq]
                    ring
                  have hsplit : muNorm μ (fun p => ∑ q, P p q * w q.1 - ∑ a', PπA p.1 a' * w a') ≤
                      muNorm μ (Matrix.mulVec (P - Q) fun q => w q.1) +
                        ∑ a, marginalA μ a * |Matrix.mulVec (PπA - ∑ k, x k • PAj k) w a| := by
                    have : ∑ a, marginalA μ a * |Matrix.mulVec (PπA - ∑ k, x k • PAj k) w a| =
                        ∑ p : XA × XB, μ p * |Matrix.mulVec (PπA - ∑ k, x k • PAj k) w p.1| := by
                      rw [Fintype.sum_prod_type]
                      unfold marginalA
                      simp_rw [Finset.sum_mul]
                    rw [this]
                    unfold muNorm
                    rw [← Finset.sum_add_distrib]
                    apply Finset.sum_le_sum
                    intro p _
                    beta_reduce
                    rw [hpt p, ← mul_add]
                    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hμ0 p)
                  have h1 := L2A Q K x PAj PBj hW w
                  have h2 := L1A Q w
                  linarith
                have GB : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness Q K x PAj PBj → ∀ w : XB → ℝ,
                    muNorm μ (fun p => ∑ q, P p q * w q.2 - ∑ b', PπB p.2 b' * w b') ≤
                      4 * muATVDistB μ P Q * ‖w‖ := by
                  intro Q K x PAj PBj hW w
                  have hpt : ∀ p : XA × XB, (∑ q, P p q * w q.2 - ∑ b', PπB p.2 b' * w b') =
                      (Matrix.mulVec (P - Q) fun q => w q.2) p -
                        Matrix.mulVec (PπB - ∑ k, x k • PBj k) w p.2 := by
                    intro p
                    obtain ⟨a, b⟩ := p
                    have hq : ∑ q, Q (a, b) q * w q.2 = ∑ b', (∑ k, x k • PBj k) b b' * w b' := by
                      rw [Fintype.sum_prod_type_right]
                      apply Finset.sum_congr rfl
                      intro b' _
                      rw [← hQrowB Q K x PAj PBj hW a b b', Finset.sum_mul]
                    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
                    rw [hq]
                    ring
                  have hsplit : muNorm μ (fun p => ∑ q, P p q * w q.2 - ∑ b', PπB p.2 b' * w b') ≤
                      muNorm μ (Matrix.mulVec (P - Q) fun q => w q.2) +
                        ∑ b, marginalB μ b * |Matrix.mulVec (PπB - ∑ k, x k • PBj k) w b| := by
                    have : ∑ b, marginalB μ b * |Matrix.mulVec (PπB - ∑ k, x k • PBj k) w b| =
                        ∑ p : XA × XB, μ p * |Matrix.mulVec (PπB - ∑ k, x k • PBj k) w p.2| := by
                      rw [Fintype.sum_prod_type_right]
                      unfold marginalB
                      simp_rw [Finset.sum_mul]
                    rw [this]
                    unfold muNorm
                    rw [← Finset.sum_add_distrib]
                    apply Finset.sum_le_sum
                    intro p _
                    beta_reduce
                    rw [hpt p, ← mul_add]
                    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hμ0 p)
                  have h1 := L2B Q K x PAj PBj hW w
                  have h2 := L1B Q w
                  linarith
                have hcontr : ∀ z : XA × XB → ℝ, muNorm μ (fun p => ∑ q, P p q * z q) ≤ muNorm μ z := by
                  intro z
                  unfold muNorm
                  calc ∑ p, μ p * |∑ q, P p q * z q| ≤ ∑ p, μ p * ∑ q, P p q * |z q| := by
                        apply Finset.sum_le_sum
                        intro p _
                        apply mul_le_mul_of_nonneg_left _ (hμ0 p)
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        apply Finset.sum_congr rfl
                        intro q _
                        rw [abs_mul, abs_of_nonneg (hP.1 p q)]
                    _ = ∑ q, (∑ p, μ p * P p q) * |z q| := by
                        simp_rw [Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm]
                        apply Finset.sum_congr rfl
                        intro q _
                        apply Finset.sum_congr rfl
                        intro p _
                        ring
                    _ = ∑ q, μ q * |z q| := Finset.sum_congr rfl fun q _ => by rw [hstat q]
                have hrAnn : 0 ≤ rAmax := (abs_nonneg _).trans (hrA (Classical.arbitrary XA))
                have hrBnn : 0 ≤ rBmax := (abs_nonneg _).trans (hrB (Classical.arbitrary XB))
                have h1g : 0 < 1 - γ := by linarith
                have hQAbound : ‖QA‖ ≤ rAmax / (1 - γ) := by
                  obtain ⟨a0, ha0⟩ := Finite.exists_max (fun a => |QA a|)
                  have hle : |QA a0| ≤ rAmax + γ * |QA a0| := by
                    nth_rewrite 1 [hQA a0]
                    refine (abs_add_le _ _).trans (add_le_add (hrA a0) ?_)
                    rw [abs_mul, abs_of_nonneg hγ0]
                    apply mul_le_mul_of_nonneg_left _ hγ0
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc ∑ j, |PπA a0 j * QA j| ≤ ∑ j, PπA a0 j * |QA a0| := by
                          apply Finset.sum_le_sum
                          intro j _
                          rw [abs_mul, abs_of_nonneg (hPπA_tm.1 a0 j)]
                          exact mul_le_mul_of_nonneg_left (ha0 j) (hPπA_tm.1 a0 j)
                      _ = |QA a0| := by rw [← Finset.sum_mul, hPπA_tm.2 a0, one_mul]
                  have hb : |QA a0| ≤ rAmax / (1 - γ) := by
                    rw [le_div_iff₀ h1g]; linarith
                  rw [pi_norm_le_iff_of_nonneg (div_nonneg hrAnn h1g.le)]
                  intro a
                  rw [Real.norm_eq_abs]
                  exact (ha0 a).trans hb
                have hQBbound : ‖QB‖ ≤ rBmax / (1 - γ) := by
                  obtain ⟨b0, hb0⟩ := Finite.exists_max (fun b => |QB b|)
                  have hle : |QB b0| ≤ rBmax + γ * |QB b0| := by
                    nth_rewrite 1 [hQB b0]
                    refine (abs_add_le _ _).trans (add_le_add (hrB b0) ?_)
                    rw [abs_mul, abs_of_nonneg hγ0]
                    apply mul_le_mul_of_nonneg_left _ hγ0
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc ∑ j, |PπB b0 j * QB j| ≤ ∑ j, PπB b0 j * |QB b0| := by
                          apply Finset.sum_le_sum
                          intro j _
                          rw [abs_mul, abs_of_nonneg (hPπB_tm.1 b0 j)]
                          exact mul_le_mul_of_nonneg_left (hb0 j) (hPπB_tm.1 b0 j)
                      _ = |QB b0| := by rw [← Finset.sum_mul, hPπB_tm.2 b0, one_mul]
                  have hb : |QB b0| ≤ rBmax / (1 - γ) := by
                    rw [le_div_iff₀ h1g]; linarith
                  rw [pi_norm_le_iff_of_nonneg (div_nonneg hrBnn h1g.le)]
                  intro b
                  rw [Real.norm_eq_abs]
                  exact (hb0 b).trans hb
                set D : XA × XB → ℝ := fun p => QAB p - (QA p.1 + QB p.2) with hD
                set gA : XA × XB → ℝ := fun p => ∑ q, P p q * QA q.1 - ∑ a', PπA p.1 a' * QA a' with hgA
                set gB : XA × XB → ℝ := fun p => ∑ q, P p q * QB q.2 - ∑ b', PπB p.2 b' * QB b' with hgB
                have hDeq : ∀ p, D p = γ * ((∑ q, P p q * D q) + gA p + gB p) := by
                  intro p
                  simp only [hD, hgA, hgB]
                  rw [hQAB p, hQA p.1, hQB p.2]
                  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                  ring
                have hDle : muNorm μ D ≤ γ * (muNorm μ D + muNorm μ gA + muNorm μ gB) := by
                  have hc := hcontr D
                  have : muNorm μ D ≤ γ * (muNorm μ (fun p => ∑ q, P p q * D q) + muNorm μ gA + muNorm μ gB) := by
                    unfold muNorm
                    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    apply Finset.sum_le_sum
                    intro p _
                    beta_reduce
                    rw [hDeq p, abs_mul, abs_of_nonneg hγ0]
                    have h3 := abs_add_three (∑ q, P p q * D q) (gA p) (gB p)
                    have := mul_nonneg (mul_nonneg (hμ0 p) hγ0) (sub_nonneg.mpr h3)
                    nlinarith
                  nlinarith
                have main : ∀ (QsA : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                    (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                    IsSeparableWitness QsA K x PAj PBj →
                    ∀ (QsB : Matrix (XA × XB) (XA × XB) ℝ) (K' : ℕ) (x' : Fin K' → ℝ)
                    (PAj' : Fin K' → Matrix XA XA ℝ) (PBj' : Fin K' → Matrix XB XB ℝ),
                    IsSeparableWitness QsB K' x' PAj' PBj' →
                    muNorm μ D ≤ (4 * γ * rAmax / (1 - γ) ^ 2) * muATVDistA μ P QsA +
                      ((4 * γ * rBmax / (1 - γ) ^ 2) * muATVDistB μ P QsB) := by
                  intro QsA K x PAj PBj hWA QsB K' x' PAj' PBj' hWB
                  have hA := GA QsA K x PAj PBj hWA QA
                  have hB := GB QsB K' x' PAj' PBj' hWB QB
                  have dA0 := hATVA_nonneg QsA
                  have dB0 := hATVB_nonneg QsB
                  have hA' : muNorm μ gA ≤ 4 * muATVDistA μ P QsA * (rAmax / (1 - γ)) :=
                    hA.trans (mul_le_mul_of_nonneg_left hQAbound (by linarith))
                  have hB' : muNorm μ gB ≤ 4 * muATVDistB μ P QsB * (rBmax / (1 - γ)) :=
                    hB.trans (mul_le_mul_of_nonneg_left hQBbound (by linarith))
                  have key : (1 - γ) * muNorm μ D ≤
                      γ * (4 * muATVDistA μ P QsA * (rAmax / (1 - γ)) +
                        4 * muATVDistB μ P QsB * (rBmax / (1 - γ))) := by
                    nlinarith
                  have e : (4 * γ * rAmax / (1 - γ) ^ 2) * muATVDistA μ P QsA +
                      ((4 * γ * rBmax / (1 - γ) ^ 2) * muATVDistB μ P QsB) =
                      γ * (4 * muATVDistA μ P QsA * (rAmax / (1 - γ)) +
                        4 * muATVDistB μ P QsB * (rBmax / (1 - γ))) / (1 - γ) := by
                    field_simp
                  rw [e, le_div_iff₀ h1g]
                  linarith
                have infl : ∀ (S : Set ℝ) (L κ R : ℝ), S.Nonempty → 0 ≤ κ →
                    (∀ d ∈ S, L ≤ κ * d + R) → L ≤ κ * sInf S + R := by
                  intro S L κ R hS hκ H
                  rcases eq_or_lt_of_le hκ with h | h
                  · subst h
                    obtain ⟨d, hd⟩ := hS
                    simpa using H d hd
                  · have : (L - R) / κ ≤ sInf S :=
                      le_csInf hS (fun d hd => by rw [div_le_iff₀ h]; linarith [H d hd])
                    rw [div_le_iff₀ h] at this
                    linarith
                have tm1A : IsTransitionMatrix (1 : Matrix XA XA ℝ) := by
                  constructor
                  · intro i j
                    rw [Matrix.one_apply]
                    split_ifs <;> norm_num
                  · intro i
                    simp [Matrix.one_apply]
                have tm1B : IsTransitionMatrix (1 : Matrix XB XB ℝ) := by
                  constructor
                  · intro i j
                    rw [Matrix.one_apply]
                    split_ifs <;> norm_num
                  · intro i
                    simp [Matrix.one_apply]
                have hsep0 : IsSeparable (tensorProd (1 : Matrix XA XA ℝ) (1 : Matrix XB XB ℝ)) :=
                  ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => tm1A, fun _ => tm1B, by simp, by simp⟩
                have htm0 : IsTransitionMatrix (tensorProd (1 : Matrix XA XA ℝ) (1 : Matrix XB XB ℝ)) := by
                  constructor
                  · intro p q
                    exact mul_nonneg (tm1A.1 _ _) (tm1B.1 _ _)
                  · intro p
                    simp [tensorProd, Matrix.one_apply, Fintype.sum_prod_type]
                have hSA : ({d : ℝ | ∃ Q : Matrix (XA × XB) (XA × XB) ℝ,
                    IsSeparable Q ∧ IsTransitionMatrix Q ∧ d = muATVDistA μ P Q}).Nonempty :=
                  ⟨_, _, hsep0, htm0, rfl⟩
                have hSB : ({d : ℝ | ∃ Q : Matrix (XA × XB) (XA × XB) ℝ,
                    IsSeparable Q ∧ IsTransitionMatrix Q ∧ d = muATVDistB μ P Q}).Nonempty :=
                  ⟨_, _, hsep0, htm0, rfl⟩
                have hcA : 0 ≤ 4 * γ * rAmax / (1 - γ) ^ 2 := by positivity
                have hcB : 0 ≤ 4 * γ * rBmax / (1 - γ) ^ 2 := by positivity
                have step1 : ∀ dB ∈ {d : ℝ | ∃ Q : Matrix (XA × XB) (XA × XB) ℝ,
                    IsSeparable Q ∧ IsTransitionMatrix Q ∧ d = muATVDistB μ P Q},
                    muNorm μ D ≤ (4 * γ * rBmax / (1 - γ) ^ 2) * dB +
                      (4 * γ * rAmax / (1 - γ) ^ 2) * muEntanglementA μ P := by
                  rintro dB ⟨QsB, ⟨K', x', PAj', PBj', hWB⟩, _, rfl⟩
                  have := infl _ (muNorm μ D) (4 * γ * rAmax / (1 - γ) ^ 2)
                    ((4 * γ * rBmax / (1 - γ) ^ 2) * muATVDistB μ P QsB) hSA hcA (by
                      rintro dA ⟨QsA, ⟨K, x, PAj, PBj, hWA⟩, _, rfl⟩
                      exact main QsA K x PAj PBj hWA QsB K' x' PAj' PBj' hWB)
                  unfold muEntanglementA
                  linarith
                have := infl _ (muNorm μ D) (4 * γ * rBmax / (1 - γ) ^ 2)
                  ((4 * γ * rAmax / (1 - γ) ^ 2) * muEntanglementA μ P) hSB hcB step1
                have e : 4 * γ * (muEntanglementA μ P * rAmax + muEntanglementB μ P * rBmax) / (1 - γ) ^ 2 =
                    (4 * γ * rBmax / (1 - γ) ^ 2) * muEntanglementB μ P +
                      (4 * γ * rAmax / (1 - γ) ^ 2) * muEntanglementA μ P := by ring
                rw [e]
                unfold muEntanglementB
                exact this
