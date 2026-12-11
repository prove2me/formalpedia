-- Prove2me | Definitions.hex_a2.hex_d8.Def_HodgeComputerPolarizedK3RemainderSymmetry
-- name    : HodgeComputerPolarizedK3RemainderSymmetry
-- status  : Definition
-- author  : @karlmpac
-- created : 2026-12-11T12:35:23.032168+00:00
-- url     : https://prove2.me/theorems/a2d8f12c-00a6-5056-8508-996a02187ffc
-- title:
--   Block-swap involution and twist symmetrization for the polarized K3 remainder
-- statement:
--   The sextic $F$ of the polarized K3 remainder instance is invariant under the block-swap involution $\sigma$ acting on the six homogeneous coordinates $(X_0,X_1,X_2,Y_0,Y_1,Y_2)$ by $X_i \mapsto X_i$ and $Y_i \mapsto -Y_i$, while the source $A = X_0X_1X_2Y_0Y_1Y_2$ and the pole factor $S = (X_0Y_0)^5$ are anti-invariant. This file formalizes $\sigma$ as a $\mathbb{C}$-algebra endomorphism of the ambient polynomial ring, together with its sign character $\varepsilon$ ($\varepsilon_i = -1$ on the $Y$-block, $+1$ on the $X$-block), and establishes the basic parity calculus:
--
--   $$\sigma F = F, \qquad \sigma A = -A, \qquad \sigma S = -S, \qquad \sigma(\partial_i p) = \varepsilon_i \cdot \partial_i(\sigma p).$$
--
--   The central result is the anti-equivariance of the normal-chart residue under the twist $W_j \mapsto \varepsilon_{j+1}\,\sigma(W_j)$:
--
--   $$\sigma\big(\operatorname{residue}(W)\big) = -\,\operatorname{residue}\big(j \mapsto \varepsilon_{j+1}\,\sigma(W_j)\big),$$
--
--   together with the affinity of the residue in $W$ and the fact that $\sigma$ preserves homogeneity. Since $\sigma^2 = \mathrm{id}$, averaging $W \mapsto \tfrac12(W + \mathrm{twist}(W))$ maps every homogeneous solution of the residue equation $\operatorname{residue}(W) = F \cdot Q$ to a twist-invariant one, so the general solvability problem is equivalent to the twist-invariant one, in which each degree-11 component $W_j$ is constrained to a single $\sigma$-parity class ($\sigma(W_j) = \varepsilon_{j+1} W_j$): the number of unknowns is halved.
-- source:
--   hodge-computer/sextics, instance polarized-k3-remainder (data/polarized-k3-remainder/instance.rec, why.md); block-swap structure F = (f(U)+f(V))/2 with U = X+Y, V = X-Y, https://github.com/hodge-computer/sextics

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option allowUnsafeReducibility true

noncomputable section

open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial
open scoped BigOperators

attribute [reducible] HodgeComputer.PolarizedK3Remainder.n

namespace HodgeComputer.PolarizedK3Remainder.Symmetry

/-! ### The block-swap involution

The instance `F` is invariant under the involution σ : X ↦ X, Y ↦ −Y acting on the
six homogeneous coordinates, while `A` and `S₀ = (X₀X₃)⁵` are anti-invariant. -/

/-- The sign character of σ on the variables: `-1` on the `Y`-block (indices 3, 4, 5). -/
def eps (i : Fin 6) : ℂ := if 3 ≤ (i : ℕ) then -1 else 1

@[simp] lemma eps_of_three {i : Fin 6} (h : 3 ≤ (i : ℕ)) : eps i = -1 := by
  simp [eps, h]

@[simp] lemma eps_of_lt_three {i : Fin 6} (h : ¬ 3 ≤ (i : ℕ)) : eps i = 1 := by
  simp [eps, h]

lemma eps_mul_self (i : Fin 6) : eps i * eps i = 1 := by
  by_cases h : 3 ≤ (i : ℕ)
  · rw [eps_of_three h]; norm_num
  · rw [eps_of_lt_three h]; norm_num

lemma eps_succ (j : Fin 5) : eps (j.succ) = if 2 ≤ (j : ℕ) then -1 else 1 := by
  by_cases h : 2 ≤ (j : ℕ)
  · have h3 : 3 ≤ (j.succ : ℕ) := by simp only [Fin.val_succ]; omega
    rw [eps_of_three h3]; simp [h]
  · have h3 : ¬ 3 ≤ (j.succ : ℕ) := by simp only [Fin.val_succ]; omega
    rw [eps_of_lt_three h3]; simp [h]

@[simp] lemma eps_zero : eps (0 : Fin 6) = 1 := by norm_num [eps]
@[simp] lemma eps_one : eps (1 : Fin 6) = 1 := by norm_num [eps]
@[simp] lemma eps_two : eps (2 : Fin 6) = 1 := by norm_num [eps]
@[simp] lemma eps_three : eps (3 : Fin 6) = -1 := by norm_num [eps]
@[simp] lemma eps_four : eps (4 : Fin 6) = -1 := by norm_num [eps]
@[simp] lemma eps_five : eps (5 : Fin 6) = -1 := by norm_num [eps]

def sigFun (i : Fin 6) : AmbientPoly 5 :=
  if 3 ≤ (i : ℕ) then -(MvPolynomial.X (R := ℂ) i) else MvPolynomial.X (R := ℂ) i

/-- The block-swap involution σ, as a ℂ-algebra endomorphism. -/
def sig : AmbientPoly 5 →ₐ[ℂ] AmbientPoly 5 := MvPolynomial.aeval sigFun

lemma sig_X (i : Fin 6) : sig (MvPolynomial.X (R := ℂ) i) = MvPolynomial.C (eps i) * MvPolynomial.X (R := ℂ) i := by
  simp only [sig, aeval_X, sigFun]
  split
  · rename_i h; rw [eps_of_three h]; simp
  · rename_i h; rw [eps_of_lt_three h]; simp

@[simp] lemma sig_C (r : ℂ) : sig (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [sig, aeval_C, MvPolynomial.algebraMap_eq]

lemma sig_sig (p : AmbientPoly 5) : sig (sig p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [sig_C, sig_C]
  | add p q ihp ihq => simp only [map_add, map_add, ihp, ihq]
  | mul_X p n ihp =>
      rw [map_mul, sig_X n, map_mul, map_mul, sig_C, sig_X n, ihp]
      have hsq : MvPolynomial.C (eps n) * MvPolynomial.C (eps n) = (1 : AmbientPoly 5) := by
        rw [← MvPolynomial.C_mul, eps_mul_self, MvPolynomial.C_1]
      have h2 : MvPolynomial.C (eps n) * (MvPolynomial.C (eps n) * MvPolynomial.X (R := ℂ) n)
          = MvPolynomial.X (R := ℂ) n := by
        linear_combination hsq * MvPolynomial.X (R := ℂ) n
      rw [h2]

/-! ### σ and the partial derivatives -/

lemma sig_pderiv (i : Fin (5+1)) (p : AmbientPoly 5) :
    sig (pderiv i p) = MvPolynomial.C (eps i) * pderiv i (sig p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, map_add, mul_add, ihp, ihq]
  | mul_X p n ihp =>
      rw [pderiv_mul]
      simp only [map_add, map_mul, sig_X n]
      rw [ihp]
      by_cases h : i = n
      · subst h
        have hsq : MvPolynomial.C (eps i) * MvPolynomial.C (eps i) = (1 : AmbientPoly 5) := by
          rw [← MvPolynomial.C_mul, eps_mul_self, MvPolynomial.C_1]
        simp only [pderiv_mul, pderiv_C, pderiv_C_mul, pderiv_X_self, mul_one, map_one, mul_add,
          zero_mul, add_zero]
        linear_combination (-(sig p)) * hsq
      · have hne : n ≠ i := fun hh => h hh.symm
        simp only [map_zero, mul_zero, add_zero, pderiv_mul, pderiv_C, pderiv_C_mul,
          pderiv_X_of_ne hne, zero_add, zero_mul]
        ring

/-! ### σ-parity of the instance -/

lemma sig_F : sig F = F := by
  unfold F
  simp only [map_add, map_mul, map_pow, map_ofNat, sig_C, sig_X, mul_pow, MvPolynomial.C_pow,
    eps, MvPolynomial.C_neg, MvPolynomial.C_1, neg_one_mul, one_mul, mul_one, mul_neg,
    neg_mul_neg, neg_mul, neg_pow, one_pow]
  norm_num

lemma sig_A : sig A = -A := by
  unfold A
  simp only [map_mul, sig_X, eps_zero, eps_one, eps_two, eps_three, eps_four, eps_five,
    MvPolynomial.C_neg, MvPolynomial.C_1, neg_one_mul, one_mul, mul_one, mul_neg,
    neg_mul_neg, neg_neg, neg_mul]

def S0 : AmbientPoly 5 :=
  (MvPolynomial.X (R := ℂ) (0 : Fin 6) * MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (5 : ℕ)

lemma sig_S0 : sig S0 = -S0 := by
  unfold S0
  rw [map_pow, map_mul, sig_X, sig_X]
  simp only [eps_zero, eps_three, MvPolynomial.C_1, one_mul, mul_one, MvPolynomial.C_neg,
    neg_one_mul, mul_neg]
  rw [neg_pow]
  norm_num

lemma sig_normalF : sig (NormalChart.normal F) = NormalChart.normal F := by
  rw [NormalChart.normal, sig_pderiv, sig_F, eps_zero, MvPolynomial.C_1, one_mul]

lemma sig_pderiv_F (i : Fin (5+1)) :
    sig (pderiv i F) = MvPolynomial.C (eps i) * pderiv i F := by
  rw [sig_pderiv, sig_F]

lemma sig_pderiv_A (i : Fin (5+1)) :
    sig (pderiv i A) = -(MvPolynomial.C (eps i) * pderiv i A) := by
  rw [sig_pderiv, sig_A, map_neg, mul_neg]

lemma sig_pderiv_S0 (i : Fin (5+1)) :
    sig (pderiv i S0) = -(MvPolynomial.C (eps i) * pderiv i S0) := by
  rw [sig_pderiv, sig_S0, map_neg, mul_neg]

@[simp] lemma eps_zero' : eps ((0 : Fin (5+1))) = 1 := by norm_num [eps]

/-! ### σ-parity of the residue -/

/-- The `j`-th summand of the residue; it depends on `W` only through `W j`. -/
def Lterm (W : Fin 5 → AmbientPoly 5) (j : Fin 5) : AmbientPoly 5 :=
  NormalChart.normal F ^ 2 * S0 * pderiv j.succ (W j) -
    NormalChart.normal F * S0 * pderiv j.succ F * pderiv 0 (W j) +
    (pderiv j.succ F * (S0 * pderiv 0 (NormalChart.normal F) +
        NormalChart.normal F * pderiv 0 S0) -
      NormalChart.normal F * (S0 * pderiv j.succ (NormalChart.normal F) +
        NormalChart.normal F * pderiv j.succ S0)) * W j

lemma residue_eq (W : Fin 5 → AmbientPoly 5) :
    NormalChart.residue F A S0 W
      = S0 ^ 2 * (NormalChart.normal F * pderiv 0 A - A * pderiv 0 (NormalChart.normal F))
        + ∑ j : Fin 5, Lterm W j := rfl

lemma sig_const :
    sig (S0 ^ 2 * (NormalChart.normal F * pderiv 0 A - A * pderiv 0 (NormalChart.normal F)))
      = -(S0 ^ 2 * (NormalChart.normal F * pderiv 0 A
          - A * pderiv 0 (NormalChart.normal F))) := by
  rw [map_mul, map_pow, sig_S0, neg_sq, map_sub, map_mul, map_mul,
      sig_normalF, sig_pderiv_A, sig_A, sig_pderiv, sig_normalF,
      eps_zero, MvPolynomial.C_1, one_mul]
  ring

theorem sig_residue (W : Fin 5 → AmbientPoly 5) :
    sig (NormalChart.residue F A S0 W)
      = - NormalChart.residue F A S0 (fun j => MvPolynomial.C (eps (j.succ)) * sig (W j)) := by
  rw [residue_eq, residue_eq, map_add, map_sum, sig_const, neg_add]
  have h2 : ∑ j : Fin 5, sig (Lterm W j)
      = -∑ j : Fin 5, Lterm (fun k => MvPolynomial.C (eps (k.succ)) * sig (W k)) j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold Lterm
    have hj : (fun k => MvPolynomial.C (eps (k.succ)) * sig (W k)) j
        = MvPolynomial.C (eps (j.succ)) * sig (W j) := rfl
    rw [hj]
    simp only [map_sub, map_add, map_mul, map_pow, sig_S0, sig_pderiv, sig_pderiv_F, sig_F,
      sig_normalF, map_neg, neg_mul, mul_neg, pderiv_C_mul, eps_zero',
      MvPolynomial.C_1, one_mul]
    ring
  rw [h2]

/-! ### σ and homogeneity -/

lemma sig_isHomogeneous (p : AmbientPoly 5) (m : ℕ) (h : p.IsHomogeneous m) :
    (sig p).IsHomogeneous m := by
  have hg : ∀ i : Fin 6, (sigFun i).IsHomogeneous 1 := by
    intro i
    unfold sigFun
    split
    · exact (MvPolynomial.isHomogeneous_X (R := ℂ) i).neg
    · exact MvPolynomial.isHomogeneous_X (R := ℂ) i
  have h2 := h.aeval sigFun hg
  simpa [sig, one_mul] using h2

/-! ### Affinity of the residue in `W` -/

theorem residue_affine {a b : ℂ} (hab : a + b = 1) (W V : Fin 5 → AmbientPoly 5) :
    NormalChart.residue F A S0 (fun j => MvPolynomial.C a * W j + MvPolynomial.C b * V j)
      = MvPolynomial.C a * NormalChart.residue F A S0 W
        + MvPolynomial.C b * NormalChart.residue F A S0 V := by
  rw [residue_eq, residue_eq, residue_eq]
  have hsum : ∑ j : Fin 5, Lterm (fun k => MvPolynomial.C a * W k + MvPolynomial.C b * V k) j
      = MvPolynomial.C a * ∑ j : Fin 5, Lterm W j
        + MvPolynomial.C b * ∑ j : Fin 5, Lterm V j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold Lterm
    simp only [map_add, pderiv_C_mul]
    ring
  rw [hsum]
  have hc : MvPolynomial.C a * (S0 ^ 2 *
        (NormalChart.normal F * pderiv 0 A - A * pderiv 0 (NormalChart.normal F)))
      + MvPolynomial.C b * (S0 ^ 2 *
        (NormalChart.normal F * pderiv 0 A - A * pderiv 0 (NormalChart.normal F)))
      = S0 ^ 2 * (NormalChart.normal F * pderiv 0 A
          - A * pderiv 0 (NormalChart.normal F)) := by
    rw [← add_mul, ← MvPolynomial.C_add, hab, MvPolynomial.C_1, one_mul]
  linear_combination -hc

/-! ### The symmetrization theorem -/

/-- Every solution of the E2 equation at `S₀` symmetrizes, along the block-swap involution,
to a twist-invariant one: the two problems are equivalent, and the twist-invariant one has
half as many unknowns. -/
theorem solvable_iff_twist_invariant :
    (∃ W : Fin 5 → AmbientPoly 5, ∃ Q : AmbientPoly 5,
      (∀ j, (W j).IsHomogeneous 11) ∧ NormalChart.residue F A S0 W = F * Q)
    ↔ (∃ W : Fin 5 → AmbientPoly 5, ∃ Q : AmbientPoly 5,
      (∀ j, (W j).IsHomogeneous 11) ∧
      (∀ j, sig (W j) = MvPolynomial.C (eps (j.succ)) * W j) ∧
      NormalChart.residue F A S0 W = F * Q) := by
  constructor
  · intro h
    obtain ⟨W, Q, hW, hres⟩ := h
    refine ⟨fun j => MvPolynomial.C (2⁻¹ : ℂ) * W j
        + MvPolynomial.C (2⁻¹ : ℂ) * (MvPolynomial.C (eps (j.succ)) * sig (W j)),
      MvPolynomial.C (2⁻¹ : ℂ) * (Q - sig Q), ?_, ?_, ?_⟩
    · intro j
      exact ((hW j).C_mul _).add
        (((sig_isHomogeneous (W j) 11 (hW j)).C_mul _).C_mul _)
    · intro j
      have h2 : MvPolynomial.C (eps (j.succ)) * MvPolynomial.C (eps (j.succ))
          = (1 : AmbientPoly 5) := by
        rw [← MvPolynomial.C_mul, eps_mul_self, MvPolynomial.C_1]
      simp only [map_mul, map_add, sig_C, sig_sig]
      linear_combination (-(MvPolynomial.C (2⁻¹ : ℂ)) * sig (W j)) * h2
    · have hab : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
      have hresV : NormalChart.residue F A S0 (fun k => MvPolynomial.C (eps (k.succ)) * sig (W k))
          = F * (-(sig Q)) := by
        have h := sig_residue W
        rw [hres, map_mul, sig_F] at h
        linear_combination h
      rw [residue_affine hab W (fun k => MvPolynomial.C (eps (k.succ)) * sig (W k)),
        hres, hresV]
      ring
  · intro ⟨W, Q, hW, _, hres⟩
    exact ⟨W, Q, hW, hres⟩

end HodgeComputer.PolarizedK3Remainder.Symmetry


