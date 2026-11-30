-- Prove2me | Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases
-- name    : GL2QFT_Circuits_BranchPhases
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T01:44:09.807435+00:00
-- url     : https://prove2.me/theorems/83ea9690-ecf8-5ee8-a479-9f2ad9c31ec0
-- title:
--   Diagonal input and output phases for quadratic branching
-- statement:
--   The repeated-root input receives $\chi_\gamma(1/2)$ in odd characteristic. The ordinary output phases use the oriented ratio to recover the argument of the base-field or extension character. The exceptional and unused ratios have output phase one. Both diagonal entries have unit modulus on the full register.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49, and the implementation in §6.5.3.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

noncomputable section
open Classical
open GL2QFT.Supplement.AGammaGates

namespace GL2QFT.Circuits

/-- Column phase for the repeated root in odd characteristic. -/
def branchInputPhase (D : FieldData) (i : D.Lab × D.Fq) : ℂ :=
  if i.2 ≠ 0 ∧ ringChar D.Fq ≠ 2 ∧ i.2 = (4 : D.Fq)⁻¹ then D.chi i.1 (2 : D.Fq)⁻¹ else 1

/-- Row phase for an oriented ratio. On a split row, the constant polynomial
coefficient recovers the base-field ratio. The exceptional ratio one and the unused ratio minus one are left fixed. -/
def branchOutputPhase (D : FieldData) (i : D.Lab × BranchSrc D) : ℂ :=
  let r := i.2.val.2
  if r = 1 ∨ r = -1 then 1 else
    if i.2.val.1 then D.theta (theta0Lab D i.1) (r / (1 + r)) else
      let a := ((AdjoinRoot.modByMonicHom D.F_monic) r).coeff 0
      D.chi i.1 (1 + a)⁻¹

theorem branchRatio_coeff_base (D : FieldData) (a : D.Fq) :
    ((AdjoinRoot.modByMonicHom D.F_monic) (algebraMap D.Fq D.Fq2 a)).coeff 0 = a := by
  change ((AdjoinRoot.modByMonicHom D.F_monic) (AdjoinRoot.mk D.F (Polynomial.C a))).coeff 0 = a
  rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff D.F_monic).mpr]
  · simp
  · apply Polynomial.degree_lt_degree
    simp [D.F_deg]


private theorem norm_character_exponential (m n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.div_re, Complex.mul_re, Complex.mul_im]

private theorem norm_chi (D : FieldData) (γ : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    ‖D.chi γ x‖ = 1 := by
  unfold FieldData.chi
  rw [if_neg hx]
  apply norm_character_exponential

private theorem norm_theta (D : FieldData) (γ : D.Lab2) {z : D.Fq2} (hz : z ≠ 0) :
    ‖D.theta γ z‖ = 1 := by
  unfold FieldData.theta
  rw [if_neg hz]
  apply norm_character_exponential

theorem branchInputPhase_norm (D : FieldData) (i : D.Lab × D.Fq) :
    ‖branchInputPhase D i‖ = 1 := by
  unfold branchInputPhase
  split
  next h => exact norm_chi D _ (inv_ne_zero (Ring.two_ne_zero h.2.1))
  next => simp

theorem branchOutputPhase_norm (D : FieldData) (i : D.Lab × BranchSrc D) :
    ‖branchOutputPhase D i‖ = 1 := by
  classical
  rcases i with ⟨γ, ⟨⟨tag, r⟩, h⟩⟩
  change ‖if r = 1 ∨ r = -1 then (1 : ℂ) else _‖ = 1
  split
  next => simp
  next hr =>
    have hrn : r ≠ -1 := fun e => hr (.inr e)
    change ‖if tag then D.theta (theta0Lab D γ) (r / (1+r)) else
      D.chi γ (1 + ((AdjoinRoot.modByMonicHom D.F_monic) r).coeff 0)⁻¹‖ = 1
    change (tag = false ∧ ∃ a : D.Fq, a ≠ 0 ∧ r = algebraMap D.Fq D.Fq2 a) ∨
       (tag = true ∧ r ≠ 0 ∧ r ^ (D.q+1) = 1) at h
    rcases h with ⟨rfl, a, _, rfl⟩ | ⟨rfl, h0, _⟩
    · apply norm_chi
      apply inv_ne_zero
      change 1 + ((AdjoinRoot.modByMonicHom D.F_monic) (algebraMap D.Fq D.Fq2 a)).coeff 0 ≠ 0
      rw [branchRatio_coeff_base]
      intro e
      have ha' : a = -1 := by linear_combination e
      exact hrn (by simp [ha'])
    · apply norm_theta
      apply div_ne_zero h0
      intro e
      exact hrn (by linear_combination e)

end GL2QFT.Circuits


