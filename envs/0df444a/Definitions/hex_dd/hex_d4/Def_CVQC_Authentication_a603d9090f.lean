-- Prove2me | Definitions.hex_dd.hex_d4.Def_CVQC_Authentication_a603d9090f
-- name    : CVQC_Authentication_a603d9090f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:02:47.992492+00:00
-- url     : https://prove2.me/theorems/ddd4dced-01b5-59ea-8a2a-4600e333037e
-- title:
--   Authentication tail bounds and the extended Pauli flag
-- statement:
--   - **Authentication Tail.** A uniform physical permutation places a fixed support uniformly among all sets of its cardinality. The other coordinate is a permutation that preserves the fixed support.
--   - **Extended Pauli Flag.** The central generator becomes a Hermitian involution on the sector where its square acts as minus identity. Its eigenvalue records the conjugation flag.
--
--   The corresponding formal source files are [Lem_QSampVerif_AuthenticationTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticationTail.lean), [Lem_QSampVerif_ExtendedPauliFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliFlag.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticationTail.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticationTail


set_option autoImplicit false

namespace QSampVerif

private theorem cvqcPrivate1_exists_perm_map_finset {V : Type*} [Fintype V] [DecidableEq V]
    {W S : Finset V} (hCard : W.card = S.card) :
    ∃ π : Equiv.Perm V, W.map π.toEmbedding = S := by
  let f : W ≃ S := Finset.equivOfCardEq hCard
  let p (x : V) := if h : x ∈ W then (f ⟨x, h⟩ : V) else x
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (show Fintype.card V = (Finset.univ : Finset V).card by simp) (s := W) (f := p) (Finset.subset_univ _)
    (fun x hx y hy hxy => by
      have hx' : x ∈ W := hx
      have hy' : y ∈ W := hy
      have hp : (f ⟨x, hx'⟩ : V) = f ⟨y, hy'⟩ := by simpa only [p, dif_pos hx', dif_pos hy'] using hxy
      exact congrArg Subtype.val (f.injective (Subtype.ext hp)))
  let unwrap : ↥(Finset.univ : Finset V) ≃ V :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let π : Equiv.Perm V := e.trans unwrap
  refine ⟨π, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simpa using hCard.ge)⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change (e x : V) ∈ S
  rw [he x hx, show p x = f ⟨x, hx⟩ by simp only [p, dif_pos hx]]
  exact (f ⟨x, hx⟩).property

private theorem cvqcPrivate1_map_perm_trans {V : Type*} (W : Finset V) (π τ : Equiv.Perm V) :
    W.map (π.trans τ).toEmbedding = (W.map π.toEmbedding).map τ.toEmbedding := by
  rw [Finset.map_map]
  congr 1

/-- A uniform physical permutation places a fixed support uniformly among all sets of
its cardinality. The other coordinate is a permutation that preserves the fixed support. -/
private noncomputable def cvqcPrivate1_permutationSupportEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) :
    Equiv.Perm V ≃ ↥(Finset.univ.powersetCard W.card : Finset (Finset V)) ×
      {π : Equiv.Perm V // W.map π.toEmbedding = W} := by
  classical
  let Target := ↥(Finset.univ.powersetCard W.card : Finset (Finset V))
  let S (π : Equiv.Perm V) : Target := ⟨W.map π.toEmbedding, by simp⟩
  let e (s : Target) : Equiv.Perm V :=
    Classical.choose (cvqcPrivate1_exists_perm_map_finset (Finset.mem_powersetCard.mp s.property).2.symm)
  have he (s : Target) : W.map (e s).toEmbedding = (s : Finset V) := Classical.choose_spec
    (cvqcPrivate1_exists_perm_map_finset (Finset.mem_powersetCard.mp s.property).2.symm)
  have hS (s : Target) (g : Equiv.Perm V) (hg : W.map g.toEmbedding = W) :
      S (g.trans (e s)) = s := by
    apply Subtype.ext
    change W.map (g.trans (e s)).toEmbedding = _
    rw [cvqcPrivate1_map_perm_trans, hg, he]
  refine {
    toFun := fun π => ⟨S π, ⟨π.trans (e (S π)).symm, ?_⟩⟩
    invFun := fun p => p.2.val.trans (e p.1)
    left_inv := ?_
    right_inv := ?_ }
  · rw [cvqcPrivate1_map_perm_trans, show W.map π.toEmbedding = (S π : Finset V) from rfl, ← he (S π),
      ← cvqcPrivate1_map_perm_trans, Equiv.self_trans_symm]
    simp
  · intro π
    ext x
    change (e (S π)) ((e (S π)).symm (π x)) = π x
    exact Equiv.apply_symm_apply _ _
  · rintro ⟨s, g, hg⟩
    have hImage := hS s g hg
    apply Prod.ext hImage
    apply Subtype.ext
    change (g.trans (e s)).trans (e (S (g.trans (e s)))).symm = g
    rw [hImage]
    ext x
    exact Equiv.symm_apply_apply _ _

/-- Section 9 calculation for a uniform trap permutation. The attack support can
avoid the checked traps exactly when its preimage is in the untested locations. -/
theorem permutation_support_probability {V : Type*} [Fintype V] [DecidableEq V]
    (W free : Finset V) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm V, if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) =
        (free.card.choose W.card : ℝ) / (Fintype.card V).choose W.card := by
  classical
  let Base := (Finset.univ.powersetCard W.card : Finset (Finset V))
  let Fix := {π : Equiv.Perm V // W.map π.toEmbedding = W}
  let e := cvqcPrivate1_permutationSupportEquiv W
  have hFix : (Fintype.card Fix : ℝ) ≠ 0 := by
    let _ : Nonempty Fix := ⟨⟨Equiv.refl V, by simp⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBase : (Fintype.card V).choose W.card ≠ 0 := by
    apply Nat.ne_of_gt (Nat.choose_pos ?_)
    simpa using Finset.card_le_card (Finset.subset_univ W)
  have hReindex :
      (∑ π : Equiv.Perm V, if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) =
        ∑ p : Base × Fix, if p.1.val ⊆ free then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hSub : (Base.filter (· ⊆ free)) = free.powersetCard W.card := by
    ext s
    simp only [Base, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  have hCount : (∑ s : Base, if s.val ⊆ free then (1 : ℝ) else 0) =
      (free.card.choose W.card : ℝ) := by
    rw [Finset.sum_coe_sort Base (fun s : Finset V => if s ⊆ free then (1 : ℝ) else 0)]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      hSub, Finset.card_powersetCard]
  have hInner (x : Base) : (∑ _ : Fix, if x.val ⊆ free then (1 : ℝ) else 0) =
      (Fintype.card Fix : ℝ) * (if x.val ⊆ free then 1 else 0) := by simp
  have hCardProd : Fintype.card (Equiv.Perm V) = (Fintype.card V).choose W.card * Fintype.card Fix := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    simp [Fix]
  rw [hReindex, Fintype.sum_prod_type]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ x : Base, ∑ _ : Fix, if x.val ⊆ free then (1 : ℝ) else 0) = _
  simp only [hInner, ← Finset.mul_sum, hCount, hCardProd, Nat.cast_mul]
  have hBase' : ((Fintype.card V).choose W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBase
  field_simp

private theorem cvqcPrivate1_choose_two_thirds_bound (n w : ℕ) :
    ((2 * n).choose w : ℝ) ≤ (2 / 3 : ℝ) ^ w * ((3 * n).choose w : ℕ) := by
  have hNat : 3 ^ w * (2 * n).descFactorial w ≤ 2 ^ w * (3 * n).descFactorial w := by
    have hProd (a : ℕ) : a ^ w = ∏ _i ∈ Finset.range w, a := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hProd 3, hProd 2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => by omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hNat
  have hReal : (3 : ℝ) ^ w * ((w.factorial : ℝ) * (2 * n).choose w) ≤
      (2 : ℝ) ^ w * ((w.factorial : ℝ) * (3 * n).choose w) := by exact_mod_cast hNat
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ w)).mpr
  have hFact : (0 : ℝ) < w.factorial := by exact_mod_cast Nat.factorial_pos w
  apply (mul_le_mul_iff_right₀ hFact).mp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hReal

/-- The accepted mass of a fixed high-weight measurement is bounded using the original
uniform permutation and the live-mass domination, even after earlier checks. -/
theorem highWeightMeasurement_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (n d : ℕ) (hV : Fintype.card V = 3 * n) (W free : Finset V)
    (hW : d ≤ W.card) (hFree : free.card = 2 * n) (μ : ℝ) (hμ : 0 ≤ μ)
    (acceptMass : Equiv.Perm V → ℝ)
    (hAccept : ∀ π, acceptMass π ≤ if W.map π.toEmbedding ⊆ free then μ else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, acceptMass π) ≤ μ * (2 / 3 : ℝ) ^ d := by
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hAccept π) (by positivity)).trans
  have hMul (π : Equiv.Perm V) :
      (if W.map π.toEmbedding ⊆ free then μ else 0) =
        μ * (if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  simp only [hMul, ← Finset.mul_sum]
  rw [mul_left_comm, permutation_support_probability W free, hFree, hV]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  have hCard : W.card ≤ 3 * n := by simpa [hV] using Finset.card_le_card (Finset.subset_univ W)
  have hDenom : (0 : ℝ) < (3 * n).choose W.card := by exact_mod_cast Nat.choose_pos hCard
  exact ((div_le_iff₀ hDenom).mpr (cvqcPrivate1_choose_two_thirds_bound n W.card)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hW)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliFlag


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- The central generator becomes a Hermitian involution on the sector where
its square acts as minus identity. Its eigenvalue records the conjugation flag. -/
noncomputable def centralFlag (ρ : ExtendedPauli n →* Matrix D D ℂ) : Matrix D D ℂ :=
  (-Complex.I) • ρ (central n 1)

private theorem cvqcPrivate2_centralOne_square (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) :
    ρ (central n 1) * ρ (central n 1) = -1 := by
  rw [← map_mul, central_mul]
  exact hCentral

private theorem cvqcPrivate2_centralOne_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (ρ (central n 1))ᴴ = -ρ (central n 1) := by
  have hInv : (central n 1)⁻¹ = central n 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [central_mul]
    rfl
  rw [hAdjoint, hInv, show central n 3 = central n 2 * central n 1 from (central_mul (n := n) 2 1).symm,
    map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]

theorem centralFlag_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (centralFlag ρ)ᴴ = centralFlag ρ := by
  rw [centralFlag, Matrix.conjTranspose_smul, cvqcPrivate2_centralOne_adjoint ρ hAdjoint hCentral,
    show star (-Complex.I) = Complex.I by simp, smul_neg, ← neg_smul]

theorem centralFlag_square (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) : centralFlag ρ * centralFlag ρ = 1 := by
  rw [centralFlag, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cvqcPrivate2_centralOne_square ρ hCentral,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem centralFlag_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (g : ExtendedPauli n) :
    centralFlag ρ * ρ g = ρ g * centralFlag ρ := by
  rw [centralFlag, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← map_mul, central_commutes]

private def cvqcPrivate2_flagSign (flag : Bool) : ℂ := if flag then -1 else 1

/-- The flag is an exact orthogonal split into the two possible phases of the
central character. Either projection is allowed to have zero range. -/
noncomputable def centralFlagSpace (ρ : ExtendedPauli n →* Matrix D D ℂ) (flag : Bool) :
    Matrix D D ℂ := (1 / 2 : ℂ) • (1 + cvqcPrivate2_flagSign flag • centralFlag ρ)

theorem centralFlagSpace_adjoint (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (b : Bool) :
    (centralFlagSpace ρ b)ᴴ = centralFlagSpace ρ b := by
  cases b <;>
    simp [centralFlagSpace, cvqcPrivate2_flagSign, Matrix.conjTranspose_smul,
      centralFlag_adjoint ρ hAdjoint hCentral]

theorem centralFlagSpace_sum (ρ : ExtendedPauli n →* Matrix D D ℂ) :
    centralFlagSpace ρ false + centralFlagSpace ρ true = 1 := by
  simp only [centralFlagSpace, cvqcPrivate2_flagSign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul]
  module

theorem centralFlagSpace_mul (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (a b : Bool) :
    centralFlagSpace ρ a * centralFlagSpace ρ b = if a = b then centralFlagSpace ρ a else 0 := by
  cases a <;> cases b <;>
    simp only [centralFlagSpace, cvqcPrivate2_flagSign, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
      one_smul, neg_one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      centralFlag_square ρ hCentral] <;> module

theorem centralFlagSpace_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (b : Bool) (g : ExtendedPauli n) :
    centralFlagSpace ρ b * ρ g = ρ g * centralFlagSpace ρ b := by
  unfold centralFlagSpace
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, centralFlag_commutes ρ g]

private theorem cvqcPrivate2_centralFlag_fixed (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (b : Bool) :
    centralFlag ρ * centralFlagSpace ρ b = cvqcPrivate2_flagSign b • centralFlagSpace ρ b := by
  cases b <;>
    simp only [centralFlagSpace, cvqcPrivate2_flagSign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg,
      centralFlag_square ρ hCentral] <;> module

theorem centralOne_on_flag (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (b : Bool) :
    ρ (central n 1) * centralFlagSpace ρ b = (Complex.I * cvqcPrivate2_flagSign b) • centralFlagSpace ρ b := by
  have h := congrArg (Complex.I • ·) (cvqcPrivate2_centralFlag_fixed ρ hCentral b)
  simpa only [centralFlag, Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h

/-- Record the central character alongside the canonical computational-basis
label, keeping the unmeasured multiplicity space. -/
noncomputable def flaggedExtract (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    Matrix (Bool × (cvqcPrivate2_Word n × D)) D ℂ :=
  Matrix.of fun q j => ((toExactPauli ρ hAdjoint hCentral).extract * centralFlagSpace ρ q.1) q.2 j

theorem flaggedExtract_isometry (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (flaggedExtract ρ hAdjoint hCentral)ᴴ * flaggedExtract ρ hAdjoint hCentral = 1 := by
  let E := (toExactPauli ρ hAdjoint hCentral).extract
  have h : (flaggedExtract ρ hAdjoint hCentral)ᴴ * flaggedExtract ρ hAdjoint hCentral =
      ∑ b : Bool, (E * centralFlagSpace ρ b)ᴴ * (E * centralFlagSpace ρ b) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedExtract, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type, E]
  rw [h]
  have hOne : Eᴴ * E = 1 := extract_XZ_isometry ρ hAdjoint hCentral
  have hEach (b : Bool) : (E * centralFlagSpace ρ b)ᴴ * (E * centralFlagSpace ρ b) =
      centralFlagSpace ρ b := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, centralFlagSpace_adjoint ρ hAdjoint hCentral]
    rw [← Matrix.mul_assoc Eᴴ E, hOne, Matrix.one_mul, centralFlagSpace_mul ρ hCentral, if_pos rfl]
  simp only [hEach, Fintype.sum_bool, add_comm (centralFlagSpace ρ true), centralFlagSpace_sum]

/-- The central generator acts as the phase `i` or `-i` indicated by the
extracted flag, on every initial state. -/
theorem flaggedExtract_central (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (ψ : D → ℂ) (q : Bool × (cvqcPrivate2_Word n × D)) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (central n 1)).mulVec ψ) q =
      (Complex.I * cvqcPrivate2_flagSign q.1) * (flaggedExtract ρ hAdjoint hCentral).mulVec ψ q := by
  let E := (toExactPauli ρ hAdjoint hCentral).extract
  let P := centralFlagSpace ρ q.1
  change (E * P).mulVec ((ρ (central n 1)).mulVec ψ) q.2 =
    (Complex.I * cvqcPrivate2_flagSign q.1) * (E * P).mulVec ψ q.2
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, centralFlagSpace_commutes,
    centralOne_on_flag ρ hCentral, Matrix.mul_smul, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

theorem flaggedExtract_X (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (x : cvqcPrivate2_Word n) (ψ : D → ℂ) (b : Bool) (y : cvqcPrivate2_Word n) (i : D) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (xWord (bitsOfZMod x))).mulVec ψ) (b, y, i) =
      (flaggedExtract ρ hAdjoint hCentral).mulVec ψ (b, y + x, i) := by
  let r := toExactPauli ρ hAdjoint hCentral
  let P := centralFlagSpace ρ b
  have hBlock (v : D → ℂ) (w : cvqcPrivate2_Word n) :
      (flaggedExtract ρ hAdjoint hCentral).mulVec v (b, w, i) =
        r.extract.mulVec (P.mulVec v) (w, i) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hBlock, hBlock]
  have hComm : P.mulVec ((r.X x).mulVec ψ) = (r.X x).mulVec (P.mulVec ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun A => A.mulVec ψ) (centralFlagSpace_commutes ρ b (xWord (bitsOfZMod x)))
  change r.extract.mulVec (P.mulVec ((r.X x).mulVec ψ)) (y, i) =
    r.extract.mulVec (P.mulVec ψ) (y + x, i)
  rw [hComm, r.extract_X]

theorem flaggedExtract_Z (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)
    (z : cvqcPrivate2_Word n) (ψ : D → ℂ) (b : Bool) (y : cvqcPrivate2_Word n) (i : D) :
    (flaggedExtract ρ hAdjoint hCentral).mulVec ((ρ (zWord (bitsOfZMod z))).mulVec ψ) (b, y, i) =
      PauliBinary.sign (z ⬝ᵥ y) * (flaggedExtract ρ hAdjoint hCentral).mulVec ψ (b, y, i) := by
  let r := toExactPauli ρ hAdjoint hCentral
  let P := centralFlagSpace ρ b
  have hBlock (v : D → ℂ) :
      (flaggedExtract ρ hAdjoint hCentral).mulVec v (b, y, i) =
        r.extract.mulVec (P.mulVec v) (y, i) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hBlock, hBlock]
  have hComm : P.mulVec ((r.Z z).mulVec ψ) = (r.Z z).mulVec (P.mulVec ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun A => A.mulVec ψ) (centralFlagSpace_commutes ρ b (zWord (bitsOfZMod z)))
  change r.extract.mulVec (P.mulVec ((r.Z z).mulVec ψ)) (y, i) =
    PauliBinary.sign (z ⬝ᵥ y) * r.extract.mulVec (P.mulVec ψ) (y, i)
  rw [hComm, r.extract_Z]

end QSampVerif.ExtendedPauli

end


