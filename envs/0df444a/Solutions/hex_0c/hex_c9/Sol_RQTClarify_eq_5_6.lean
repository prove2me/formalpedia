-- Prove2me | solution 1 for RQTClarify.eq_5_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T22:48:09.017659+00:00
-- url     : https://prove2.me/submissions/97b4bad9-68db-45d5-94fa-b06c1d84e029

import Mathlib
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
import Definitions.hex_9b.hex_22.Def_RQTClarify_marginal
import Definitions.hex_10.hex_30.Def_RQTClarify_Omega

namespace RQTClarify
open Matrix

lemma sum_pi_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, f x = f ![0,0] + f ![0,1] + f ![1,0] + f ![1,1] := by
  classical
  have h : (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [h]
  have h01 : ![0,0] ≠ (![0,1] : Fin 2 → Fin 2) := by decide
  have h02 : ![0,0] ≠ (![1,0] : Fin 2 → Fin 2) := by decide
  have h03 : ![0,0] ≠ (![1,1] : Fin 2 → Fin 2) := by decide
  have h12 : ![0,1] ≠ (![1,0] : Fin 2 → Fin 2) := by decide
  have h13 : ![0,1] ≠ (![1,1] : Fin 2 → Fin 2) := by decide
  have h23 : ![1,0] ≠ (![1,1] : Fin 2 → Fin 2) := by decide
  simp [h01, h02, h03, h12, h13, h23]
  ring

lemma J_skew (a b : Fin 2) : J b a = - J a b := by
  fin_cases a <;> fin_cases b <;> norm_num [J]

lemma JJ_transpose : JJᵀ = JJ := by
  ext x y
  simp only [JJ, RealQT.piKron, Matrix.transpose_apply, Matrix.of_apply, Fin.prod_univ_two]
  rw [J_skew (y 0) (x 0), J_skew (y 1) (x 1)]
  ring

lemma piKron_two_mul (M N : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ) :
    RealQT.piKron M * RealQT.piKron N = RealQT.piKron (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply, sum_pi_two, RealQT.piKron, Matrix.of_apply,
    Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma trace_piKron_two (M : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ) :
    (RealQT.piKron M).trace = (M 0).trace * (M 1).trace := by
  simp only [Matrix.trace, Matrix.diag, sum_pi_two, RealQT.piKron, Matrix.of_apply,
    Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma JJ_sq : JJ * JJ = 1 := by
  rw [show JJ * JJ = RealQT.piKron (fun _ : Fin 2 => J * J) from piKron_two_mul _ _]
  have hJ : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  simp_rw [hJ]
  ext x y
  simp only [RealQT.piKron, Matrix.of_apply, Fin.prod_univ_two, Pi.neg_apply,
    Matrix.neg_apply, Matrix.one_apply]
  have heq : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;>
    simp [heq, h0, h1]

lemma piKron_one_two :
    RealQT.piKron (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext x y
  simp only [RealQT.piKron, Matrix.of_apply, Fin.prod_univ_two, Matrix.one_apply]
  have heq : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;>
    simp [heq, h0, h1]

lemma Omega_eq (r : ℝ) : Omega r = (1 / 4 : ℝ) • (1 + r • JJ) := by
  rw [Omega, piKron_one_two]

lemma trace_JJ : JJ.trace = 0 := by
  rw [JJ, trace_piKron_two]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, J]

lemma trace_EJ (E : Matrix (Fin 2) (Fin 2) ℝ) (hE : Eᵀ = E) :
    (E * J).trace = 0 := by
  have h01 : E 0 1 = E 1 0 := by
    have h := congrFun (congrFun hE 1) 0
    exact h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, J,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, Matrix.cons_val]
  linarith

lemma trace_Omega (r : ℝ) : (Omega r).trace = 1 := by
  rw [Omega_eq]
  simp [Matrix.trace_add, Matrix.trace_smul, trace_JJ]

lemma marginal_Omega (r : ℝ) (i : Fin 2) :
    marginal i (Omega r) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [marginal, sum_pi_two, Omega_eq, JJ, RealQT.piKron, J,
      Matrix.mul_apply, Matrix.one_apply, Fin.prod_univ_two, Matrix.trace,
      Function.update, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

lemma trace_Omega_piKron (r : ℝ) (E F : Matrix (Fin 2) (Fin 2) ℝ)
    (hE : Eᵀ = E) (hF : Fᵀ = F) :
    (Omega r * RealQT.piKron ![E, F]).trace = (1 / 4 : ℝ) * E.trace * F.trace := by
  have hJJ : JJ * RealQT.piKron ![E, F] = RealQT.piKron (fun i => J * ![E, F] i) := by
    simpa [JJ] using piKron_two_mul (fun _ : Fin 2 => J) ![E, F]
  have hE0 : (J * E).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_EJ E hE
  have hF0 : (J * F).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_EJ F hF
  rw [Omega_eq]
  simp only [smul_add, add_mul, smul_mul, one_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, hJJ, trace_piKron_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hE0, hF0]
  ring

lemma trace_half_one_mul (E : Matrix (Fin 2) (Fin 2) ℝ) :
    (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * E).trace =
      (1 / 2 : ℝ) * E.trace := by
  simp [Matrix.smul_mul, Matrix.trace_smul]

end RQTClarify

namespace RQTClarify
open Matrix
open scoped ComplexOrder

lemma one_add_JJ_psd : (1 + JJ).PosSemidef := by
  let A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
    Real.sqrt (1 / 2) • (1 + JJ)
  have hJJxy (x y : Fin 2 → Fin 2) : JJ y x = JJ x y := by
    have h := congrFun (congrFun JJ_transpose x) y
    exact h
  have hAT : Aᴴ = A := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial]
    dsimp [A]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    rw [hJJxy]
    by_cases h : x = y
    · subst y; simp
    · have hy : y ≠ x := Ne.symm h
      simp [h, hy]
  have hP : (1 + JJ) * (1 + JJ) = (2 : ℝ) • (1 + JJ) := by
    calc
      (1 + JJ) * (1 + JJ) = 1 + JJ + JJ + JJ * JJ := by noncomm_ring
      _ = (2 : ℝ) • (1 + JJ) := by rw [JJ_sq]; module
  have hA : Aᴴ * A = 1 + JJ := by
    rw [hAT]
    dsimp [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, smul_smul]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [← hA]
  exact Matrix.posSemidef_conjTranspose_mul_self A

lemma one_sub_JJ_psd : (1 - JJ).PosSemidef := by
  let B : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
    Real.sqrt (1 / 2) • (1 - JJ)
  have hJJxy (x y : Fin 2 → Fin 2) : JJ y x = JJ x y := by
    have h := congrFun (congrFun JJ_transpose x) y
    exact h
  have hBT : Bᴴ = B := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial]
    dsimp [B]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    rw [hJJxy]
    by_cases h : x = y
    · subst y; simp
    · have hy : y ≠ x := Ne.symm h
      simp [h, hy]
  have hP : (1 - JJ) * (1 - JJ) = (2 : ℝ) • (1 - JJ) := by
    calc
      (1 - JJ) * (1 - JJ) = 1 - JJ - JJ + JJ * JJ := by noncomm_ring
      _ = (2 : ℝ) • (1 - JJ) := by rw [JJ_sq]; module
  have hB : Bᴴ * B = 1 - JJ := by
    rw [hBT]
    dsimp [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, smul_smul]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [← hB]
  exact Matrix.posSemidef_conjTranspose_mul_self B

lemma Omega_psd (r : ℝ) (hr : |r| ≤ 1) : (Omega r).PosSemidef := by
  have hrp : 0 ≤ 1 + r := by linarith [neg_abs_le r, le_abs_self r]
  have hrn : 0 ≤ 1 - r := by linarith [neg_abs_le r, le_abs_self r]
  have hdecomp : Omega r = ((1 + r) / 8 : ℝ) • (1 + JJ) + ((1 - r) / 8 : ℝ) • (1 - JJ) := by
    rw [Omega_eq]
    module
  rw [hdecomp]
  exact (one_add_JJ_psd.smul (by positivity)).add (one_sub_JJ_psd.smul (by positivity))

lemma density_Omega (r : ℝ) (hr : |r| ≤ 1) : RealQT.IsDensity (Omega r) := by
  exact ⟨Omega_psd r hr, trace_Omega r⟩

end RQTClarify

namespace RQTClarify
open Matrix
open scoped ComplexOrder

lemma transpose_of_psd {n : Type*} (A : Matrix n n ℝ) (hA : A.PosSemidef) : Aᵀ = A := by
  ext i j
  have h := congrFun (congrFun hA.isHermitian i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

lemma Omega_ne_piKron_marginal (r : ℝ) (hr : r ≠ 0) :
    Omega r ≠ RealQT.piKron (fun i : Fin 2 => marginal i (Omega r)) := by
  intro heq
  have h := congrFun (congrFun heq ![0, 0]) ![1, 1]
  simp_rw [marginal_Omega] at h
  norm_num [Omega_eq, JJ, RealQT.piKron, J, Matrix.one_apply,
    Fin.prod_univ_two] at h
  apply hr
  linarith

lemma blockKron_id_zero_left (x : Fin 2 → Fin 2) :
    (fun i : {i : Fin 2 // id i = 0} => x i.1) = (fun _ => x 0) := by
  funext i
  have hi : i.1 = 0 := i.2
  simp [hi]

lemma blockKron_id_one_left (x : Fin 2 → Fin 2) :
    (fun i : {i : Fin 2 // id i = 1} => x i.1) = (fun _ => x 1) := by
  funext i
  have hi : i.1 = 1 := i.2
  simp [hi]

lemma blockKron_id_two_apply
    (σ : ∀ s : Fin 2, Matrix (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s)
      (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s) ℝ)
    (x y : Fin 2 → Fin 2) :
    RealQT.blockKron id σ x y =
      σ 0 (fun _ => x 0) (fun _ => y 0) * σ 1 (fun _ => x 1) (fun _ => y 1) := by
  simp only [RealQT.blockKron, Matrix.of_apply, Fin.prod_univ_two, id_eq]
  exact congrArg₂ (· * ·)
    (congrArg₂ (fun u v => σ 0 u v)
      (blockKron_id_zero_left x) (blockKron_id_zero_left y))
    (congrArg₂ (fun u v => σ 1 u v)
      (blockKron_id_one_left x) (blockKron_id_one_left y))

lemma not_product_Omega (r : ℝ) (hr : r ≠ 0) :
    ¬ RealQT.IsProductState (κ := fun _ : Fin 2 => Fin 2)
      (id : Fin 2 → Fin 2) (Omega r) := by
  rintro ⟨σ, hσ, heq⟩
  have hσT (s : Fin 2) : (σ s)ᵀ = σ s :=
    transpose_of_psd (σ s) (hσ s).1
  have h1 := congrArg (fun M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ =>
    M ![0, 0] ![1, 1]) heq
  have h2 := congrArg (fun M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ =>
    M ![0, 1] ![1, 0]) heq
  simp only [blockKron_id_two_apply] at h1 h2
  have hs1 := congrFun (congrFun (hσT 1) (fun _ => (0 : Fin 2))) (fun _ => (1 : Fin 2))
  simp only [Matrix.transpose_apply] at hs1
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  have h2' := h2.trans (congrArg
    (fun z : ℝ => σ 0 (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) * z) hs1)
  norm_num [Omega_eq, JJ, RealQT.piKron, J, Matrix.one_apply,
    Fin.prod_univ_two] at h1 h2'
  apply hr
  nlinarith [h1, h2']

end RQTClarify

namespace RQTClarify
open Matrix
open scoped ComplexOrder

def blockZeroEquiv : Fin 2 ≃ RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 0 where
  toFun a := fun _ => a
  invFun u := u ⟨0, rfl⟩
  left_inv _ := rfl
  right_inv u := by
    funext i
    have hi : i.1 = 0 := i.2
    exact congrArg u (Subtype.ext hi.symm)

def blockOneEquiv : Fin 2 ≃ RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 1 where
  toFun a := fun _ => a
  invFun u := u ⟨1, rfl⟩
  left_inv _ := rfl
  right_inv u := by
    funext i
    have hi : i.1 = 1 := i.2
    exact congrArg u (Subtype.ext hi.symm)

lemma sum_block_zero (f : RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 0 → ℝ) :
    ∑ u, f u = f (fun _ => 0) + f (fun _ => 1) := by
  rw [← Equiv.sum_comp blockZeroEquiv f]
  exact Fin.sum_univ_two _

lemma sum_block_one (f : RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 1 → ℝ) :
    ∑ u, f u = f (fun _ => 0) + f (fun _ => 1) := by
  rw [← Equiv.sum_comp blockOneEquiv f]
  exact Fin.sum_univ_two _

lemma trace_block_zero (A : Matrix (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 0)
    (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 0) ℝ) :
    A.trace = A (fun _ => 0) (fun _ => 0) + A (fun _ => 1) (fun _ => 1) := by
  exact sum_block_zero (fun u => A u u)

lemma trace_block_one (A : Matrix (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 1)
    (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id 1) ℝ) :
    A.trace = A (fun _ => 0) (fun _ => 0) + A (fun _ => 1) (fun _ => 1) := by
  exact sum_block_one (fun u => A u u)

lemma trace_Omega_blockKron (r : ℝ)
    (A : ∀ s : Fin 2, Matrix (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s)
      (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s) ℝ)
    (h0 : (A 0)ᵀ = A 0) (h1 : (A 1)ᵀ = A 1) :
    (Omega r * RealQT.blockKron id A).trace =
      (1 / 4 : ℝ) * (A 0).trace * (A 1).trace := by
  have hs0 := congrFun (congrFun h0 (fun _ => (0 : Fin 2))) (fun _ => (1 : Fin 2))
  have hs1 := congrFun (congrFun h1 (fun _ => (0 : Fin 2))) (fun _ => (1 : Fin 2))
  simp only [Matrix.transpose_apply] at hs0 hs1
  rw [trace_block_zero, trace_block_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_pi_two,
    blockKron_id_two_apply]
  norm_num [Omega_eq, JJ, RealQT.piKron, J, Matrix.one_apply,
    Fin.prod_univ_two]
  rw [hs0, hs1]
  ring

lemma opIndep_Omega (r : ℝ) :
    RealQT.IsOpIndep (κ := fun _ : Fin 2 => Fin 2) (id : Fin 2 → Fin 2) (Omega r) := by
  intro Xs As _ F hF
  let q : ∀ s, Xs s → As s → ℝ := fun s x a => (1 / 2 : ℝ) * (F s x a).trace
  refine ⟨q, ?_, ?_, ?_⟩
  · intro s x a
    exact mul_nonneg (by norm_num) ((hF s x).1 a).trace_nonneg
  · intro s x
    have htrace_one : (1 : Matrix (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s)
        (RealQT.BlockSpace (fun _ : Fin 2 => Fin 2) id s) ℝ).trace = 2 := by
      fin_cases s
      · rw [trace_block_zero]
        norm_num [Matrix.one_apply]
      · rw [trace_block_one]
        norm_num [Matrix.one_apply]
    have hsum : ∑ a, (F s x a).trace = 2 := by
      rw [← Matrix.trace_sum, (hF s x).2]
      exact htrace_one
    dsimp [q]
    rw [← Finset.mul_sum, hsum]
    norm_num
  · intro x a
    have hT (s : Fin 2) : (F s (x s) (a s))ᵀ = F s (x s) (a s) :=
      transpose_of_psd _ ((hF s (x s)).1 (a s))
    change (Omega r * RealQT.blockKron id (fun s => F s (x s) (a s))).trace = _
    rw [trace_Omega_blockKron r (fun s => F s (x s) (a s)) (hT 0) (hT 1)]
    simp only [Fin.prod_univ_two]
    dsimp [q]
    ring

end RQTClarify
open scoped Matrix
open RQTClarify

theorem solution (r : ℝ) (hr : |r| ≤ 1) :
    (JJᵀ = JJ ∧ JJ * JJ = 1) ∧
    RealQT.IsDensity (Omega r) ∧
    (marginal 0 (Omega r) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      marginal 1 (Omega r) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ E : Matrix (Fin 2) (Fin 2) ℝ, Eᵀ = E → (E * J).trace = 0) ∧
    (∀ E F : Matrix (Fin 2) (Fin 2) ℝ, Eᵀ = E → Fᵀ = F →
      (Omega r * RealQT.piKron ![E, F]).trace = (1 / 4 : ℝ) * E.trace * F.trace ∧
      (1 / 4 : ℝ) * E.trace * F.trace =
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * E).trace *
          (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * F).trace) ∧
    RealQT.IsOpIndep (κ := fun _ : Fin 2 => Fin 2) (id : Fin 2 → Fin 2) (Omega r) ∧
    (r ≠ 0 →
      Omega r ≠ RealQT.piKron (fun i : Fin 2 => marginal i (Omega r)) ∧
      ¬ RealQT.IsProductState (κ := fun _ : Fin 2 => Fin 2) (id : Fin 2 → Fin 2) (Omega r)) := by
  refine ⟨⟨JJ_transpose, JJ_sq⟩, density_Omega r hr,
    ⟨marginal_Omega r 0, marginal_Omega r 1⟩, ?_, ?_, opIndep_Omega r, ?_⟩
  · intro E hE
    exact trace_EJ E hE
  · intro E F hE hF
    refine ⟨trace_Omega_piKron r E F hE hF, ?_⟩
    rw [trace_half_one_mul, trace_half_one_mul]
    ring
  · intro hr0
    exact ⟨Omega_ne_piKron_marginal r hr0, not_product_Omega r hr0⟩

#print axioms solution
