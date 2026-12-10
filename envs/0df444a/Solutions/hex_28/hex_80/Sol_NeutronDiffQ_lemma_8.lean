-- Prove2me | solution 1 for NeutronDiffQ.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:38.879491+00:00
-- url     : https://prove2.me/submissions/df8c65e3-f095-444f-90fe-29aa216509b5

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open NeutronDiffQ

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

private theorem tent (u : ℝ) : max 0 (1 - |u / 2|) =
    1 / 2 * max 0 (1 - |u + 1|) + max 0 (1 - |u|) + 1 / 2 * max 0 (1 - |u - 1|) := by
  rcases abs_cases (u / 2) with ⟨h1, g1⟩ | ⟨h1, g1⟩ <;>
  rcases abs_cases (u + 1) with ⟨h2, g2⟩ | ⟨h2, g2⟩ <;>
  rcases abs_cases u with ⟨h3, g3⟩ | ⟨h3, g3⟩ <;>
  rcases abs_cases (u - 1) with ⟨h4, g4⟩ | ⟨h4, g4⟩ <;>
  rw [h1, h2, h3, h4] <;>
  first
    | (exfalso; linarith)
    | (simp only [max_def]; split_ifs <;> linarith)

private theorem hat_ref (n m : ℕ) (x : ℝ) : hat n (m + 1) x =
    1 / 2 * hat (2 * n) (2 * m + 1) x + hat (2 * n) (2 * m + 2) x +
      1 / 2 * hat (2 * n) (2 * m + 3) x := by
  have := tent (2 * n * x - 2 * m - 2)
  simp only [hat]
  push_cast
  convert this using 4 <;> ring_nf

private theorem hat_node (K p q : ℕ) (hK : 0 < K) :
    hat K (q + 1) (((p : ℝ) + 1) / K) = if p = q then 1 else 0 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  simp only [hat]
  rw [show (K : ℝ) * ((p + 1) / K) - ((q : ℕ) + 1 : ℕ) = (p : ℝ) - q by
    push_cast; field_simp; ring]
  split_ifs with h
  · subst h; simp
  · have h' : (p : ℝ) + 1 ≤ q ∨ (q : ℝ) + 1 ≤ p := by
      rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> exact_mod_cast h
    have : 1 ≤ |(p : ℝ) - q| :=
      le_abs.2 (by rcases h' with h' | h' <;> [right; left] <;> linarith)
    exact max_eq_left (by linarith)

/-- Entry `(p, m)`, 0-based, of the matrix (77): `1` in row `2m + 1`, `1/2` in rows `2m` and
`2m + 2`. -/
private noncomputable def stencil (p m : ℕ) : ℝ :=
  if p + 1 = 2 * (m + 1) then 1 else
    if p + 1 + 1 = 2 * (m + 1) ∨ p + 1 = 2 * (m + 1) + 1 then 1 / 2 else 0

private theorem stencil_hat_sum (l : ℕ) (m : Fin (2 ^ l - 1)) (x : ℝ) :
    ∑ p : Fin (2 ^ (l + 1) - 1), stencil p m * hat (2 ^ (l + 1)) ((p : ℕ) + 1) x =
      hat (2 ^ l) ((m : ℕ) + 1) x := by
  have hm := m.2
  rw [hat_ref, pow_succ, mul_comm (2 ^ l) 2,
    Fin.sum_univ_eq_sum_range (fun p => stencil p m * hat (2 * 2 ^ l) (p + 1) x)]
  generalize 2 ^ l = N at *
  have key : ∀ p : ℕ, stencil p m * hat (2 * N) (p + 1) x =
      (if p = 2 * m + 1 then hat (2 * N) (2 * m + 2) x else 0) +
      (if p = 2 * m then 1 / 2 * hat (2 * N) (2 * m + 1) x else 0) +
      (if p = 2 * m + 2 then 1 / 2 * hat (2 * N) (2 * m + 3) x else 0) := by
    intro p
    rw [stencil]
    split_ifs <;> first | omega | (subst_vars; simp)
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  ring

private theorem interp_eq (l : ℕ) :
    interp 1 l (l + 1) = fun (q : Node 1 (2 ^ (l + 1))) (r : Node 1 (2 ^ l)) =>
      stencil (q 0 : ℕ) (r 0 : ℕ) := by
  -- `interp` is a `Classical.choose`: pin it down by existence (`hex`) and uniqueness (`uniq`).
  have hs : ∀ (K : ℕ) (f : (Fin 1 → Fin K) → ℝ), ∑ q, f q = ∑ p : Fin K, f (fun _ => p) :=
    fun K f => Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin K)) f (fun p => f (fun _ => p))
      (fun q => by congr; ext i; simp [Subsingleton.elim i 0])
  have hn : ∀ (n : ℕ) (q : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)),
      nodal 1 n q x = hat n (q 0 + 1) (x 0) := by simp [nodal]
  set E : Matrix (Node 1 (2 ^ (l + 1))) (Node 1 (2 ^ l)) ℝ := fun q r =>
      stencil (q 0 : ℕ) (r 0 : ℕ) with hE
  have hex : IsInterpolation 1 l (l + 1) E := by
    intro u x _
    simp only [hn]
    rw [hs, hs]
    simp only [Matrix.mulVec, dotProduct, hs, hE, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← stencil_hat_sum l m (x 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have uniq : ∀ I : Matrix (Node 1 (2 ^ (l + 1))) (Node 1 (2 ^ l)) ℝ,
      IsInterpolation 1 l (l + 1) I → ∀ (p : Fin (2 ^ (l + 1) - 1)) (r : Fin (2 ^ l - 1)),
        I (fun _ => p) (fun _ => r) =
          hat (2 ^ l) (r + 1) (((p : ℕ) + 1) / (2 ^ (l + 1) : ℕ)) := by
    intro I hI p r
    have hp : ((p : ℕ) + 1 : ℝ) ≤ (2 ^ (l + 1) : ℕ) := by
      have := p.2; have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
      exact_mod_cast (by omega : (p : ℕ) + 1 ≤ 2 ^ (l + 1))
    have hx : (WithLp.toLp 2 (fun _ => (((p : ℕ) + 1 : ℝ) / (2 ^ (l + 1) : ℕ))) :
        EuclideanSpace ℝ (Fin 1)) ∈ closedUnitCube 1 := by
      intro i
      refine ⟨by positivity, ?_⟩
      have : (0 : ℝ) < (2 ^ (l + 1) : ℕ) := by positivity
      simpa using div_le_one_of_le₀ hp this.le
    have := hI (Pi.single (fun _ => r) 1) _ hx
    simp only [hn, hs] at this
    have hpos : 0 < 2 ^ (l + 1) := by positivity
    have e1 : ∀ x : Fin (2 ^ (l + 1) - 1), hat (2 ^ (l + 1)) ((x : ℕ) + 1)
        (((p : ℕ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)) = if (p : ℕ) = x then 1 else 0 :=
      fun x => hat_node _ _ _ hpos
    simp only [e1] at this
    have e2 : ∀ x : Fin (2 ^ l - 1), ((fun _ : Fin 1 => x) = fun _ => r) ↔ x = r :=
      fun x => ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
    simp [Pi.single_apply, e2, ← Fin.ext_iff] at this
    simpa using this
  have hch := Classical.choose_spec (⟨E, hex⟩ : ∃ I, IsInterpolation 1 l (l + 1) I)
  have hdef : interp 1 l (l + 1) =
      Classical.choose (⟨E, hex⟩ : ∃ I, IsInterpolation 1 l (l + 1) I) := dif_pos _
  rw [hdef]
  ext q r
  have hq : (fun _ => q 0 : Node 1 (2 ^ (l + 1))) = q :=
    funext fun i => by rw [Subsingleton.elim i 0]
  have hr : (fun _ => r 0 : Node 1 (2 ^ l)) = r := funext fun i => by rw [Subsingleton.elim i 0]
  rw [← hq, ← hr]
  exact (uniq _ hch (q 0) (r 0)).trans (uniq E hex (q 0) (r 0)).symm

private theorem fin_sum_ite (K c : ℕ) (a : ℝ) :
    ∑ m : Fin K, (if (m : ℕ) = c then a else 0) = if c < K then a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = c then a else 0)]
  simp

private theorem stencil_nonneg (p m : ℕ) : 0 ≤ stencil p m := by
  rw [stencil]; split_ifs <;> norm_num

private theorem row_sum (K p : ℕ) : ∑ m : Fin K, stencil p m ≤ 1 := by
  rcases Nat.even_or_odd p with ⟨c, hc⟩ | ⟨c, hc⟩
  · have : ∀ m : Fin K, stencil p m = (if (m : ℕ) = c then 1 / 2 else 0) +
        (if (m : ℕ) + 1 = c then 1 / 2 else 0) := by
      intro m; rw [stencil]; split_ifs <;> first | omega | norm_num
    simp only [this, Finset.sum_add_distrib, fin_sum_ite]
    rcases c with _ | c
    · simp; split_ifs <;> norm_num
    · simp only [Nat.add_right_cancel_iff, fin_sum_ite]
      split_ifs <;> norm_num
  · have : ∀ m : Fin K, stencil p m = if (m : ℕ) = c then 1 else 0 := by
      intro m; rw [stencil]; split_ifs <;> first | omega | norm_num
    simp only [this, fin_sum_ite]
    split_ifs <;> norm_num

private theorem col_sum (K m : ℕ) : ∑ p : Fin K, stencil p m ≤ 2 := by
  have : ∀ p : Fin K, stencil p m = (if (p : ℕ) = 2 * m + 1 then 1 else 0) +
      (if (p : ℕ) = 2 * m then 1 / 2 else 0) + (if (p : ℕ) = 2 * m + 2 then 1 / 2 else 0) := by
    intro p; rw [stencil]; split_ifs <;> first | omega | norm_num
  simp only [this, Finset.sum_add_distrib, fin_sum_ite]
  split_ifs <;> norm_num

theorem solution (l : ℕ) (_hl : 1 ≤ l) : specNorm (interp1 l (l + 1)) ≤ Real.sqrt 2 := by
  have hM : ∀ p x, interp1 l (l + 1) p x = stencil p x := fun p x => by
    unfold interp1; rw [interp_eq]; rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun u => ?_
  have e1 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (interp1 l (l + 1))) u‖ ^ 2
      = ∑ p : Fin (2 ^ (l + 1) - 1), (∑ m : Fin (2 ^ l - 1), stencil p m * u m) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct, hM]
  have e2 : ‖u‖ ^ 2 = ∑ m : Fin (2 ^ l - 1), u m ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have cs : ∀ p : Fin (2 ^ (l + 1) - 1), (∑ m : Fin (2 ^ l - 1), stencil p m * u m) ^ 2 ≤
      ∑ m : Fin (2 ^ l - 1), stencil p m * u m ^ 2 := fun p => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin (2 ^ l - 1) => Real.sqrt (stencil p m))
      (fun m : Fin (2 ^ l - 1) => Real.sqrt (stencil p m) * u m)
    have e3 : ∀ m : Fin (2 ^ l - 1),
        Real.sqrt (stencil p m) * (Real.sqrt (stencil p m) * u m) = stencil p m * u m := fun m => by
      rw [← mul_assoc, Real.mul_self_sqrt (stencil_nonneg p m)]
    have e4 : ∀ m : Fin (2 ^ l - 1), Real.sqrt (stencil p m) ^ 2 = stencil p m :=
      fun m => Real.sq_sqrt (stencil_nonneg p m)
    simp only [e3, e4, mul_pow] at h
    refine h.trans ?_
    simpa using mul_le_mul_of_nonneg_right (row_sum _ p)
      (Finset.sum_nonneg fun (m : Fin (2 ^ l - 1)) _ =>
        mul_nonneg (stencil_nonneg p m) (sq_nonneg (u m)))
  have h2 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (interp1 l (l + 1))) u‖ ^ 2
      ≤ 2 * ‖u‖ ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    calc _ ≤ ∑ p : Fin (2 ^ (l + 1) - 1), ∑ m : Fin (2 ^ l - 1), stencil p m * u m ^ 2 :=
          Finset.sum_le_sum fun p _ => cs p
      _ = ∑ m : Fin (2 ^ l - 1), (∑ p : Fin (2 ^ (l + 1) - 1), stencil p m) * u m ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
      _ ≤ ∑ m, 2 * u m ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (col_sum _ m) (sq_nonneg _)
  calc _ = Real.sqrt (_ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt 2 * ‖u‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
