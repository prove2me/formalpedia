-- Prove2me | solution 1 for NoisyStorageOT.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:30:57.005656+00:00
-- url     : https://prove2.me/submissions/ebf72c61-7a0e-470c-a96c-63fce26f3e7a

import Theorems.hex_68.hex_be.Thm_NoisyStorageOT_instrument_branch_bias

open Matrix NoisyStorageOT
open scoped Kronecker ComplexOrder

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def score {K : Type} [Fintype K] [DecidableEq K]
    (S : Mat → Matrix K K ℂ) (b : Basis) (M : Bool → Matrix K K ℂ) :=
  ∑ h, (M h * ((1/2 : ℂ) • S (bb84 h b))).trace.re

private def scores {K : Type} [Fintype K] [DecidableEq K]
    (S : Mat → Matrix K K ℂ) (b : Basis) := {v : ℝ | ∃ M, IsPOVM M ∧ v = score S b M}

private theorem scores_nonempty {K : Type} [Fintype K] [DecidableEq K]
    (S : Mat → Matrix K K ℂ) (b : Basis) : (scores S b).Nonempty := by
  let M := fun h : Bool => if h then (1 : Matrix K K ℂ) else 0
  refine ⟨_,M,⟨fun h => ?_,?_⟩,rfl⟩
  · cases h <;> simp [M,PosSemidef.one,PosSemidef.zero]
  · simp [M]

private theorem bounds_of_cap {K : Type} [Fintype K] [DecidableEq K]
    (S : Mat → Matrix K K ℂ) (b : Basis) (U : ℝ)
    (cap : ∀ M, IsPOVM M → |score S b M| ≤ U) :
    BddAbove (scores S b) ∧ |PgBasis S b| ≤ U := by
  have ub : U ∈ upperBounds (scores S b) := by
    rintro v ⟨M,hM,rfl⟩; exact (le_abs_self _).trans (cap _ hM)
  obtain ⟨v,hv⟩ := scores_nonempty S b
  refine ⟨⟨U,ub⟩,abs_le.mpr ⟨?_,csSup_le ⟨v,hv⟩ ub⟩⟩
  apply le_trans _ (le_csSup ⟨U,ub⟩ hv)
  obtain ⟨M,hM,rfl⟩ := hv
  exact (abs_le.mp (cap M hM)).1

private theorem disk_bound (r x z : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : x^2+z^2 ≤ 1) :
    max |z| (r*Real.sqrt (1-x^2)) + max |x| (r*Real.sqrt (1-z^2)) ≤
      max (Real.sqrt 2) (2*r) := by
  have cauchy (a b : ℝ) (h : a^2+b^2 ≤ 1) : a+b ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h,sq_nonneg (a-b)]
  have along (a : ℝ) (ha : a^2 ≤ 1) : |a| + r*Real.sqrt (1-a^2) ≤ Real.sqrt 2 := by
    have h := cauchy |a| (Real.sqrt (1-a^2)) (by rw [sq_abs,Real.sq_sqrt (by linarith)]; linarith)
    linarith [mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg (1-a^2))]
  have small (a : ℝ) : Real.sqrt (1-a^2) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr; exact ⟨by norm_num,by nlinarith [sq_nonneg a]⟩
  rcases le_total (r*Real.sqrt (1-x^2)) |z| with hz|hz <;>
    rcases le_total (r*Real.sqrt (1-z^2)) |x| with hx|hx
  · rw [max_eq_left hz,max_eq_left hx]
    exact (cauchy |z| |x| (by rw [sq_abs,sq_abs]; linarith)).trans (le_max_left _ _)
  · rw [max_eq_left hz,max_eq_right hx]
    exact (along z (by nlinarith [sq_nonneg x])).trans (le_max_left _ _)
  · rw [max_eq_right hz,max_eq_left hx,add_comm]
    exact (along x (by nlinarith [sq_nonneg z])).trans (le_max_left _ _)
  · rw [max_eq_right hz,max_eq_right hx]
    apply le_trans _ (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (small x) hr, mul_le_mul_of_nonneg_left (small z) hr]

private theorem instrument_bounds {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (A : K → J → Mat) (hA : IsInstrument A) :
    (∀ b, BddAbove (scores (depolAttack r A) b)) ∧
    DeltaMap (depolAttack r A) ≤ (2+max (Real.sqrt 2) (2*r))/4 := by
  obtain ⟨w,x,z,hw,hn,hd,cap⟩ := instrument_branch_bias r hr hr1 A hA
  let U := fun k j => max |z k j| (r*Real.sqrt (1-(x k j)^2))
  let V := fun k j => max |x k j| (r*Real.sqrt (1-(z k j)^2))
  let T := max (Real.sqrt 2) (2*r)
  have hp := bounds_of_cap (depolAttack r A) .plus ((1+∑ k, ∑ j,w k j*U k j)/2)
    (fun M hM => (cap M hM).1)
  have hq := bounds_of_cap (depolAttack r A) .cross ((1+∑ k, ∑ j,w k j*V k j)/2)
    (fun M hM => (cap M hM).2)
  refine ⟨fun b => by cases b; exact hp.1; exact hq.1, ?_⟩
  have hsum : (∑ k, ∑ j,w k j*U k j) + (∑ k, ∑ j,w k j*V k j) ≤ T := by
    calc
      _ = ∑ k, ∑ j,w k j*(U k j+V k j) := by simp [mul_add,Finset.sum_add_distrib]
      _ ≤ ∑ k, ∑ j,w k j*T := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (disk_bound r _ _ hr hr1 (hd k j)) (hw k j)
      _ = T := by simp_rw [← Finset.sum_mul]; rw [hn,one_mul]
  let p := PgBasis (depolAttack r A) .plus
  let q := PgBasis (depolAttack r A) .cross
  have ham : Real.sqrt (p*q) ≤ (|p|+|q|)/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := le_abs_self (p*q)
    rw [abs_mul] at h
    nlinarith only [h,sq_nonneg (|p|-|q|)]
  apply ham.trans
  change (|p|+|q|)/2 ≤ (2+T)/4
  linarith only [show |p| ≤ _ from hp.2,show |q| ≤ _ from hq.2,hsum]
private theorem bb_data (z : Bool) (b : Basis) :
    (bb84 z b)ᴴ = bb84 z b ∧ bb84 z b * bb84 z b = bb84 z b ∧ (bb84 z b).trace = 1 := by
  cases z <;> cases b <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [bb84, Matrix.mul_apply, Fin.sum_univ_two])
    | norm_num [bb84, Matrix.trace, Fin.sum_univ_two]


private noncomputable def t : ℝ := 1/Real.sqrt 2
private theorem t_sq : (t:ℂ)^2 = 1/2 := by
  have h : t^2 = 1/2 := by simp [t,Real.sq_sqrt]
  rw [← Complex.ofReal_pow,h]
  push_cast
  rfl

private noncomputable def P (h : Bool) : Mat :=
  let u : ℂ := if h then -(t:ℂ) else t
  !![(1+u)/2,u/2;u/2,(1-u)/2]

private theorem P_star (h : Bool) : (P h)ᴴ = P h := by
  ext i j; cases h <;> fin_cases i <;> fin_cases j <;> simp [P]

private theorem P_square (h : Bool) : P h * P h = P h := by
  ext i j; cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [t_sq] <;> ring

private theorem P_sum : P true + P false = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.one_apply] <;> ring

private theorem bb_psd (h : Bool) (b : Basis) : (bb84 h b).PosSemidef := by
  have eqn : (bb84 h b)ᴴ * bb84 h b = bb84 h b := by rw [(bb_data h b).1,(bb_data h b).2.1]
  rw [← eqn]; exact posSemidef_conjTranspose_mul_self _

private theorem bb_sum (b : Basis) : bb84 true b + bb84 false b = 1 := by
  ext i j; cases b <;> fin_cases i <;> fin_cases j <;> norm_num [bb84, Matrix.one_apply]

private theorem flag_trace (h k : Bool) :
    ((cproj h : Matrix Bool Bool ℂ) * cproj k).trace = if h=k then 1 else 0 := by
  cases h <;> cases k <;> norm_num [cproj,Matrix.trace,Matrix.mul_apply]

private theorem flag_sum : (cproj true + cproj false : Matrix Bool Bool ℂ) = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [cproj,Matrix.one_apply]

private theorem flag_psd (h : Bool) : (cproj h : Matrix Bool Bool ℂ).PosSemidef := by
  have he : (cproj h : Matrix Bool Bool ℂ)ᴴ * cproj h = cproj h := by
    ext i j; cases h <;> cases i <;> cases j <;> simp [cproj,Matrix.mul_apply]
  rw [← he]; exact posSemidef_conjTranspose_mul_self _

private theorem dtrace (r : ℝ) (A : Mat) : (depol r A).trace = A.trace := by
  simp [depol,Matrix.trace_smul, Matrix.trace_one]; ring

private theorem P_bb_trace (h : Bool) (b : Basis) : (P h * bb84 h b).trace = (1+(t:ℂ))/2 := by
  cases h <;> cases b <;> norm_num [P,bb84,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem attainable_store (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ v ∈ depolDeltaValues r, (1+r)/2 ≤ v := by
  let A : Unit → Unit → Mat := fun _ _ => 1
  have hA : IsInstrument A := by simp [IsInstrument,A]
  let S := depolAttack r A
  have e (X : Mat) : S X = (1 : Matrix Unit Unit ℂ) ⊗ₖ depol r X := by
    have ef : (cproj () : Matrix Unit Unit ℂ) = 1 := by ext i j; cases i; cases j; simp [cproj]
    simp [S,depolAttack,instrBranch,A,ef]
  have hg (b : Basis) : (1+r)/2 ≤ PgBasis S b := by
    let M := fun h : Bool => (1 : Matrix Unit Unit ℂ) ⊗ₖ bb84 h b
    have hM : IsPOVM M := by
      refine ⟨fun h => PosSemidef.one.kronecker (bb_psd h b), ?_⟩
      simp only [Fintype.sum_bool,M,← Matrix.kronecker_add, bb_sum,one_kronecker_one]
    have pair (h : Bool) : (M h * S (bb84 h b)).trace = ((1+(r:ℂ))/2) := by
      rw [e]; dsimp [M]
      rw [← mul_kronecker_mul,trace_kronecker]
      simp [depol, Matrix.mul_add, (bb_data h b).2.1, (bb_data h b).2.2,
        Matrix.trace_smul, Matrix.trace_one]; ring
    have hs : score S b M = (1+r)/2 := by
      simp [score, Matrix.trace_smul,pair,Complex.mul_re]
    exact hs ▸ le_csSup ((instrument_bounds r hr hr1 A hA).1 b) (show score S b M ∈ scores S b from ⟨M,hM,rfl⟩)
  refine ⟨DeltaMap S,⟨Unit,Unit,inferInstance,inferInstance,inferInstance,A,hA,rfl⟩,?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (hg .plus) (hg .cross) (by positivity) ((by positivity : 0 ≤ (1+r)/2).trans (hg .plus))

private theorem attainable_measure (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ v ∈ depolDeltaValues r, (1+t)/2 ≤ v := by
  let A : Bool → Unit → Mat := fun k _ => P k
  have hA : IsInstrument A := by simp [IsInstrument,A,P_star,P_square,P_sum]
  let S := depolAttack r A
  let M := fun h : Bool => (cproj h : Matrix Bool Bool ℂ) ⊗ₖ (1 : Mat)
  have hM : IsPOVM M := by
    refine ⟨fun h => (flag_psd h).kronecker PosSemidef.one, ?_⟩
    simp only [Fintype.sum_bool,M,← add_kronecker,flag_sum,one_kronecker_one]
  have hg (b : Basis) : (1+t)/2 ≤ PgBasis S b := by
    have pair (h : Bool) : (M h * S (bb84 h b)).trace = (1+(t:ℂ))/2 := by
      dsimp [M,S,depolAttack,instrBranch,A]
      rw [Finset.mul_sum,Matrix.trace_sum]
      simp only [← mul_kronecker_mul,trace_kronecker,flag_trace,one_mul,dtrace,
        Finset.univ_unique,Finset.sum_singleton,P_star,Matrix.trace_mul_cycle (P _) (bb84 h b),P_square]
      cases h <;> simp [P_bb_trace]
    have hs : score S b M = (1+t)/2 := by simp [score,Matrix.trace_smul,pair,Complex.mul_re]
    exact hs ▸ le_csSup ((instrument_bounds r hr hr1 A hA).1 b) (show score S b M ∈ scores S b from ⟨M,hM,rfl⟩)
  refine ⟨DeltaMap S,⟨Bool,Unit,inferInstance,inferInstance,inferInstance,A,hA,rfl⟩,?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  have h0 : 0 ≤ (1+t)/2 := by dsimp [t]; positivity
  exact mul_le_mul (hg .plus) (hg .cross) h0 (h0.trans (hg .plus))

theorem solution (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsGreatest (depolDeltaValues r)
      (if 1 / Real.sqrt 2 ≤ r then (1 + r) / 2 else 1 / 2 + 1 / (2 * Real.sqrt 2)) := by
  have he : 2*t = Real.sqrt 2 := by
    dsimp [t]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ht : (1+t)/2 = 1/2+1/(2*Real.sqrt 2) := by dsimp [t]; ring
  let V := if t ≤ r then (1+r)/2 else 1/2+1/(2*Real.sqrt 2)
  have hub : V ∈ upperBounds (depolDeltaValues r) := by
    rintro v ⟨K,J,iK,dK,iJ,A,hA,rfl⟩
    have h := (instrument_bounds r hr0 hr1 A hA).2
    change _ ≤ (if t ≤ r then _ else _)
    split_ifs with htr
    · rw [max_eq_right (by linarith : Real.sqrt 2 ≤ 2*r)] at h
      linarith
    · rw [max_eq_left (by linarith : 2*r ≤ Real.sqrt 2)] at h
      rw [← ht]; linarith
  have attain : ∃ v ∈ depolDeltaValues r, V ≤ v := by
    dsimp only [V]
    split_ifs
    · exact attainable_store r hr0 hr1
    · rw [← ht]; exact attainable_measure r hr0 hr1
  obtain ⟨v,hv,hge⟩ := attain
  have eqn : v = V := le_antisymm (hub hv) hge
  rw [eqn] at hv
  exact ⟨hv,hub⟩
