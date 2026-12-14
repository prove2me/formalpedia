-- Prove2me | solution 1 for NoisyStorageOT.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:08:02.594667+00:00
-- url     : https://prove2.me/submissions/9eb954da-5299-46af-998b-210015ed4ae3

import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

open NoisyStorageOT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

private theorem gram {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.PosSemidef) : ∃ B, Bᴴ * B = A := by
  let B := CFC.sqrt A
  have hb : 0 ≤ B := CFC.sqrt_nonneg _
  exact ⟨B, by rw [hb.posSemidef.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self A h.nonneg⟩

private theorem dual_bound {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : X → Matrix I I ℂ) (Y : Matrix I I ℂ) (hY : ∀ x, (Y - A x).PosSemidef)
    (M : X → Matrix I I ℂ) (hM : IsPOVM M) :
    ∑ x, (M x * A x).trace.re ≤ Y.trace.re := by
  have point (x : X) : (M x * A x).trace.re ≤ (M x * Y).trace.re := by
    obtain ⟨B,hB⟩ := gram (hM.1 x)
    have h := (RCLike.nonneg_iff.mp (((hY x).mul_mul_conjTranspose_same B).trace_nonneg)).1
    change 0 ≤ (B * (Y-A x) * Bᴴ).trace.re at h
    rw [trace_mul_cycle, hB, Matrix.mul_sub, trace_sub, Complex.sub_re] at h
    linarith
  calc
    _ ≤ ∑ x, (M x * Y).trace.re := Finset.sum_le_sum fun x _ => point x
    _ = _ := by rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hM.2, one_mul]

private theorem optimal_guess {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : X → Matrix I I ℂ) (Y : Matrix I I ℂ) (hY : ∀ x, (Y - A x).PosSemidef)
    (M : X → Matrix I I ℂ) (hM : IsPOVM M) (he : ∑ x, M x * A x = Y) :
    guessProb A = Y.trace.re := by
  have hit : ∑ x, (M x * A x).trace.re = Y.trace.re := by
    rw [← Complex.re_sum,← trace_sum,he]
  apply IsGreatest.csSup_eq
  exact ⟨⟨M,hM,hit.symm⟩,fun _ ⟨N,hN,e⟩ => e.trans_le (dual_bound A Y hY N hN)⟩

-- Diagonalize the difference of the two blocks. The winning measurement chooses
-- the first block on the nonnegative spectrum and the second on its complement.
private theorem binary_pair {I : Type} [Fintype I] [DecidableEq I]
    (A : Bool → Matrix I I ℂ) (hA : ∀ b, (A b).PosSemidef) :
    ∃ (M : Bool → Matrix I I ℂ) (Y : Matrix I I ℂ),
      IsPOVM M ∧ (∀ b, (Y - A b).PosSemidef) ∧ ∑ b, M b * A b = Y := by
  classical
  have hd := (hA false).isHermitian.sub (hA true).isHermitian
  let U := hd.eigenvectorUnitary
  let Φ : (I → ℂ) →+* Matrix I I ℂ :=
    (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toRingEquiv.toRingHom.comp (diagonalRingHom I ℂ)
  have hp (f : I → ℂ) (hf : ∀ i, 0 ≤ f i) : (Φ f).PosSemidef := by
    change (Unitary.conjStarAlgAut ℂ _ U (diagonal f)).PosSemidef
    rw [Unitary.conjStarAlgAut_apply]
    exact (PosSemidef.diagonal hf).mul_mul_conjTranspose_same _
  let l := hd.eigenvalues
  let p : I → ℂ := fun i => if 0 ≤ l i then 1 else 0
  let q : I → ℂ := fun i => if 0 ≤ l i then 0 else 1
  let s : I → ℂ := fun i => if 0 ≤ l i then (l i : ℂ) else 0
  let t : I → ℂ := fun i => if 0 ≤ l i then 0 else -(l i : ℂ)
  have hspec : A false - A true = Φ (s-t) := by
    convert hd.spectral_theorem using 1
    change Φ (s-t) = Φ (fun i => (l i : ℂ))
    congr 1
    funext i; simp only [Pi.sub_apply,s,t]; split_ifs <;> simp
  have hs : (Φ s).PosSemidef := hp _ fun i => by dsimp [s]; split_ifs <;> simp_all
  have ht : (Φ t).PosSemidef := hp _ fun i => by
    dsimp [t]
    split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (RCLike.ofReal_nonpos.mpr (le_of_not_ge h))
  have hpq : Φ p + Φ q = 1 := by
    rw [← map_add,← Φ.map_one]
    congr 1
    funext i; simp only [Pi.add_apply,p,q]; split_ifs <;> simp
  have hpt : Φ p * Φ t = 0 := by
    rw [← map_mul,← Φ.map_zero]
    congr 1
    funext i; simp only [Pi.mul_apply,p,t]; split_ifs <;> simp
  have hqs : Φ q * Φ s = 0 := by
    rw [← map_mul,← Φ.map_zero]
    congr 1
    funext i; simp only [Pi.mul_apply,q,s]; split_ifs <;> simp
  let Y := A true + Φ s
  have h0 : Y - A false = Φ t := by
    rw [map_sub] at hspec
    dsimp [Y]
    linear_combination (norm := abel) -hspec
  have h1 : Y - A true = Φ s := by dsimp [Y]; abel
  let M : Bool → Matrix I I ℂ := fun b => if b then Φ q else Φ p
  have hm : IsPOVM M := by
    constructor
    · intro b; cases b
      · exact hp p fun i => by dsimp [p]; split_ifs <;> simp
      · exact hp q fun i => by dsimp [q]; split_ifs <;> simp
    · simpa [M,Fintype.sum_bool,add_comm] using hpq
  refine ⟨M,Y,hm,?_,?_⟩
  · intro b; cases b
    · rwa [h0]
    · rwa [h1]
  · have eqn (b : Bool) : M b * (Y-A b) = 0 := by
      cases b
      · rw [h0]; exact hpt
      · rw [h1]; exact hqs
    have win (b : Bool) : M b * A b = M b * Y := by
      have h := eqn b; rw [Matrix.mul_sub,sub_eq_zero] at h; exact h.symm
    simp_rw [win]
    rw [← Finset.sum_mul,hm.2,one_mul]

section
variable {n : ℕ} {d : Fin n → ℕ}
private abbrev Local (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) ℂ

private theorem tensor_mul (A B : (i : Fin n) → Local (d := d) i) :
    piTensor A * piTensor B = piTensor fun i => A i * B i := by
  ext x y
  simp only [piTensor,of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  symm
  apply Fintype.prod_sum

private theorem tensor_pos (A : (i : Fin n) → Local (d := d) i) (h : ∀ i, (A i).PosSemidef) :
    (piTensor A).PosSemidef := by
  choose B hB using fun i => gram (h i)
  have adj : (piTensor B)ᴴ = piTensor fun i => (B i)ᴴ := by
    ext x y
    simp [piTensor,conjTranspose_apply]
  have he : (piTensor B)ᴴ * piTensor B = piTensor A := by rw [adj,tensor_mul]; simp_rw [hB]
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

private theorem tensor_sum (A : (i : Fin n) → Bool → Local (d := d) i) :
    (∑ b : Fin n → Bool, piTensor fun i => A i (b i)) = piTensor fun i => ∑ z, A i z := by
  ext x y
  simp only [Matrix.sum_apply,piTensor,of_apply]
  symm
  apply Fintype.prod_sum

private theorem tensor_one : piTensor (fun i : Fin n => (1 : Local (d := d) i)) = 1 := by
  ext x y
  simp only [piTensor,of_apply,Matrix.one_apply,Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem tensor_trace (A : (i : Fin n) → Local (d := d) i) :
    (piTensor A).trace = ∏ i, (A i).trace := by
  change (∑ x : (i : Fin n) → Fin (d i), ∏ i, A i (x i) (x i)) = ∏ i, ∑ j, A i j j
  symm
  apply Fintype.prod_sum

-- Expand the tensor product of the upper bounds into positive terms. Removing
-- the term in which every factor is the original state leaves a positive sum.
private theorem tensor_gap (A Y : (i : Fin n) → Local (d := d) i)
    (hA : ∀ i, (A i).PosSemidef) (hY : ∀ i, (Y i - A i).PosSemidef) :
    (piTensor Y - piTensor A).PosSemidef := by
  classical
  let B (i : Fin n) (b : Bool) := if b then Y i - A i else A i
  let T (x : Fin n → Bool) := piTensor fun i => B i (x i)
  let z : Fin n → Bool := fun _ => false
  have allsum : ∑ x, T x = piTensor Y := by
    dsimp only [T]
    rw [tensor_sum]
    congr 1
    funext i
    simp [B]
  have oneTerm : T z = piTensor A := rfl
  have rest := Finset.sum_erase_add (s := Finset.univ) T (Finset.mem_univ z)
  rw [allsum,oneTerm] at rest
  rw [← eq_sub_of_add_eq rest]
  apply Matrix.nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro x _
  apply Matrix.PosSemidef.nonneg
  apply tensor_pos
  intro i
  dsimp only [B]
  split_ifs
  · exact hY i
  · exact hA i
end


theorem solution {n : ℕ} {d : Fin n → ℕ}
    (ρ : (i : Fin n) → Bool → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hρ : ∀ i b, WildeQIT.IsDensityOperator (ρ i b)) :
    guessProb (fun x : Fin n → Bool => ((2 : ℂ) ^ n)⁻¹ • piTensor (fun i => ρ i (x i))) =
        ∏ i, guessProb (fun b : Bool => (1 / 2 : ℂ) • ρ i b) ∧
    ∃ M : (i : Fin n) → Bool → Matrix (Fin (d i)) (Fin (d i)) ℂ, (∀ i, IsPOVM (M i)) ∧
      ∑ x : Fin n → Bool, ((piTensor (fun i => M i (x i)) *
          (((2 : ℂ) ^ n)⁻¹ • piTensor (fun i => ρ i (x i)))).trace).re =
        ∏ i, guessProb (fun b : Bool => (1 / 2 : ℂ) • ρ i b) := by

  let A (i : Fin n) (b : Bool) := (1/2 : ℂ) • ρ i b
  have ha (i : Fin n) (b : Bool) : (A i b).PosSemidef := by
    exact (hρ i b).1.smul (by simp : (0:ℂ) ≤ 1/2)
  choose M Y hm hy he using fun i => binary_pair (A i) (ha i)
  let N (x : Fin n → Bool) := piTensor fun i => M i (x i)
  let W (x : Fin n → Bool) := piTensor fun i => A i (x i)
  have hn : IsPOVM N := by
    constructor
    · exact fun x => tensor_pos _ fun i => (hm i).1 (x i)
    · dsimp only [N]
      rw [tensor_sum]
      simpa only [fun i => (hm i).2] using (tensor_one (d := d))
  have attain : ∑ x, N x * W x = piTensor Y := by
    dsimp only [N,W]
    simp_rw [tensor_mul]
    rw [tensor_sum (fun i z => M i z * A i z)]
    simp_rw [he]
  have opt := optimal_guess W (piTensor Y)
    (fun x => tensor_gap _ _ (fun i => ha i (x i)) (fun i => hy i (x i))) N hn attain
  have single (i) := optimal_guess (A i) (Y i) (hy i) (M i) (hm i) (he i)
  have tr (i) : ((Y i).trace.re : ℂ) = (Y i).trace := by
    have pos : (Y i).PosSemidef := by
      simpa using (hy i false).add (ha i false)
    apply Complex.ext
    · simp
    · simpa using (RCLike.nonneg_iff.mp pos.trace_nonneg).2.symm
  have value : (piTensor Y).trace.re = ∏ i, guessProb (A i) := by
    rw [tensor_trace]
    simp_rw [single]
    have prodEq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => tr i)
    rw [← prodEq,← Complex.ofReal_prod,Complex.ofReal_re]
  have scale (x : Fin n → Bool) : W x = ((2:ℂ)^n)⁻¹ • piTensor (fun i => ρ i (x i)) := by
    ext j k
    simp [W,A,piTensor,Finset.prod_mul_distrib,one_div]
  refine ⟨?_,M,hm,?_⟩
  · simp_rw [← scale]
    exact opt.trans value
  · simp_rw [← scale]
    change ∑ x, (N x * W x).trace.re = _
    rw [← Complex.re_sum,← trace_sum,attain]
    exact value
