-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_13_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:22:03.419131+00:00
-- url     : https://prove2.me/submissions/f53bdbf8-2e8a-4fda-9f2d-376bff455276

import Mathlib
import Definitions.hex_aa.hex_fa.Def_WildeQIT_Degradable_coherentInfoChannel
import Definitions.hex_7e.hex_dd.Def_WildeQIT_Degradable_privateInfoChannel

open WildeQIT

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.6.1, p. 417.
-/


/-- **Theorem 13.6.1** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 417, (13.183)): "The private information `P(N)` of any quantum
channel `N` is never smaller than its coherent information `Q(N)`: `Q(N) ≤ P(N)`."

Formalization Note: `Q(N)` is the published `WildeQIT.Degradable.coherentInfoChannel`
(Definition 13.5.1) and `P(N)` the published `WildeQIT.Degradable.privateInfoChannel`
(Definition 13.6.1), both suprema of bounded sets; every channel in Kraus form. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : QChannel a b) :
    WildeQIT.Degradable.coherentInfoChannel N ≤ WildeQIT.Degradable.privateInfoChannel N := by
      open Matrix ComplexOrder in
      classical
      have E0 : ∀ {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (hA : A.IsHermitian)
          (f : ℝ → ℝ), (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
        intro X _ _ A hA f
        rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
        rw [Unitary.star_mul_self_of_mem (SetLike.coe_mem _), one_mul, trace_diagonal]
        rfl
      have R : ∀ {X Z : Type} [Fintype X] [Fintype Z] (l : X → ℝ) (u : Z → ℝ) (g : ℝ → ℝ),
          g 0 = 0 → (∀ n : ℕ, 1 ≤ n → ∑ i, l i ^ n = ∑ z, u z ^ n) →
          ∑ i, g (l i) = ∑ z, g (u z) := by
        intro X Z _ _ l u g hg h
        classical
        set S : Finset ℝ := Finset.univ.image l ∪ Finset.univ.image u ∪ {0}
        set q := Lagrange.interpolate S id g
        have hq : ∀ s ∈ S, g s = q.eval s := fun s hs =>
          (Lagrange.eval_interpolate_at_node (v := id) (r := g) (Set.injOn_id _) hs).symm
        have hl : ∀ i, g (l i) = q.eval (l i) := fun i => hq _ (by simp [S])
        have hu : ∀ z, g (u z) = q.eval (u z) := fun z => hq _ (by simp [S])
        have h0 : q.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, ← hq 0 (by simp [S]), hg]
        simp_rw [hl, hu, Polynomial.eval_eq_sum_range]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Z))]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp [h0]
        · rw [h n hn]
      have E1 : ∀ {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (hA : A.IsHermitian),
          QAlgorithms.vnEntropy A = (∑ i, Real.negMulLog (hA.eigenvalues i)) / Real.log 2 := by
        intro X _ _ A hA
        unfold QAlgorithms.vnEntropy
        rw [E0 A hA, Finset.sum_div, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Real.negMulLog, Real.logb]
        ring
      have PT : ∀ {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (hA : A.IsHermitian)
          (n : ℕ), (A ^ n).trace = ((∑ i, (hA.eigenvalues i) ^ n : ℝ) : ℂ) := by
        intro X _ _ A hA n
        have hsa : IsSelfAdjoint A := hA
        rw [← cfc_pow_id (R := ℝ) A n hsa, E0 A hA, Complex.ofReal_sum]
      have P : ∀ {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
          (A : Matrix X X ℂ) (B : J → Matrix Y Y ℂ), A.IsHermitian → (∀ j, (B j).IsHermitian) →
          (∀ n : ℕ, 1 ≤ n → (A ^ n).trace = ∑ j, ((B j) ^ n).trace) →
          QAlgorithms.vnEntropy A = ∑ j, QAlgorithms.vnEntropy (B j) := by
        intro X Y J _ _ _ _ _ A B hA hB h
        rw [E1 A hA]
        simp_rw [fun j => E1 (B j) (hB j)]
        rw [← Finset.sum_div]
        congr 1
        have := R hA.eigenvalues (fun p : J × Y => (hB p.1).eigenvalues p.2) Real.negMulLog
          Real.negMulLog_zero (by
            intro n hn
            have h1 := h n hn
            rw [PT A hA] at h1
            simp_rw [fun j => PT (B j) (hB j) n] at h1
            rw [← Complex.ofReal_sum] at h1
            rw [Fintype.sum_prod_type]
            exact_mod_cast h1)
        rw [this, Fintype.sum_prod_type]
      have S : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (M : Matrix X Y ℂ), QAlgorithms.vnEntropy (M * Mᴴ) = QAlgorithms.vnEntropy ((Mᴴ * M)ᵀ) := by
        intro X Y _ _ _ _ M
        have := P (J := Unit) (M * Mᴴ) (fun _ => (Mᴴ * M)ᵀ) (isHermitian_mul_conjTranspose_self M)
          (fun _ => (isHermitian_conjTranspose_mul_self M).transpose) (by
            intro n hn
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            clear hn
            rw [Fintype.sum_unique, ← transpose_pow, trace_transpose]
            have hk : (M * Mᴴ) ^ (k + 1) = M * (Mᴴ * M) ^ k * Mᴴ := by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
            rw [hk, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← pow_succ])
        rw [this, Fintype.sum_unique]
      have C0 : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (p : X → ℝ) (σ : X → Matrix Y Y ℂ), WildeQIT.Degradable.cqState p σ =
            (blockDiagonal fun x => (p x : ℂ) • σ x).submatrix Prod.swap Prod.swap := by
        intro X Y _ _ _ _ p σ
        ext ⟨x, i⟩ ⟨x', j⟩
        simp only [WildeQIT.Degradable.cqState, Matrix.sum_apply, kronecker, kroneckerMap_apply,
          submatrix_apply, Prod.swap_prod_mk, blockDiagonal_apply, Matrix.single_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · by_cases h : x = x' <;> simp [h]
        · intro z _ hz; simp; intro h; exact absurd h hz
        · simp
      have C1 : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (p : X → ℝ) (σ : X → Matrix Y Y ℂ), QAlgorithms.traceRight (WildeQIT.Degradable.cqState p σ) =
            diagonal fun x => (p x : ℂ) * (σ x).trace := by
        intro X Y _ _ _ _ p σ
        rw [C0]
        ext x x'
        simp [QAlgorithms.traceRight, blockDiagonal_apply, diagonal_apply, Matrix.trace, Finset.mul_sum]
      have C2 : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (p : X → ℝ) (σ : X → Matrix Y Y ℂ) (n : ℕ), ((WildeQIT.Degradable.cqState p σ) ^ n).trace =
            ∑ x, (((p x : ℂ) • σ x) ^ n).trace := by
        intro X Y _ _ _ _ p σ n
        rw [C0]
        have : ∀ (M : Matrix (Y × X) (Y × X) ℂ) (n : ℕ), (M.submatrix Prod.swap Prod.swap) ^ n =
            (M ^ n).submatrix Prod.swap Prod.swap := by
          intro M n
          induction n with
          | zero => ext ⟨a, b⟩ ⟨c, d⟩; simp [one_apply, and_comm]
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            exact submatrix_mul_equiv _ _ _ (Equiv.prodComm X Y) _
        rw [this, ← blockDiagonal_pow]
        have htr : ∀ (M : Matrix (Y × X) (Y × X) ℂ), (M.submatrix Prod.swap Prod.swap).trace = M.trace := by
          intro M
          simp only [Matrix.trace, diag, submatrix_apply]
          exact Equiv.sum_comp (Equiv.prodComm X Y) (fun i => M i i)
        rw [htr, trace_blockDiagonal]
        rfl
      have C3 : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (p : X → ℝ) (σ : X → Matrix Y Y ℂ), (∀ x, (σ x).IsHermitian) →
            (WildeQIT.Degradable.cqState p σ).IsHermitian := by
        intro X Y _ _ _ _ p σ hσ
        rw [C0]
        refine IsHermitian.submatrix ?_ _
        rw [isHermitian_blockDiagonal_iff]
        intro x
        unfold IsHermitian
        rw [conjTranspose_smul, (hσ x).eq, Complex.star_def, Complex.conj_ofReal]
      have E3 : ∀ {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ), A.PosSemidef →
          ∀ t : ℝ, A.trace = (t : ℂ) →
          Real.negMulLog t / Real.log 2 ≤ QAlgorithms.vnEntropy A ∧
          QAlgorithms.vnEntropy A ≤ (Real.negMulLog t + t * Real.log (Fintype.card X)) / Real.log 2 := by
        intro X _ _ A hA t ht
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [E1 A hA.1]
        have hnn := hA.eigenvalues_nonneg
        have hsum : ∑ i, hA.1.eigenvalues i = t := by
          have := hA.1.trace_eq_sum_eigenvalues
          rw [ht] at this
          have h' := congrArg Complex.re this
          simp only [Complex.ofReal_re, Complex.re_sum] at h'
          rw [h']; rfl
        have hle : ∀ i, hA.1.eigenvalues i ≤ t := fun i => by
          rw [← hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
        constructor
        · apply div_le_div_of_nonneg_right _ hl2.le
          have : Real.negMulLog t = ∑ i, (- hA.1.eigenvalues i * Real.log t) := by
            rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum, Real.negMulLog]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hnn i).eq_or_lt with h | h
          · rw [← h]; simp
          · rw [Real.negMulLog]
            have := Real.log_le_log h (hle i)
            nlinarith
        · apply div_le_div_of_nonneg_right _ hl2.le
          rcases isEmpty_or_nonempty X with hX | hX
          · have : t = 0 := by rw [← hsum]; simp
            simp [this]
          have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
          have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
            (w := fun _ => ((Fintype.card X : ℝ))⁻¹) (p := hA.1.eigenvalues)
            (fun i _ => inv_nonneg.mpr hd.le) (by simp [Finset.card_univ])
            (fun i _ => Set.mem_Ici.mpr (hnn i))
          simp only [smul_eq_mul, ← Finset.mul_sum, hsum] at hJ
          rw [mul_comm, Real.negMulLog_mul, Real.negMulLog, Real.log_inv] at hJ
          have h4 := mul_le_mul_of_nonneg_left hJ hd.le
          have hdne : (Fintype.card X : ℝ) ≠ 0 := hd.ne'
          have e1 : (Fintype.card X : ℝ) * ((∑ i, Real.negMulLog (hA.1.eigenvalues i)) *
              (Fintype.card X : ℝ)⁻¹) = ∑ i, Real.negMulLog (hA.1.eigenvalues i) := by
            field_simp
          have e2 : (Fintype.card X : ℝ) * (t * (-(Fintype.card X : ℝ)⁻¹ * -Real.log (Fintype.card X))
              + (Fintype.card X : ℝ)⁻¹ * Real.negMulLog t) =
              Real.negMulLog t + t * Real.log (Fintype.card X) := by
            field_simp; ring
          linarith
      have Ntr : ∀ ρ : Matrix a a ℂ, (N.apply ρ).trace = ρ.trace := by
        intro ρ
        unfold WildeQIT.QChannel.apply
        rw [trace_sum]
        simp_rw [fun i => trace_mul_comm (N.K i * ρ) (N.K i)ᴴ, ← Matrix.mul_assoc, ← trace_sum,
          ← Finset.sum_mul, N.complete, Matrix.one_mul]
      have Npsd : ∀ ρ : Matrix a a ℂ, ρ.PosSemidef → (N.apply ρ).PosSemidef := by
        intro ρ hρ
        unfold WildeQIT.QChannel.apply
        exact posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same _
      have NcForm : ∀ ρ : Matrix a a ℂ, WildeQIT.Degradable.complementaryApply N ρ =
          ∑ y : b, (Matrix.of fun (i : N.ι) (x : a) => N.K i y x) * ρ *
            (Matrix.of fun (i : N.ι) (x : a) => N.K i y x)ᴴ := by
        intro ρ
        ext i j
        simp only [WildeQIT.Degradable.complementaryApply, WildeQIT.partialTraceLeft,
          WildeQIT.Degradable.isometricExtension, Matrix.sum_apply, mul_apply, of_apply,
          conjTranspose_apply]
      have Vcomp : ∑ y : b, (Matrix.of fun (i : N.ι) (x : a) => N.K i y x)ᴴ *
            (Matrix.of fun (i : N.ι) (x : a) => N.K i y x) = 1 := by
        rw [← N.complete]
        ext x x'
        simp only [Matrix.sum_apply, mul_apply, of_apply, conjTranspose_apply]
        rw [Finset.sum_comm]
      have Nctr : ∀ ρ : Matrix a a ℂ, (WildeQIT.Degradable.complementaryApply N ρ).trace = ρ.trace := by
        intro ρ
        rw [NcForm, trace_sum]
        simp_rw [fun y => trace_mul_comm ((Matrix.of fun (i : N.ι) (x : a) => N.K i y x) * ρ)
          (Matrix.of fun (i : N.ι) (x : a) => N.K i y x)ᴴ, ← Matrix.mul_assoc, ← trace_sum,
          ← Finset.sum_mul, Vcomp, Matrix.one_mul]
      have Ncpsd : ∀ ρ : Matrix a a ℂ, ρ.PosSemidef →
          (WildeQIT.Degradable.complementaryApply N ρ).PosSemidef := by
        intro ρ hρ
        rw [NcForm]
        exact posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same _
      have Ia : ∀ v : a → ℂ, N.apply (vecMulVec v (star v)) =
          (Matrix.of fun (y : b) (i : N.ι) => ∑ x, N.K i y x * v x) *
          (Matrix.of fun (y : b) (i : N.ι) => ∑ x, N.K i y x * v x)ᴴ := by
        intro v
        ext y y'
        simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, mul_apply, vecMulVec_apply, of_apply,
          conjTranspose_apply, star_sum, star_mul', Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun x' _ => ?_
        ring
      have Ib : ∀ v : a → ℂ, WildeQIT.Degradable.complementaryApply N (vecMulVec v (star v)) =
          ((Matrix.of fun (y : b) (i : N.ι) => ∑ x, N.K i y x * v x)ᴴ *
          (Matrix.of fun (y : b) (i : N.ι) => ∑ x, N.K i y x * v x))ᵀ := by
        intro v
        ext i j
        simp only [WildeQIT.Degradable.complementaryApply, WildeQIT.partialTraceLeft,
          WildeQIT.Degradable.isometricExtension, transpose_apply,
          Matrix.sum_apply, mul_apply, vecMulVec_apply, of_apply,
          conjTranspose_apply, star_sum, star_mul', Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun x' _ => ?_
        ring
      have Ic : ∀ (m : ℕ) (ψ : EuclideanSpace ℂ (Fin m × a)), QAlgorithms.idTensorSuperop (R := Fin m) N.apply (QAlgorithms.pureDensity ψ) =
          (Matrix.of fun (ry : Fin m × b) (i : N.ι) => ∑ x, N.K i ry.2 x * ψ (ry.1, x)) *
          (Matrix.of fun (ry : Fin m × b) (i : N.ι) => ∑ x, N.K i ry.2 x * ψ (ry.1, x))ᴴ := by
        intro m ψ
        ext ⟨r, y⟩ ⟨r', y'⟩
        simp only [QAlgorithms.idTensorSuperop, QAlgorithms.pureDensity, WildeQIT.QChannel.apply,
          Matrix.sum_apply, mul_apply, of_apply,
          conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [Complex.star_def]
        ring
      have Id : ∀ (m : ℕ) (ψ : EuclideanSpace ℂ (Fin m × a)), ∑ r : Fin m, WildeQIT.Degradable.complementaryApply N
            (vecMulVec (fun x => ψ (r, x)) (star (fun x => ψ (r, x)))) =
          ((Matrix.of fun (ry : Fin m × b) (i : N.ι) => ∑ x, N.K i ry.2 x * ψ (ry.1, x))ᴴ *
          (Matrix.of fun (ry : Fin m × b) (i : N.ι) => ∑ x, N.K i ry.2 x * ψ (ry.1, x)))ᵀ := by
        intro m ψ
        simp_rw [Ib]
        ext i j
        simp only [Matrix.sum_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, of_apply,
          conjTranspose_apply]
      have Ie : ∀ (m : ℕ) (ψ : EuclideanSpace ℂ (Fin m × a)), WildeQIT.partialTraceLeft
            (QAlgorithms.idTensorSuperop (R := Fin m) N.apply (QAlgorithms.pureDensity ψ)) =
          ∑ r : Fin m, N.apply (vecMulVec (fun x => ψ (r, x)) (star (fun x => ψ (r, x)))) := by
        intro m ψ
        ext y y'
        simp only [WildeQIT.partialTraceLeft, QAlgorithms.idTensorSuperop, QAlgorithms.pureDensity,
          Matrix.sum_apply, of_apply]
        rfl
      have C4 : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          (p : X → ℝ) (σ : X → Matrix Y Y ℂ), QAlgorithms.traceLeft (WildeQIT.Degradable.cqState p σ) =
            ∑ x, (p x : ℂ) • σ x := by
        intro X Y _ _ _ _ p σ
        rw [C0]
        ext i j
        simp [QAlgorithms.traceLeft, Matrix.sum_apply]
      have Nsmul : ∀ (c : ℂ) (ρ : Matrix a a ℂ), N.apply (c • ρ) = c • N.apply ρ := by
        intro c ρ
        simp only [WildeQIT.QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      have Ncsmul : ∀ (c : ℂ) (ρ : Matrix a a ℂ), WildeQIT.Degradable.complementaryApply N (c • ρ) =
          c • WildeQIT.Degradable.complementaryApply N ρ := by
        intro c ρ
        simp only [NcForm, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      have hP : WildeQIT.Degradable.privateInfoChannel N = ⨆ ρ : WildeQIT.Degradable.CQInput a,
          (DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x)) -
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob
            fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x))) := rfl
      have hpos : ∀ (ρ : WildeQIT.Degradable.CQInput a) (x : Fin ρ.k), (0 : ℂ) ≤ (ρ.p.prob x : ℂ) :=
        fun ρ x => Complex.zero_le_real.mpr (ρ.p.nonneg x)
      have Vdecomp : ∀ ρ : WildeQIT.Degradable.CQInput a,
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x)) -
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob
            fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x)) =
          QAlgorithms.vnEntropy (∑ x, (ρ.p.prob x : ℂ) • N.apply (ρ.ρ x)) -
          QAlgorithms.vnEntropy (∑ x, (ρ.p.prob x : ℂ) • WildeQIT.Degradable.complementaryApply N (ρ.ρ x))
          - ∑ x, QAlgorithms.vnEntropy ((ρ.p.prob x : ℂ) • N.apply (ρ.ρ x))
          + ∑ x, QAlgorithms.vnEntropy ((ρ.p.prob x : ℂ) • WildeQIT.Degradable.complementaryApply N (ρ.ρ x)) := by
        intro ρ
        unfold DattaDiscord.mutualInfo
        rw [C1, C1, C4, C4]
        simp_rw [Ntr, Nctr]
        rw [P (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x))
          (fun x => (ρ.p.prob x : ℂ) • N.apply (ρ.ρ x))
          (C3 _ _ fun x => (Npsd _ (ρ.isDensity x).1).1)
          (fun x => ((Npsd _ (ρ.isDensity x).1).smul (hpos ρ x)).1)
          (fun n _ => C2 _ _ n)]
        rw [P (WildeQIT.Degradable.cqState ρ.p.prob fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x))
          (fun x => (ρ.p.prob x : ℂ) • WildeQIT.Degradable.complementaryApply N (ρ.ρ x))
          (C3 _ _ fun x => (Ncpsd _ (ρ.isDensity x).1).1)
          (fun x => ((Ncpsd _ (ρ.isDensity x).1).smul (hpos ρ x)).1)
          (fun n _ => C2 _ _ n)]
        ring
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have Bound : ∀ ρ : WildeQIT.Degradable.CQInput a,
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x)) -
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob
            fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x)) ≤
          (Real.log (Fintype.card b) + Real.log (Fintype.card N.ι)) / Real.log 2 := by
        intro ρ
        rw [Vdecomp]
        have hB := (E3 (∑ x, (ρ.p.prob x : ℂ) • N.apply (ρ.ρ x))
          (posSemidef_sum _ fun x _ => (Npsd _ (ρ.isDensity x).1).smul (hpos ρ x)) 1 (by
            rw [trace_sum]
            simp_rw [trace_smul, Ntr, (ρ.isDensity _).2, smul_eq_mul, mul_one]
            rw [← Complex.ofReal_sum, ρ.p.sum_eq_one])).2
        have hE := (E3 (∑ x, (ρ.p.prob x : ℂ) • WildeQIT.Degradable.complementaryApply N (ρ.ρ x))
          (posSemidef_sum _ fun x _ => (Ncpsd _ (ρ.isDensity x).1).smul (hpos ρ x)) 1 (by
            rw [trace_sum]
            simp_rw [trace_smul, Nctr, (ρ.isDensity _).2, smul_eq_mul, mul_one]
            rw [← Complex.ofReal_sum, ρ.p.sum_eq_one])).1
        simp only [Real.negMulLog_one, zero_add, one_mul, zero_div] at hB hE
        have hx : ∀ x, QAlgorithms.vnEntropy ((ρ.p.prob x : ℂ) • WildeQIT.Degradable.complementaryApply N (ρ.ρ x))
            - QAlgorithms.vnEntropy ((ρ.p.prob x : ℂ) • N.apply (ρ.ρ x)) ≤
            ρ.p.prob x * Real.log (Fintype.card N.ι) / Real.log 2 := by
          intro x
          have h1 := (E3 _ ((Ncpsd _ (ρ.isDensity x).1).smul (hpos ρ x)) (ρ.p.prob x) (by
            rw [trace_smul, Nctr, (ρ.isDensity _).2, smul_eq_mul, mul_one])).2
          have h2 := (E3 _ ((Npsd _ (ρ.isDensity x).1).smul (hpos ρ x)) (ρ.p.prob x) (by
            rw [trace_smul, Ntr, (ρ.isDensity _).2, smul_eq_mul, mul_one])).1
          rw [add_div] at h1
          linarith
        have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ρ.p.sum_eq_one, one_mul] at hs
        rw [add_div]
        linarith
      have trvv : ∀ v : a → ℂ, (vecMulVec v (star v)).trace = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
        intro v
        simp only [Matrix.trace, diag, vecMulVec_apply, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have Pure : ∀ (x0 : a) (φ : WildeQIT.Degradable.PureInput a), ∃ ρ : WildeQIT.Degradable.CQInput a,
          WildeQIT.Degradable.coherentInfoState
            (QAlgorithms.idTensorSuperop (R := Fin φ.m) N.apply (QAlgorithms.pureDensity φ.ψ)) =
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x)) -
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob
            fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x)) := by
        intro x0 φ
        obtain ⟨m, ψ, hψ⟩ := φ
        set pr : Fin m → ℝ := fun r => ∑ x, ‖ψ (r, x)‖ ^ 2 with hpr
        have hpr_nn : ∀ r, 0 ≤ pr r := fun r => Finset.sum_nonneg fun x _ => sq_nonneg _
        have hpr_sum : ∑ r, pr r = 1 := by
          have : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at this
          exact this
        set e0 : a → ℂ := Pi.single x0 1 with he0
        set ρf : Fin m → Matrix a a ℂ := fun r => if pr r = 0 then vecMulVec e0 (star e0) else
          ((pr r : ℂ))⁻¹ • vecMulVec (fun x => ψ (r, x)) (star fun x => ψ (r, x)) with hρf
        have hden : ∀ r, WildeQIT.IsDensityOperator (ρf r) := by
          intro r
          by_cases h : pr r = 0
          · simp only [hρf, h, if_true]
            refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
            rw [trvv, Finset.sum_eq_single x0 (fun x _ hx => by simp [he0, hx]) (by simp)]
            simp [he0]
          · simp only [hρf, h, if_false]
            refine ⟨(posSemidef_vecMulVec_self_star _).smul ?_, ?_⟩
            · exact inv_nonneg.mpr (Complex.zero_le_real.mpr (hpr_nn r))
            · rw [trace_smul, trvv, smul_eq_mul]
              exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h)
        refine ⟨⟨m, ⟨pr, hpr_nn, hpr_sum⟩, ρf, hden⟩, ?_⟩
        have hpρ : ∀ r, (pr r : ℂ) • ρf r = vecMulVec (fun x => ψ (r, x)) (star fun x => ψ (r, x)) := by
          intro r
          by_cases h : pr r = 0
          · have h0 : (fun x => ψ (r, x)) = 0 := by
              funext x
              have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖ψ (r, x)‖)).mp h x
                (Finset.mem_univ x)
              simpa using this
            rw [h0, h]
            simp
          · simp only [hρf, h, if_false]
            rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul]
        rw [Vdecomp]
        simp only
        simp_rw [← Nsmul, ← Ncsmul, hpρ]
        unfold WildeQIT.Degradable.coherentInfoState
        rw [Ie m ψ, Id m ψ, Ic m ψ, S]
        simp_rw [Ia, Ib, S]
        ring
      rcases isEmpty_or_nonempty a with ha | ⟨⟨x0⟩⟩
      · have h1 : IsEmpty (WildeQIT.Degradable.PureInput a) := ⟨fun φ => by
          have := φ.norm_eq_one
          rw [EuclideanSpace.norm_eq] at this
          simp at this⟩
        have h2 : IsEmpty (WildeQIT.Degradable.CQInput a) := ⟨fun ρ => by
          rcases ρ with ⟨k, p, σ, hσ⟩
          cases k with
          | zero => have := p.sum_eq_one; simp at this
          | succ k =>
            have := (hσ 0).2
            simp [Matrix.trace] at this⟩
        unfold WildeQIT.Degradable.coherentInfoChannel
        rw [hP, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
      · haveI : Nonempty (WildeQIT.Degradable.PureInput a) :=
          ⟨⟨1, EuclideanSpace.single (0, x0) 1, by simp⟩⟩
        unfold WildeQIT.Degradable.coherentInfoChannel
        apply ciSup_le
        intro φ
        obtain ⟨ρ, hρ⟩ := Pure x0 φ
        rw [hρ, hP]
        refine le_ciSup (f := fun ρ : WildeQIT.Degradable.CQInput a =>
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob fun x => N.apply (ρ.ρ x)) -
          DattaDiscord.mutualInfo (WildeQIT.Degradable.cqState ρ.p.prob
            fun x => WildeQIT.Degradable.complementaryApply N (ρ.ρ x))) ?_ ρ
        refine ⟨(Real.log (Fintype.card b) + Real.log (Fintype.card N.ι)) / Real.log 2, ?_⟩
        rintro _ ⟨ρ', rfl⟩
        exact Bound ρ'
