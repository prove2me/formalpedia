-- Prove2me | solution 1 for QaryBPQM.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:37:47.389902+00:00
-- url     : https://prove2.me/submissions/ba1b6537-816c-4234-99c5-c0a0a779aea2

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

namespace L8


lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma sqrt_q_sq (q : ℕ) : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

lemma fourier_inner (q : ℕ) [NeZero q] (j j' : ZMod q) :
    ⟪fourierVec q j, fourierVec q j'⟫_ℂ = if j = j' then 1 else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [PiLp.inner_apply]
  simp only [fourierVec, fourierFn, PiLp.toLp_apply, RCLike.inner_apply]
  have h1 : ∀ i : ZMod q, rou q (i * j') / ((Real.sqrt q : ℝ) : ℂ) *
      conj (rou q (i * j) / ((Real.sqrt q : ℝ) : ℂ)) = (1 / (q : ℂ)) * rou q ((j' - j) * i) := by
    intro i
    rw [map_div₀, Complex.conj_ofReal, rou_conj, div_mul_div_comm, ← rou_add, sqrt_q_sq]
    rw [show i * j' + -(i * j) = (j' - j) * i by ring]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_rou]
  by_cases h : j = j'
  · subst h; simp [hq0]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg h, mul_zero]


section general

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank-one matrix `|u⟩⟨v|`. -/
noncomputable def kb (u v : EuclideanSpace ℂ n) : Matrix n n ℂ := fun i j => u i * conj (v j)

lemma kb_mul_kb (u v w z : EuclideanSpace ℂ n) : kb u v * kb w z = ⟪v, w⟫_ℂ • kb u z := by
  ext i j
  simp only [kb, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma kb_psd (u : EuclideanSpace ℂ n) : (kb u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp u)
  convert this using 1
  ext i j
  simp [kb, Matrix.vecMulVec_apply]

lemma trace_kb (u : EuclideanSpace ℂ n) : (kb u u).trace = ⟪u, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, kb, PiLp.inner_apply, RCLike.inner_apply]

variable {X : Type} [Fintype X] [DecidableEq X]

lemma blk_mul (A B C D : X → EuclideanSpace ℂ n) (a b : X → ℂ)
    (h : ∀ x y, x ≠ y → ⟪B x, C y⟫_ℂ = 0) :
    (∑ x, a x • kb (A x) (B x)) * (∑ y, b y • kb (C y) (D y)) =
      ∑ x, (a x * b x * ⟪B x, C x⟫_ℂ) • kb (A x) (D x) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, smul_smul]
  · intro y _ hyx
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, h x y (Ne.symm hyx), zero_smul,
      smul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

lemma blk_nonneg (V : X → EuclideanSpace ℂ n) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ ∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x) := by
  apply Finset.sum_nonneg
  intro x _
  rw [Matrix.nonneg_iff_posSemidef]
  exact (kb_psd (V x)).smul (by exact_mod_cast hc x)

lemma blk_sqrt (V : X → EuclideanSpace ℂ n)
    (hV : ∀ x y, ⟪V x, V y⟫_ℂ = if x = y then 1 else 0) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    CFC.sqrt (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)) =
      ∑ x, ((Real.sqrt (c x) : ℝ) : ℂ) • kb (V x) (V x) := by
  rw [CFC.sqrt_eq_iff _ _ (blk_nonneg V c hc) (blk_nonneg V _ (fun x => Real.sqrt_nonneg _))]
  rw [blk_mul V V V V _ _ (fun x y hxy => by rw [hV, if_neg hxy])]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hV, if_pos rfl, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc x)]

lemma trace_blk (V : X → EuclideanSpace ℂ n) (hV1 : ∀ x, ⟪V x, V x⟫_ℂ = 1) (c : X → ℝ) :
    (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)).trace.re = ∑ x, c x := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_kb, hV1, smul_eq_mul, mul_one]
  rw [Complex.re_sum]
  simp

lemma rootFid_blk (V W : X → EuclideanSpace ℂ n)
    (hV : ∀ x y, ⟪V x, V y⟫_ℂ = if x = y then 1 else 0)
    (hVW : ∀ x y, x ≠ y → ⟪V x, W y⟫_ℂ = 0) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    rootFid (∑ x, ((p x : ℝ) : ℂ) • kb (V x) (V x)) (∑ x, ((p x : ℝ) : ℂ) • kb (W x) (W x)) =
      ∑ x, p x * ‖⟪V x, W x⟫_ℂ‖ := by
  unfold rootFid
  rw [blk_sqrt V hV p hp]
  rw [blk_mul V V W W _ _ (fun x y hxy => hVW x y hxy)]
  rw [blk_mul V W V V _ _ (fun x y hxy => by
    rw [← inner_conj_symm, hVW y x (Ne.symm hxy), map_zero])]
  have hcoef : ∀ x, ((Real.sqrt (p x) : ℝ) : ℂ) * ((p x : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
      ((Real.sqrt (p x) : ℝ) : ℂ) * ⟪W x, V x⟫_ℂ =
      (((p x * ‖⟪V x, W x⟫_ℂ‖) ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← inner_conj_symm (W x) (V x)]
    have e : ⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ = ((‖⟪V x, W x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ((Real.sqrt (p x) : ℝ) : ℂ) * ((Real.sqrt (p x) : ℝ) : ℂ) = ((p x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
    calc ((Real.sqrt (p x) : ℝ) : ℂ) * ((p x : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
          ((Real.sqrt (p x) : ℝ) : ℂ) * conj ⟪V x, W x⟫_ℂ
        = (((Real.sqrt (p x) : ℝ) : ℂ) * ((Real.sqrt (p x) : ℝ) : ℂ)) * ((p x : ℝ) : ℂ) *
            (⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ) := by ring
      _ = (((p x * ‖⟪V x, W x⟫_ℂ‖) ^ 2 : ℝ) : ℂ) := by
        rw [e, e2]
        push_cast
        ring
  simp_rw [hcoef]
  rw [blk_sqrt V hV _ (fun x => sq_nonneg _)]
  simp_rw [Real.sqrt_sq (mul_nonneg (hp _) (norm_nonneg _))]
  exact trace_blk V (fun x => by rw [hV, if_pos rfl]) _

end general

/-- Lemma 5: Fourier vectors diagonalize circulant matrices. -/
lemma circ_fourier {q : ℕ} [NeZero q] (G : Matrix (ZMod q) (ZMod q) ℂ)
    (hG : IsCirculantMat G) (m : ZMod q) :
    G *ᵥ fourierFn q m = eigenList G m • fourierFn q m := by
  funext i
  simp only [Matrix.mulVec, dotProduct, fourierFn, eigenList, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Equiv.coe_addRight]
  rw [hG, add_sub_cancel_right, add_mul, rou_add]
  ring

open Polynomial in
lemma vn_pure {ι : Type} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    FuchsThesis.Holevo.vnEntropy (pureDM v) = 0 := by
  have hdot : (WithLp.ofLp v) ⬝ᵥ star (WithLp.ofLp v) = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [hv] at this
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simpa [dotProduct, mul_comm] using this
  have hpm : pureDM v = Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
    ext a b
    simp [pureDM, Matrix.vecMulVec_apply]
  have hH : (pureDM v).IsHermitian := by
    rw [hpm]
    exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hcp : (pureDM v).charpoly = X ^ Fintype.card ι - X ^ (Fintype.card ι - 1) := by
    rw [hpm, Matrix.charpoly_vecMulVec, hdot, one_smul]
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hH]
  apply Finset.sum_eq_zero
  intro i _
  have hroot : (pureDM v).charpoly.eval (hH.eigenvalues i : ℂ) = 0 := by
    rw [hH.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hcp] at hroot
  simp only [eval_sub, eval_pow, eval_X] at hroot
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h2 : ((hH.eigenvalues i : ℝ) : ℂ) ^ (Fintype.card ι - 1) *
      (((hH.eigenvalues i : ℝ) : ℂ) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hn]
    exact hroot
  rcases mul_eq_zero.mp h2 with h | h
  · have h0 : ((hH.eigenvalues i : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero h
    rw [Complex.ofReal_eq_zero] at h0
    rw [h0, Real.negMulLog_zero]
  · have h1 : ((hH.eigenvalues i : ℝ) : ℂ) = 1 := sub_eq_zero.mp h
    rw [Complex.ofReal_eq_one] at h1
    rw [h1, Real.negMulLog_one]

/-- Entropy of a Hermitian matrix from a factorisation of its characteristic polynomial. -/
lemma sum_negMulLog_roots {n : Type} [Fintype n] [DecidableEq n] (c : n → ℝ) (k : ℕ) :
    ((Polynomial.X ^ k * ∏ i, (Polynomial.X - Polynomial.C ((c i : ℝ) : ℂ))).roots.map
        (fun z : ℂ => Real.negMulLog z.re)).sum = ∑ i, Real.negMulLog (c i) := by
  have hne : (∏ i, (Polynomial.X - Polynomial.C ((c i : ℝ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hne),
    Polynomial.roots_X_pow, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton, Complex.zero_re,
    Real.negMulLog_zero, smul_zero, zero_add]
  rw [Finset.sum_eq_multiset_sum]
  congr 1
  rw [Multiset.bind_singleton, Multiset.map_map]
  rfl

lemma vn_avg {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) :
    FuchsThesis.Holevo.vnEntropy ((1 / (q : ℂ)) • ∑ u : ZMod q, pureChan ψ u) =
      ∑ m, Real.negMulLog (lam m / q) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set sq : ℂ := ((Real.sqrt q : ℝ) : ℂ) with hsq
  have hsq2 : sq * sq = q := sqrt_q_sq q
  have hsq0 : sq ≠ 0 := by
    intro h; rw [h, zero_mul] at hsq2; exact hq0 hsq2.symm
  have hsqc : conj sq = sq := Complex.conj_ofReal _
  set A : Matrix ι (ZMod q) ℂ := Matrix.of fun i u => ψ u i / sq with hA
  have hstar : ∀ x : ℂ, star (x / sq) = conj x / sq := by
    intro x
    rw [star_div₀]
    rw [show (star sq : ℂ) = conj sq from rfl, hsqc]
    rfl
  have hAA : (1 / (q : ℂ)) • ∑ u, pureChan ψ u = A * Aᴴ := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [hA, Matrix.of_apply, Matrix.conjTranspose_apply, pureChan, pureDM, hstar]
    rw [div_mul_div_comm, hsq2]
    ring
  have hAhA : Aᴴ * A = (1 / (q : ℂ)) • gram ψ := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [gram, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hA, Matrix.of_apply, Matrix.conjTranspose_apply, hstar]
    rw [div_mul_div_comm, hsq2]
    ring
  -- the Fourier matrix diagonalises `G/q`
  set F : Matrix (ZMod q) (ZMod q) ℂ := Matrix.of fun u m => fourierFn q m u with hF
  have hFF : Fᴴ * F = 1 := by
    ext m m'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := fourier_inner q m m'
    rw [PiLp.inner_apply] at this
    simp only [fourierVec, PiLp.toLp_apply, RCLike.inner_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [hF, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [mul_comm]
    rfl
  have hFF' : F * Fᴴ = 1 := mul_eq_one_comm.mp hFF
  set D : Matrix (ZMod q) (ZMod q) ℂ := Matrix.diagonal fun m => ((lam m / q : ℝ) : ℂ) with hD
  have hGF : ((1 / (q : ℂ)) • gram ψ) * F = F * D := by
    ext u m
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, hD, Matrix.mul_diagonal, smul_eq_mul]
    have h := congrFun (circ_fourier (gram ψ) hψ.2 m) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [hF, Matrix.of_apply]
    rw [h, ← hlam m]
    push_cast
    ring
  have hcp2 : (Aᴴ * A).charpoly =
      ∏ m, (Polynomial.X - Polynomial.C ((lam m / q : ℝ) : ℂ)) := by
    rw [hAhA]
    have e : (1 / (q : ℂ)) • gram ψ = F * (D * Fᴴ) := by
      calc (1 / (q : ℂ)) • gram ψ = ((1 / (q : ℂ)) • gram ψ) * (F * Fᴴ) := by
            rw [hFF', Matrix.mul_one]
        _ = F * D * Fᴴ := by rw [← Matrix.mul_assoc, hGF]
        _ = F * (D * Fᴴ) := by rw [Matrix.mul_assoc]
    rw [e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hFF, Matrix.mul_one, hD,
      Matrix.charpoly_diagonal]
  have hH : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  have key := Matrix.charpoly_mul_comm' A Aᴴ
  rw [hH.charpoly_eq, hcp2] at key
  have hs := congrArg (fun p => (p.roots.map (fun z : ℂ => Real.negMulLog z.re)).sum) key
  rw [sum_negMulLog_roots] at hs
  erw [sum_negMulLog_roots (fun i => hH.eigenvalues i) (Fintype.card (ZMod q))] at hs
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [hAA, dif_pos hH]
  exact hs

end L8

open L8 in
/-- arXiv:2601.21330v1, Lemma 8: `I(W) = H(μ)` and the channel fidelity from the Gram first row. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    holevo (pureChan ψ) = shannon (normEigen lam) ∧
    chanFid (pureChan ψ) =
      (1 / ((q : ℝ) - 1)) * ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖ := by
  constructor
  · unfold holevo
    rw [vn_avg ψ lam hψ hlam]
    have h0 : ∀ u, FuchsThesis.Holevo.vnEntropy (pureChan ψ u) = 0 :=
      fun u => vn_pure (ψ u) (hψ.1 u)
    simp only [h0, Finset.sum_const_zero, mul_zero, sub_zero]
    simp only [shannon, normEigen]
  · have hunit : ∀ u, ⟪ψ u, ψ u⟫_ℂ = 1 := by
      intro u
      rw [inner_self_eq_norm_sq_to_K, hψ.1 u]
      simp
    have hRF : ∀ u u', rootFid (pureChan ψ u) (pureChan ψ u') = ‖⟪ψ u, ψ u'⟫_ℂ‖ := by
      intro u u'
      have e : ∀ v : ZMod q, pureChan ψ v =
          ∑ _i : Unit, ((1 : ℝ) : ℂ) • kb (ψ v) (ψ v) := by
        intro v
        simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_smul]
        rfl
      rw [e, e, rootFid_blk (fun _ : Unit => ψ u) (fun _ : Unit => ψ u')]
      · simp
      · intro i j
        rw [hunit]
        simp
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      · intro _
        norm_num
    unfold chanFid
    simp_rw [hRF]
    have hcirc : ∀ u u', ⟪ψ u, ψ u'⟫_ℂ = gram ψ 0 (u' - u) := fun u u' => hψ.2 u u'
    simp_rw [hcirc]
    have hshift : ∀ u : ZMod q, ∑ u' ∈ univ.erase u, ‖gram ψ 0 (u' - u)‖ =
        ∑ k ∈ univ.erase 0, ‖gram ψ 0 k‖ := by
      intro u
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ u), Finset.sum_erase_eq_sub (Finset.mem_univ 0),
        sub_self]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    field_simp
