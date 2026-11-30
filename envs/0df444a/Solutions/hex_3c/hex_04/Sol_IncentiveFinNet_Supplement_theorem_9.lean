-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:48:51.506691+00:00
-- url     : https://prove2.me/submissions/ede2c6e9-c2dc-4d06-9bcb-ce4e15a05b3d

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Definitions.hex_e8.hex_e1.Def_IncentiveFinNet_Supplement_matK
import Definitions.hex_86.hex_ac.Def_IncentiveFinNet_Supplement_negotiate
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix IncentiveFinNet

theorem aux_gram {n : ℕ} (S : NetworkSetting n) (j : Fin n) :
    IsUnit (((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hinj : Function.Injective (S.Psi j).vecMul := by
    intro x y h
    funext a
    have key : ∀ z : {k // k ∈ S.J j} → ℝ, Matrix.vecMul z (S.Psi j) a.1 = z a := by
      intro z
      simp only [Matrix.vecMul, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        have : ¬ a.1 = b.1 := fun e => hb (Subtype.ext e).symm
        simp [this]
      · simp
    have h' : Matrix.vecMul x (S.Psi j) a.1 = Matrix.vecMul y (S.Psi j) a.1 := congrFun h a.1
    rwa [key, key] at h'
  have hpd : (S.Psi j * S.Sig j * (S.Psi j).transpose).PosDef := by
    have h := (S.Sig_posDef j).mul_mul_conjTranspose_same hinj
    have e : (S.Psi j).conjTranspose = (S.Psi j).transpose := Matrix.conjTranspose_eq_transpose_of_trivial _
    rwa [e] at h
  have : ((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).PosDef :=
    hpd.smul (by have := S.γ_pos j; positivity)
  exact this.isUnit

theorem aux_psi_mulVec {n : ℕ} (S : NetworkSetting n) (j : Fin n) (x : Fin n → ℝ) (a : {k // k ∈ S.J j}) :
    (S.Psi j).mulVec x a = x a.1 := by
  simp only [Matrix.mulVec, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem aux_psiT_zero {n : ℕ} (S : NetworkSetting n) (j : Fin n) (y : {k // k ∈ S.J j} → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (S.Psi j).transpose.mulVec y k = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have : ¬ k = a.1 := fun e => hk (e ▸ a.2)
  simp [this]

theorem aux_Qsupp {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (Q S j).mulVec v k = 0 := by
  unfold IncentiveFinNet.Q
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact aux_psiT_zero S j _ k hk

theorem aux_foc {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∈ S.J j) :
    2 * S.γ j * ((S.Sig j).mulVec ((Q S j).mulVec v)) k = v k := by
  set G := (2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose) with hG
  have hu := aux_gram S j
  rw [← hG] at hu
  have e : (S.Psi j).mulVec ((2 * S.γ j) • (S.Sig j).mulVec ((Q S j).mulVec v)) = (S.Psi j).mulVec v := by
    have : (2 * S.γ j) • (S.Psi j * S.Sig j * Q S j) = G * G⁻¹ * S.Psi j := by
      unfold IncentiveFinNet.Q
      rw [← hG, hG]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul] at this
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, this]
  have := congrFun e ⟨k, hk⟩
  rw [aux_psi_mulVec, aux_psi_mulVec] at this
  simpa using this

theorem aux_complete {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v w : Fin n → ℝ) (hw : ∀ k, k ∉ S.J j → w k = 0) :
    dotProduct w v - S.γ j * dotProduct w ((S.Sig j).mulVec w)
      = (dotProduct ((Q S j).mulVec v) v - S.γ j * dotProduct ((Q S j).mulVec v) ((S.Sig j).mulVec ((Q S j).mulVec v)))
        - S.γ j * dotProduct (w - (Q S j).mulVec v) ((S.Sig j).mulVec (w - (Q S j).mulVec v)) := by
  set s := (Q S j).mulVec v with hs
  set d := w - s with hd
  have hwd : w = s + d := by rw [hd]; abel
  have hdsupp : ∀ k, k ∉ S.J j → d k = 0 := by
    intro k hk
    rw [hd, Pi.sub_apply, hw k hk, hs, aux_Qsupp S j v k hk, sub_zero]
  have sym : (S.Sig j).transpose = S.Sig j := by
    have := (S.Sig_posDef j).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have cross : dotProduct s ((S.Sig j).mulVec d) = dotProduct d ((S.Sig j).mulVec s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym, dotProduct_comm]
  have dv : dotProduct d v = 2 * S.γ j * dotProduct d ((S.Sig j).mulVec s) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k ∈ S.J j
    · have := aux_foc S j v k hk
      rw [← hs] at this
      rw [← this]; ring
    · rw [hdsupp k hk]; ring
  rw [hwd]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [cross, dv]; ring

theorem aux_br {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (fun k => bestResponse S P k j) = (Q S j).mulVec (fun l => S.M l j - P l j) := by
  funext k
  rfl

theorem aux_main {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : (∀ k, k ∉ S.J j → bestResponse S P k j = 0) ∧ ∀ W' : Matrix (Fin n) (Fin n) ℝ, (∀ k, k ∉ S.J j → W' k j = 0) → S.utility j W' P ≤ S.utility j (bestResponse S P) P ∧ (S.utility j W' P = S.utility j (bestResponse S P) P → ∀ k, W' k j = bestResponse S P k j) := by
  refine ⟨fun k hk => ?_, fun W' hW' => ?_⟩
  · have : bestResponse S P k j = (Q S j).mulVec (fun l => S.M l j - P l j) k := congrFun (aux_br S P j) k
    rw [this]; exact aux_Qsupp S j _ k hk
  have U : ∀ X : Matrix (Fin n) (Fin n) ℝ, S.utility j X P = dotProduct (fun k => X k j) (fun l => S.M l j - P l j)
      - S.γ j * dotProduct (fun k => X k j) ((S.Sig j).mulVec (fun k => X k j)) := fun X => rfl
  have key := aux_complete S j (fun l => S.M l j - P l j) (fun k => W' k j) hW'
  rw [← aux_br S P j] at key
  rw [U, U]
  set d := (fun k => W' k j) - (fun k => bestResponse S P k j) with hd
  have nonneg : 0 ≤ dotProduct d ((S.Sig j).mulVec d) := by
    have := (S.Sig_posDef j).posSemidef.dotProduct_mulVec_nonneg d
    simpa using this
  have γp := S.γ_pos j
  refine ⟨?_, fun he k => ?_⟩
  · rw [key]
    have := mul_nonneg γp.le nonneg
    linarith
  · rw [key] at he
    have h0 : dotProduct d ((S.Sig j).mulVec d) = 0 := by
      have : S.γ j * dotProduct d ((S.Sig j).mulVec d) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left γp.ne'
    have : d = 0 := by
      by_contra hne
      have := (S.Sig_posDef j).dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith
    have := congrFun this k
    rw [hd, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
end

open Matrix
namespace IncentiveFinNet.Supplement

/-- **Theorem 9**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, A.8, pp.38–39: "Let `s_ij = 1`
if `{i, j}` is a permitted edge and `0` otherwise. Let `L, R ∈ ℝ^{n²×n²}` be diagonal matrices such
that `L_{(i−1)n+j,(i−1)n+j} = Q_{i;jj} + Q_{j;ii}` and `R_{(i−1)n+j,(i−1)n+j} = s_ij`, and `L†` be the
pseudoinverse of `L`. Let `Δ(t+1) = P(t + 1) − P(t)`, where `P(t)` is the price matrix at time step
`t` of pairwise negotiations. Then, `vec(Δ(t+1)) = R(I_{n²} − ηL†K) vec(Δ(t))`, where
`K = Σ_{r=1}^n (e_r e_rᵀ ⊗ Q_r + Q_r ⊗ e_r e_rᵀ)`."

Stated for every network setting, every real `η`, every skew-symmetric `P(0)` and every `t ≥ 1`;
`P(t)` is `negotiate S η P₀ t` (Algorithm 1 with the price of Proposition 4).

**Formalization Note** `vec` is `vecPair` (column stacking, pairs `(i, j)` for positions
`(i − 1)n + j`); `K`, `L†`, `R` are `matK`, `matLpinv`, `matR`. `Δ(t) = P(t) − P(t − 1)` is defined
only for `t ≥ 1`, hence `1 ≤ t`. -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (η : ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (hP₀ : P₀ᵀ = -P₀) (t : ℕ) (ht : 1 ≤ t) :
    vecPair (negotiate S η P₀ (t + 1) - negotiate S η P₀ t) =
      (matR S * (1 - η • (matLpinv S * matK S))) *ᵥ
        vecPair (negotiate S η P₀ t - negotiate S η P₀ (t - 1))  := by
  have br := aux_Qsupp S
  have Pa : ∀ s a b, negotiate S η P₀ s a b = -negotiate S η P₀ s b a := by
    intro s
    induction s with
    | zero =>
      intro a b
      have := congrFun (congrFun hP₀ b) a
      simpa [IncentiveFinNet.Supplement.negotiate, Matrix.transpose_apply] using this
    | succ s ih =>
      intro a b
      simp only [IncentiveFinNet.Supplement.negotiate, Matrix.add_apply, Matrix.smul_apply, IncentiveFinNet.Supplement.negotiatedPrice, Matrix.of_apply, smul_eq_mul]
      rw [ih a b, add_comm ((Q S b) a a)]
      ring
  have step : ∀ s a b, negotiate S η P₀ (s+1) a b - negotiate S η P₀ s a b
      = η * ((Q S b * (S.M - negotiate S η P₀ s)) a b - (Q S a * (S.M - negotiate S η P₀ s)) b a) / ((Q S a) b b + (Q S b) a a) := by
    intro s a b
    simp only [IncentiveFinNet.Supplement.negotiate, Matrix.add_apply, Matrix.smul_apply, IncentiveFinNet.Supplement.negotiatedPrice, Matrix.of_apply, smul_eq_mul]
    ring
  have zrow : ∀ (a b : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) (c : Fin n), b ∉ S.J a → (Q S a * X) b c = 0 := by
    intro a b X c hb
    have : (Q S a * X) b c = (Q S a).mulVec (fun l => X l c) b := rfl
    rw [this]; exact aux_Qsupp S a _ b hb
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set D : Matrix (Fin n) (Fin n) ℝ := negotiate S η P₀ (s+1) - negotiate S η P₀ s with hD
  have Da : ∀ a b, D a b = -D b a := by
    intro a b
    rw [hD, Matrix.sub_apply, Matrix.sub_apply, Pa (s+1) a b, Pa s a b]; ring
  have Kx : ∀ a b : Fin n, (matK S).mulVec (vecPair D) (a, b) = (Q S a * D) b a - (Q S b * D) a b := by
    intro a b
    unfold IncentiveFinNet.Supplement.matK
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp only [Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
    have t1 : ∀ r : Fin n, (Matrix.kroneckerMap (· * ·) (vecMulVec (Pi.single r 1) (Pi.single r 1)) (Q S r)).mulVec (vecPair D) (a,b)
        = if r = a then (Q S a * D) b a else 0 := by
      intro r
      have e : (Matrix.kroneckerMap (· * ·) (vecMulVec (Pi.single r 1) (Pi.single r 1)) (Q S r)).mulVec (vecPair D) (a,b)
          = (Pi.single r (1:ℝ) : Fin n → ℝ) a * ∑ d, Q S r b d * D d r := by
        show ∑ p : Fin n × Fin n, ((Pi.single r (1:ℝ) : Fin n → ℝ) a * (Pi.single r (1:ℝ) : Fin n → ℝ) p.1) * Q S r b p.2 * D p.2 p.1 = _
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          simp only [Pi.single_eq_same]; ring
        · intro c _ hc
          refine Finset.sum_eq_zero (fun d _ => ?_)
          simp only [Pi.single_eq_of_ne hc, mul_zero, zero_mul]
        · simp
      rw [e]
      by_cases h : r = a
      · rw [if_pos h, h, Pi.single_eq_same, one_mul, Matrix.mul_apply]
      · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), zero_mul]
    have t2 : ∀ r : Fin n, (Matrix.kroneckerMap (· * ·) (Q S r) (vecMulVec (Pi.single r 1) (Pi.single r 1))).mulVec (vecPair D) (a,b)
        = if r = b then -(Q S b * D) a b else 0 := by
      intro r
      have e : (Matrix.kroneckerMap (· * ·) (Q S r) (vecMulVec (Pi.single r 1) (Pi.single r 1))).mulVec (vecPair D) (a,b)
          = (Pi.single r (1:ℝ) : Fin n → ℝ) b * ∑ c, Q S r a c * D r c := by
        show ∑ p : Fin n × Fin n, (Q S r a p.1 * ((Pi.single r (1:ℝ) : Fin n → ℝ) b * (Pi.single r (1:ℝ) : Fin n → ℝ) p.2)) * D p.2 p.1 = _
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_eq_single r]
        · simp only [Pi.single_eq_same]; ring
        · intro d _ hd
          simp only [Pi.single_eq_of_ne hd, mul_zero, zero_mul]
        · simp
      rw [e]
      by_cases h : r = b
      · rw [if_pos h, h, Pi.single_eq_same, one_mul, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Da b c]; ring
      · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), zero_mul]
    rw [Finset.sum_congr rfl (fun r _ => t1 r), Finset.sum_congr rfl (fun r _ => t2 r), Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  funext p
  obtain ⟨a, b⟩ := p
  have rhs : ((matR S * (1 - η • (matLpinv S * matK S))) *ᵥ vecPair D) (a,b)
      = (if b ∈ S.J a then 1 else 0) * (D b a - η * (((Q S a) b b + (Q S b) a a)⁻¹ * ((Q S a * D) b a - (Q S b * D) a b))) := by
    rw [← Matrix.mulVec_mulVec]
    unfold IncentiveFinNet.Supplement.matR
    rw [Matrix.mulVec_diagonal, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    unfold IncentiveFinNet.Supplement.matLpinv
    rw [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Kx]
    rfl
  rw [rhs]
  show negotiate S η P₀ (s+1+1) b a - negotiate S η P₀ (s+1) b a = _
  rw [step (s+1) b a]
  split_ifs with hb
  · rw [one_mul]
    have e1 : D b a = η * ((Q S a * (S.M - negotiate S η P₀ s)) b a - (Q S b * (S.M - negotiate S η P₀ s)) a b) / ((Q S b) a a + (Q S a) b b) := by
      rw [hD, Matrix.sub_apply]; exact step s b a
    have e2 : S.M - negotiate S η P₀ (s+1) = (S.M - negotiate S η P₀ s) - D := by
      rw [hD]; abel
    rw [e2]
    simp only [Matrix.mul_sub, Matrix.sub_apply] at e1 ⊢
    rw [add_comm ((Q S a) b b) ((Q S b) a a)]
    linear_combination -e1
  · have ha : a ∉ S.J b := fun h => hb ((S.J_symm a b).2 h)
    rw [zero_mul, zrow a b _ _ hb, zrow b a _ _ ha, sub_self, mul_zero, zero_div]


end IncentiveFinNet.Supplement

