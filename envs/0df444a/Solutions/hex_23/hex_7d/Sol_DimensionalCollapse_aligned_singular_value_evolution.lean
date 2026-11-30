-- Prove2me | solution 1 for DimensionalCollapse.aligned_singular_value_evolution
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:10:51.694128+00:00
-- url     : https://prove2.me/submissions/38852573-d239-4db3-b436-8d37c099594f

import Mathlib
import Definitions.hex_a4.hex_83.Def_DimensionalCollapse_Basic

open Matrix Filter Topology

namespace DimensionalCollapse

theorem _root_.solution {N d : ℕ} (x x' : Fin N → Fin d → ℝ)
    (W1 W2 U1 V1 U2 V2 : ℝ → Matrix (Fin d) (Fin d) ℝ) (sig1 sig2 : ℝ → Fin d → ℝ) (t : ℝ)
    (hflow : IsTwoLayerFlowAt x x' W1 W2 t)
    (hsvd1 : IsDiffSVDAt W1 U1 V1 sig1 t) (hsvd2 : IsDiffSVDAt W2 U2 V2 sig2 t)
    (halign : V2 t = U1 t) :
    ∀ k,
      deriv (fun s => sig1 s k) t = sig1 t k * sig2 t k ^ 2 *
        (∑ a, ∑ b, V1 t a k * Xmat x x' (W2 t * W1 t) a b * V1 t b k) ∧
      deriv (fun s => sig2 s k) t = sig2 t k * sig1 t k ^ 2 *
        (∑ a, ∑ b, V1 t a k * Xmat x x' (W2 t * W1 t) a b * V1 t b k) := by
  classical
  let X := Xmat x x' (W2 t * W1 t)
  have tri (U M V : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (Uᵀ * (M * V)) i j = ∑ a, ∑ b, U a i * M a b * V b j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  have u₁ : (U1 t)ᵀ * U1 t = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp hsvd1.1.self_of_nhds.1
  have u₂ : (U2 t)ᵀ * U2 t = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp hsvd2.1.self_of_nhds.1
  have prod : W2 t * W1 t = U2 t * (diagonal (sig2 t) * (diagonal (sig1 t) * (V1 t)ᵀ)) := by
    rw [hsvd2.1.self_of_nhds.2.2.2, hsvd1.1.self_of_nhds.2.2.2, halign]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U1 t)ᵀ (U1 t), u₁, Matrix.one_mul]
  have contraction (k : Fin d) :
      (∑ a, ∑ b, U2 t a k * ((W2 t * W1 t) * X) a b * V1 t b k) =
        sig2 t k * (sig1 t k * (∑ a, ∑ b, V1 t a k * X a b * V1 t b k)) := by
    rw [← tri, ← tri, prod]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U2 t)ᵀ (U2 t), u₂, Matrix.one_mul,
      Matrix.diagonal_mul]
  have overlap (j k : Fin d) :
      (∑ a, V2 t a j * U1 t a k) = if j = k then 1 else 0 := by
    simpa [halign, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun u₁ j) k
  have dynamics :
    (∀ k, deriv (fun s => sig1 s k) t =
      -∑ k', (∑ a, V2 t a k' * U1 t a k) * sig2 t k' *
        (∑ a, ∑ b, U2 t a k' * Gmat x x' (W2 t * W1 t) a b * V1 t b k)) ∧
    (∀ k, deriv (fun s => sig2 s k) t =
      -∑ k', (∑ a, U1 t a k' * V2 t a k) * sig1 t k' *
        (∑ a, ∑ b, U2 t a k * Gmat x x' (W2 t * W1 t) a b * V1 t b k')) := by
    classical
    have lw_partition_pos {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) : 0 < partitionZ z z' i := by
      unfold partitionZ; positivity

    have lw_diff (N d : ℕ) :
        Differentiable ℝ (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) => infoNCE p.1 p.2) := by
      intro p
      unfold infoNCE
      apply DifferentiableAt.neg
      apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.log
      · unfold partitionZ sqNorm
        fun_prop (disch := positivity)
      · exact (div_pos (Real.exp_pos _) (lw_partition_pos _ _ i)).ne'

    have lw_dir (N d : ℕ) (p v : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) :
        deriv (fun s : ℝ => infoNCE (p + s • v).1 (p + s • v).2) 0 =
          fderiv ℝ (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) => infoNCE p.1 p.2) p v := by
      have hg : HasDerivAt (fun s : ℝ => p + s • v) ((1 : ℝ) • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h := ((lw_diff N d) (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
      simp only [zero_smul, add_zero, one_smul] at h
      exact h.deriv

    have lw_upd {N d : ℕ} (z : Fin N → Fin d → ℝ) (i : Fin N) (c : Fin d) (s : ℝ) :
        Function.update z i (z i + s • Pi.single c 1) =
          z + s • (Pi.single i (Pi.single c (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ) := by
      funext j; by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h, h]

    have lw_gradZ {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) (c : Fin d) :
        gradZ z z' i c = fderiv ℝ (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) => infoNCE p.1 p.2)
          (z, z') ((Pi.single i (Pi.single c (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ), 0) := by
      rw [← lw_dir]; unfold gradZ; simp_rw [lw_upd]; simp

    have lw_gradZ' {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) (c : Fin d) :
        gradZ' z z' i c = fderiv ℝ (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) => infoNCE p.1 p.2)
          (z, z') (0, (Pi.single i (Pi.single c (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ)) := by
      rw [← lw_dir]; unfold gradZ'; simp_rw [lw_upd]; simp

    have lw_embed {N n d : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (x : Fin N → Fin n → ℝ) (a : Fin d) (b : Fin n)
        (s : ℝ) : embed (W + s • Matrix.single a b 1) x =
          embed W x + s • ∑ i, x i b • (Pi.single i (Pi.single a (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ) := by
      funext i c
      simp [embed, Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct,
        Matrix.single_apply]
      simp_rw [add_mul, Finset.sum_add_distrib, add_right_inj]
      by_cases h : c = a
      · subst h; simp [Finset.sum_ite_eq', ite_mul]
      · have : a ≠ c := Ne.symm h
        simp [this, h]

    have lw_gen {N n d : ℕ} (x x' : Fin N → Fin n → ℝ) (W D : Matrix (Fin d) (Fin n) ℝ) :
        deriv (fun s : ℝ => infoNCE (embed (W + s • D) x) (embed (W + s • D) x')) 0 =
          ∑ i, ∑ c, (gradZ (embed W x) (embed W x') i c * (D *ᵥ x i) c +
            gradZ' (embed W x) (embed W x') i c * (D *ᵥ x' i) c) := by
      have he : ∀ (y : Fin N → Fin n → ℝ) (s : ℝ), embed (W + s • D) y = embed W y + s • (fun i => D *ᵥ y i) := by
        intro y s; funext i; simp [embed, add_mulVec, smul_mulVec]
      simp_rw [he]
      have := lw_dir N d (embed W x, embed W x') ((fun i => D *ᵥ x i), (fun i => D *ᵥ x' i))
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at this
      rw [this]
      have hv : ((fun i => D *ᵥ x i), (fun i => D *ᵥ x' i)) =
          ∑ i, ∑ c, ((D *ᵥ x i) c • ((Pi.single i (Pi.single c (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ), (0 : Fin N → Fin d → ℝ)) +
            (D *ᵥ x' i) c • ((0 : Fin N → Fin d → ℝ), (Pi.single i (Pi.single c (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ))) := by
        refine Prod.ext ?_ ?_
        · funext j c'; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, ite_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
        · funext j c'; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ite_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_add, map_smul, map_smul, lw_gradZ, lw_gradZ', smul_eq_mul, smul_eq_mul]
      ring

    have two_layer_weight_flow {N d : ℕ} (x x' : Fin N → Fin d → ℝ)
        (W1 W2 : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (hflow : IsTwoLayerFlowAt x x' W1 W2 t) :
        (∀ a b, HasDerivAt (fun s => W1 s a b) (-((W2 t)ᵀ * Gmat x x' (W2 t * W1 t)) a b) t) ∧
        (∀ a b, HasDerivAt (fun s => W2 s a b) (-(Gmat x x' (W2 t * W1 t) * (W1 t)ᵀ) a b) t) := by
      obtain ⟨h1, h2⟩ := hflow
      constructor
      · intro a b
        convert h1 a b using 3
        unfold matGrad twoLayerLoss
        simp only [Matrix.of_apply, mul_add, Matrix.mul_smul]
        rw [lw_gen]
        simp only [Gmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Matrix.single_apply]
        simp [Finset.sum_add_distrib, ite_and]
        simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · intro a b
        convert h2 a b using 3
        unfold matGrad twoLayerLoss
        simp only [Matrix.of_apply, add_mul, Matrix.smul_mul]
        rw [lw_gen]
        simp only [Gmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Matrix.single_apply]
        simp [Finset.sum_add_distrib, ite_and]
        simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have sv_orth {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
        Aᵀ * A = 1 := by
      have := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 h
      exact this

    have sv_facts {d : ℕ} (W U V : Matrix (Fin d) (Fin d) ℝ) (sg : Fin d → ℝ)
        (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hW : W = U * Matrix.diagonal sg * Vᵀ) (k : Fin d) :
        sg k = ∑ a, ∑ b, U a k * W a b * V b k ∧
        (∀ a, ∑ b, W a b * V b k = U a k * sg k) ∧
        (∀ b, ∑ a, U a k * W a b = sg k * V b k) ∧
        ∑ a, U a k ^ 2 = 1 ∧ ∑ b, V b k ^ 2 = 1 := by
      have h1 : Uᵀ * W * V = Matrix.diagonal sg := by
        rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hV,
          Matrix.mul_one]
      have h2 : W * V = U * Matrix.diagonal sg := by
        rw [hW, Matrix.mul_assoc, hV, Matrix.mul_one]
      have h3 : Uᵀ * W = Matrix.diagonal sg * Vᵀ := by
        rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have := congrFun (congrFun h1 k) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at this
        rw [← this, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
      · intro a
        have := congrFun (congrFun h2 a) k
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        exact this
      · intro b
        have := congrFun (congrFun h3 k) b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        exact this
      · have := congrFun (congrFun hU k) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
        rw [← this]; apply Finset.sum_congr rfl; intro a _; ring
      · have := congrFun (congrFun hV k) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
        rw [← this]; apply Finset.sum_congr rfl; intro a _; ring

    have singular_value_derivative {d : ℕ} (W U V : ℝ → Matrix (Fin d) (Fin d) ℝ)
        (sig : ℝ → Fin d → ℝ) (t : ℝ) (hsvd : IsDiffSVDAt W U V sig t) :
        ∀ k, deriv (fun s => sig s k) t =
          ∑ a, ∑ b, U t a k * deriv (fun s => W s a b) t * V t b k := by
      obtain ⟨hev, hUd, hVd, hsd⟩ := hsvd
      intro k
      have hfacts : ∀ᶠ s in 𝓝 t, _ := hev.mono (fun s hs =>
        sv_facts (W s) (U s) (V s) (sig s) (sv_orth _ hs.1) (sv_orth _ hs.2.1) hs.2.2.2 k)
      have ht := hfacts.self_of_nhds
      -- W differentiable
      have hWd : ∀ a b, DifferentiableAt ℝ (fun s => W s a b) t := by
        intro a b
        have heq : (fun s => ∑ c, U s a c * sig s c * V s b c) =ᶠ[𝓝 t] fun s => W s a b := by
          filter_upwards [hev] with s hs
          rw [hs.2.2.2]
          simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm
        exact DifferentiableAt.fun_sum (fun c _ => ((hUd a c).mul (hsd c)).mul (hVd b c))
      -- sig k = F eventually
      have hF : (fun s => sig s k) =ᶠ[𝓝 t] fun s => ∑ a, ∑ b, U s a k * W s a b * V s b k :=
        hfacts.mono (fun s hs => hs.1)
      rw [hF.deriv_eq]
      have hFd : HasDerivAt (fun s => ∑ a, ∑ b, U s a k * W s a b * V s b k)
          (∑ a, ∑ b, ((deriv (fun s => U s a k) t * W t a b + U t a k * deriv (fun s => W s a b) t)
            * V t b k + U t a k * W t a b * deriv (fun s => V s b k) t)) t := by
        apply HasDerivAt.fun_sum; intro a _
        apply HasDerivAt.fun_sum; intro b _
        exact (((hUd a k).hasDerivAt.mul (hWd a b).hasDerivAt).mul (hVd b k).hasDerivAt)
      rw [hFd.deriv]
      -- orthogonality derivatives
      have hU0 : ∑ a, U t a k * deriv (fun s => U s a k) t = 0 := by
        have hc : (fun s => ∑ a, U s a k ^ 2) =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
          hfacts.mono (fun s hs => hs.2.2.2.1)
        have hd : HasDerivAt (fun s => ∑ a, U s a k ^ 2)
            (∑ a, (2:ℕ) * U t a k ^ (2 - 1) * deriv (fun s => U s a k) t) t :=
          HasDerivAt.fun_sum (fun a _ => (hUd a k).hasDerivAt.pow 2)
        have h0 := hd.deriv
        rw [hc.deriv_eq, deriv_const] at h0
        have : ∑ a, (2:ℕ) * U t a k ^ (2 - 1) * deriv (fun s => U s a k) t =
            2 * ∑ a, U t a k * deriv (fun s => U s a k) t := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; push_cast; ring
        linarith
      have hV0 : ∑ b, V t b k * deriv (fun s => V s b k) t = 0 := by
        have hc : (fun s => ∑ b, V s b k ^ 2) =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
          hfacts.mono (fun s hs => hs.2.2.2.2)
        have hd : HasDerivAt (fun s => ∑ b, V s b k ^ 2)
            (∑ b, (2:ℕ) * V t b k ^ (2 - 1) * deriv (fun s => V s b k) t) t :=
          HasDerivAt.fun_sum (fun b _ => (hVd b k).hasDerivAt.pow 2)
        have h0 := hd.deriv
        rw [hc.deriv_eq, deriv_const] at h0
        have : ∑ b, (2:ℕ) * V t b k ^ (2 - 1) * deriv (fun s => V s b k) t =
            2 * ∑ b, V t b k * deriv (fun s => V s b k) t := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; push_cast; ring
        linarith
      obtain ⟨_, hWV, hUW, _, _⟩ := ht
      have e1 : ∑ a, ∑ b, deriv (fun s => U s a k) t * W t a b * V t b k = 0 := by
        have : ∀ a, ∑ b, deriv (fun s => U s a k) t * W t a b * V t b k =
            sig t k * (U t a k * deriv (fun s => U s a k) t) := by
          intro a
          have := hWV a
          calc ∑ b, deriv (fun s => U s a k) t * W t a b * V t b k
              = deriv (fun s => U s a k) t * ∑ b, W t a b * V t b k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
            _ = _ := by rw [this]; ring
        rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.mul_sum, hU0, mul_zero]
      have e2 : ∑ a, ∑ b, U t a k * W t a b * deriv (fun s => V s b k) t = 0 := by
        rw [Finset.sum_comm]
        have : ∀ b, ∑ a, U t a k * W t a b * deriv (fun s => V s b k) t =
            sig t k * (V t b k * deriv (fun s => V s b k) t) := by
          intro b
          have := hUW b
          calc ∑ a, U t a k * W t a b * deriv (fun s => V s b k) t
              = (∑ a, U t a k * W t a b) * deriv (fun s => V s b k) t := by
                rw [Finset.sum_mul]
            _ = _ := by rw [this]; ring
        rw [Finset.sum_congr rfl (fun b _ => this b), ← Finset.mul_sum, hV0, mul_zero]
      have e3 : ∀ a b, ((deriv (fun s => U s a k) t * W t a b + U t a k * deriv (fun s => W s a b) t)
            * V t b k + U t a k * W t a b * deriv (fun s => V s b k) t) =
          deriv (fun s => U s a k) t * W t a b * V t b k +
            U t a k * deriv (fun s => W s a b) t * V t b k +
            U t a k * W t a b * deriv (fun s => V s b k) t := by intros; ring
      simp only [e3, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
    let G := Gmat x x' (W2 t * W1 t)
    have tri (U M V : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
        (Uᵀ * (M * V)) i j = ∑ a, ∑ b, U a i * M a b * V b j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
    obtain ⟨f₁,f₂⟩ := two_layer_weight_flow x x' W1 W2 t hflow
    have w₁ := hsvd1.1.self_of_nhds.2.2.2
    have w₂ := hsvd2.1.self_of_nhds.2.2.2
    constructor
    · intro k
      rw [singular_value_derivative _ _ _ _ _ hsvd1 k]
      simp_rw [(f₁ _ _).deriv, mul_neg, neg_mul, Finset.sum_neg_distrib]
      apply congrArg Neg.neg
      change (∑ a, ∑ b, U1 t a k * ((W2 t)ᵀ * G) a b * V1 t b k) = _
      rw [← tri]
      have eqn : (U1 t)ᵀ * (((W2 t)ᵀ * G) * V1 t) =
          (((U1 t)ᵀ * V2 t) * diagonal (sig2 t)) * ((U2 t)ᵀ * (G * V1 t)) := by
        rw [w₂]
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [eqn, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, tri]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp only [mul_comm (U1 t _ _) (V2 t _ _)]
      rfl
    · intro k
      rw [singular_value_derivative _ _ _ _ _ hsvd2 k]
      simp_rw [(f₂ _ _).deriv, mul_neg, neg_mul, Finset.sum_neg_distrib]
      apply congrArg Neg.neg
      change (∑ a, ∑ b, U2 t a k * (G * (W1 t)ᵀ) a b * V2 t b k) = _
      rw [← tri]
      have eqn : (U2 t)ᵀ * ((G * (W1 t)ᵀ) * V2 t) =
          (((U2 t)ᵀ * (G * V1 t)) * diagonal (sig1 t)) * ((U1 t)ᵀ * V2 t) := by
        rw [w₁]
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [eqn, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, tri]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring

  have alignedFlow (G : Matrix (Fin d) (Fin d) ℝ)
      (hG : Gmat x x' (W2 t * W1 t) = G) (hg : G = -((W2 t * W1 t) * X)) :
      ∀ k, deriv (fun s => sig1 s k) t = sig1 t k * sig2 t k ^ 2 *
          (∑ a, ∑ b, V1 t a k * X a b * V1 t b k) ∧
        deriv (fun s => sig2 s k) t = sig2 t k * sig1 t k ^ 2 *
          (∑ a, ∑ b, V1 t a k * X a b * V1 t b k) := by
    intro k
    have ov (j : Fin d) : (∑ a, U1 t a j * V2 t a k) = if j = k then 1 else 0 := by
      simpa only [halign] using overlap j k
    constructor
    · rw [dynamics.1 k]
      simp only [overlap, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, hG, hg, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg, contraction]
      ring
    · rw [dynamics.2 k]
      simp only [ov, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, hG, hg, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg, contraction]
      ring
  apply alignedFlow _ rfl
  have info :
    (∀ (z z' : Fin N → Fin d → ℝ) (i : Fin N),
      gradZ z z' i = (∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z j - z' i)) +
        ∑ j ∈ Finset.univ.erase i, alpha z z' j i • (z j - z i)) ∧
    (∀ (z z' : Fin N → Fin d → ℝ) (i : Fin N),
      gradZ' z z' i = ∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z' i - z i)) ∧
    (∀ (x x' : Fin N → Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ),
      Gmat x x' W = -(W * Xmat x x' W)) := by
    classical
    have row (i : Fin N) (p : ℝ → ℝ) (q : Fin N → ℝ → ℝ) (P : ℝ) (Q : Fin N → ℝ)
        (hp : HasDerivAt p P 0) (hq : ∀ j, HasDerivAt (q j) (Q j) 0) :
        let Z := fun s => (∑ j ∈ Finset.univ.erase i, Real.exp (q j s)) + Real.exp (p s)
        HasDerivAt (fun s => -Real.log (Real.exp (p s) / Z s))
          (∑ j ∈ Finset.univ.erase i, Real.exp (q j 0) / Z 0 * (Q j - P)) 0 := by
      intro Z
      have hz (s : ℝ) : 0 < Z s := by dsimp [Z]; positivity
      have he : (fun s => -Real.log (Real.exp (p s) / Z s)) = fun s => Real.log (Z s) - p s := by
        funext s
        rw [Real.log_div (Real.exp_ne_zero _) (hz s).ne', Real.log_exp]
        ring
      rw [he]
      have hZ := (HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j _ => (hq j).exp).add hp.exp
      apply ((hZ.log (hz 0).ne').sub hp).congr_deriv
      change ((∑ j ∈ Finset.univ.erase i, Real.exp (q j 0) * Q j) + Real.exp (p 0) * P) / Z 0 - P = _
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp [ne_of_gt (hz 0)]
      dsimp [Z]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, add_mul, mul_add]
      ring_nf
      rw [Finset.mul_sum]
    have score (a b : Fin d → ℝ) :
        HasDerivAt (fun s : ℝ => -sqNorm (a + s • b) / 2)
          (-(∑ c, a c * b c)) 0 := by
      have h (c : Fin d) := (((hasDerivAt_id (0:ℝ)).mul_const (b c)).const_add (a c)).pow 2
      have H := ((HasDerivAt.fun_sum (u := Finset.univ) fun c _ => h c).neg).div_const 2
      apply H.congr_deriv
      simp only [id_eq, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
      rw [neg_div, neg_inj, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have directional (z z' v v' : Fin N → Fin d → ℝ) :
        HasDerivAt (fun s : ℝ => infoNCE (z + s • v) (z' + s • v'))
          (∑ i, ∑ j ∈ Finset.univ.erase i, alpha z z' i j *
            ((∑ c, (z i c - z' i c) * (v i c - v' i c)) -
             ∑ c, (z i c - z j c) * (v i c - v j c))) 0 := by
      have sc (a b u w : Fin d → ℝ) :
          HasDerivAt (fun s : ℝ => -sqNorm ((a + s • u) - (b + s • w)) / 2)
            (-(∑ c, (a c - b c) * (u c - w c))) 0 := by
        convert score (a-b) (u-w) using 1
        funext s
        rw [smul_sub]
        congr 2 <;> abel
        rfl
      unfold infoNCE
      simp_rw [← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum
      intro i _
      have H := row i _ _ _ _ (sc (z i) (z' i) (v i) (v' i))
        (fun j => sc (z i) (z j) (v i) (v j))
      apply H.congr_deriv
      apply Finset.sum_congr rfl
      intro j hj
      simp [alpha, Finset.ne_of_mem_erase hj, partitionZ, sub_neg_eq_add, add_comm]
      exact Or.inl (by ring)
    have gz (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
        gradZ z z' i = (∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z j - z' i)) +
          ∑ j ∈ Finset.univ.erase i, alpha z z' j i • (z j - z i) := by
      funext c
      let v : Fin N → Fin d → ℝ := Pi.single i (Pi.single c 1)
      have H := (directional z z' v 0).deriv
      unfold gradZ
      have e (s : ℝ) : Function.update z i (z i + s • Pi.single c 1) = z + s • v := by
        funext j
        by_cases h : j = i <;> simp [v, h, Function.update_of_ne]
      simp_rw [e]
      simp only [smul_zero, add_zero] at H
      rw [H]

      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.ne_of_mem_erase hj
        simp [v, Pi.single_apply, h, mul_ite, sub_ite]
      · apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.ne_of_mem_erase hj
        rw [Finset.sum_eq_single i]
        · simp [v, Pi.single_apply, h, mul_ite, sub_ite]
        · intro l hl hli
          simp [v, Pi.single_apply, h, hli]
        · simp [Finset.mem_erase, h.symm]
    have gzp (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
        gradZ' z z' i = ∑ j ∈ Finset.univ.erase i, alpha z z' i j • (z' i - z i) := by
        funext c
        let v : Fin N → Fin d → ℝ := Pi.single i (Pi.single c 1)
        have H := (directional z z' 0 v).deriv
        unfold gradZ'
        have e (s : ℝ) : Function.update z' i (z' i + s • Pi.single c 1) = z' + s • v := by
          funext j
          by_cases h : j = i <;> simp [v, h, Function.update_of_ne]
        simp_rw [e]
        simp only [smul_zero, add_zero] at H
        rw [H]
        simp [v, Pi.single_apply, Finset.sum_apply, ite_apply, mul_ite, sub_ite, ite_sub]
    have xd_Z_pos {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) : 0 < partitionZ z z' i := by
      unfold partitionZ
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ.erase i) =>
        (Real.exp_pos (-sqNorm (z i - z j) / 2)).le)
      have := Real.exp_pos (-sqNorm (z i - z' i) / 2)
      linarith

    have xd_row {N d : ℕ} (z z' : Fin N → Fin d → ℝ) (i : Fin N) :
        ∑ j ∈ Finset.univ.erase i, alpha z z' i j = 1 - alpha z z' i i := by
      have hZ := xd_Z_pos z z' i
      have e : ∀ j ∈ Finset.univ.erase i, alpha z z' i j =
          Real.exp (-sqNorm (z i - z j) / 2) / partitionZ z z' i := by
        intro j hj
        unfold alpha; rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [Finset.sum_congr rfl e, ← Finset.sum_div]
      unfold alpha; rw [if_pos rfl]
      field_simp
      unfold partitionZ; ring

    refine ⟨gz, gzp, ?_⟩
    intro x x' W
    let A := alpha (embed W x) (embed W x')
    let P (i : Fin N) := (∑ j ∈ Finset.univ.erase i, A i j • (x j - x' i)) +
          ∑ j ∈ Finset.univ.erase i, A j i • (x j - x i)
    let Q (i : Fin N) := (1 - A i i) • (x' i - x i)
    have gp (i : Fin N) : W.mulVecLin (P i) = gradZ (embed W x) (embed W x') i := by
      rw [gz]
      simp only [P, map_add, map_sum, map_smul, map_sub, A, embed, Matrix.mulVecLin_apply]
    have gq (i : Fin N) : W.mulVecLin (Q i) = gradZ' (embed W x) (embed W x') i := by
      rw [gzp, ← Finset.sum_smul, xd_row]
      simp only [Q, map_smul, map_sub, A, embed, Matrix.mulVecLin_apply]
    ext a b
    let col := ∑ i, (x i b • P i + x' i b • Q i)
    have hx : (fun l => Xmat x x' W l b) = -col := by
      funext l
      change (∑ i, _) - (∑ i, _) = -((∑ i, (x i b • P i + x' i b • Q i)) l)
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have negP : -(P i l) =
          (∑ j ∈ Finset.univ.erase i, A i j * (x' i l - x j l)) +
          ∑ j ∈ Finset.univ.erase i, A j i * (x i l - x j l) := by
        simp only [P, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          neg_add, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
      change _ * x i b - (1 - A i i) * (x' i l - x i l) * x' i b =
        -(x i b * P i l + x' i b * Q i l)
      rw [← negP]
      change _ = -(x i b * P i l + x' i b * ((1 - A i i) * (x' i l - x i l)))
      ring
    change _ = -(W.mulVecLin (fun l => Xmat x x' W l b) a)
    rw [hx, map_neg, Pi.neg_apply, neg_neg]
    simp only [col, map_sum, map_add, map_smul, gp, gq, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Gmat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact info.2.2 x x' _

end DimensionalCollapse
