-- Prove2me | solution 1 for EquivalencePrinciple.local_minkowski_first_order
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T22:50:06.69178+00:00
-- url     : https://prove2.me/submissions/b9905588-4b84-44ca-be58-cdcf6640d395

import Mathlib
import Definitions.hex_ed.hex_6e.Def_EquivalencePrinciple
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix EquivalencePrinciple
open scoped Topology BigOperators

namespace T32

/-! ## Part A: the Christoffel identity -/

/-- The first derivative of a metric component is symmetric in its indices. -/
lemma fderiv_g_swap (S : Spacetime) (p : Sp) (i j : Fin 4) :
    fderiv ℝ (fun q => S.g q i j) p = fderiv ℝ (fun q => S.g q j i) p := by
  rw [funext fun q => S.hsymm q i j]

/-- The Christoffel symbols are symmetric in their lower pair. -/
lemma christoffel_swap (S : Spacetime) (p : Sp) (k i j : Fin 4) :
    Christoffel S p k i j = Christoffel S p k j i := by
  simp only [Christoffel]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_g_swap S p i j]
  ring

/-- The metric component matrix at a point. -/
noncomputable def gMat (S : Spacetime) (p : Sp) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => S.g p i j

/-- The carried inverse is also a right inverse. -/
lemma gMat_mul_ginv (S : Spacetime) (p : Sp) : gMat S p * S.ginv p = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mpr (S.hinv p)

/-- `g⁻¹` is a left inverse of `g`, entrywise, with the summation index on
the first index of `g`. -/
lemma sum_ginv_mul_g (S : Spacetime) (p : Sp) (l j : Fin 4) :
    ∑ a, S.ginv p a l * S.g p a j = if l = j then 1 else 0 := by
  have h := congr_fun (congr_fun (gMat_mul_ginv S p) j) l
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, gMat] at h
  have h2 : ∑ a, S.ginv p a l * S.g p a j = ∑ a, S.g p j a * S.ginv p a l :=
    Finset.sum_congr rfl fun a _ => by rw [S.hsymm p a j, mul_comm]
  rw [h2, h]
  by_cases hlj : l = j
  · simp [hlj]
  · simp [hlj, Ne.symm hlj]

/-- The Christoffel symbols contract with the metric to half the derivative
of the metric, in the pairing that occurs in the normal-coordinate expansion:
this is the cancellation `Γg + gΓ = ∂g` seen one slot at a time. -/
lemma christoffel_mul_g (S : Spacetime) (p : Sp) (i v j : Fin 4) :
    ∑ a, Christoffel S p a i v * S.g p a j =
      (1 / 2) * (fderiv ℝ (fun q => S.g q v j) p (stdBasis i) +
        fderiv ℝ (fun q => S.g q i j) p (stdBasis v) -
        fderiv ℝ (fun q => S.g q i v) p (stdBasis j)) := by
  set X : Fin 4 → ℝ := fun l =>
    fderiv ℝ (fun q => S.g q v l) p (stdBasis i) +
    fderiv ℝ (fun q => S.g q i l) p (stdBasis v) -
    fderiv ℝ (fun q => S.g q i v) p (stdBasis l) with hXdef
  have hstep : ∀ a : Fin 4, Christoffel S p a i v =
      (1 / 2) * ∑ l : Fin 4, S.ginv p a l * X l := fun a => rfl
  have hsingle : ∑ l : Fin 4, (if l = j then (1 : ℝ) else 0) * X l = X j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  calc ∑ a, Christoffel S p a i v * S.g p a j
      = ∑ a, ((1 / 2) * ∑ l : Fin 4, S.ginv p a l * X l) * S.g p a j := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hstep a]
    _ = ∑ a, (1 / 2) * ((∑ l : Fin 4, S.ginv p a l * X l) * S.g p a j) := by
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = (1 / 2) * ∑ a, (∑ l : Fin 4, S.ginv p a l * X l) * S.g p a j := by
        rw [Finset.mul_sum]
    _ = (1 / 2) * ∑ a, ∑ l : Fin 4, (S.ginv p a l * X l) * S.g p a j := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
    _ = (1 / 2) * ∑ l : Fin 4, ∑ a, (S.ginv p a l * X l) * S.g p a j := by
        congr 1
        rw [Finset.sum_comm]
    _ = (1 / 2) * ∑ l : Fin 4, (∑ a, S.ginv p a l * S.g p a j) * X l := by
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        calc ∑ a, (S.ginv p a l * X l) * S.g p a j
            = ∑ a, (S.ginv p a l * S.g p a j) * X l :=
              Finset.sum_congr rfl fun a _ => by ring
          _ = (∑ a, S.ginv p a l * S.g p a j) * X l := by rw [Finset.sum_mul]
    _ = (1 / 2) * X j := by
        rw [Finset.sum_congr rfl fun l _ => by rw [sum_ginv_mul_g]]
        rw [hsingle]

/-- The Christoffel pairing identity: `Γg + gΓ` reproduces the first
derivative of the metric in the middle slot. -/
theorem christoffel_pair (S : Spacetime) (p : Sp) (i j v : Fin 4) :
    (∑ a, Christoffel S p a i v * S.g p a j) +
      (∑ a, Christoffel S p a j v * S.g p a i) =
      fderiv ℝ (fun q => S.g q i j) p (stdBasis v) := by
  rw [christoffel_mul_g S p i v j, christoffel_mul_g S p j v i]
  have h1 : fderiv ℝ (fun q => S.g q v j) p (stdBasis i) =
      fderiv ℝ (fun q => S.g q j v) p (stdBasis i) := by
    rw [fderiv_g_swap S p v j]
  have h2 : fderiv ℝ (fun q => S.g q i v) p (stdBasis j) =
      fderiv ℝ (fun q => S.g q v i) p (stdBasis j) := by
    rw [fderiv_g_swap S p i v]
  have h3 : fderiv ℝ (fun q => S.g q i j) p (stdBasis v) =
      fderiv ℝ (fun q => S.g q j i) p (stdBasis v) := by
    rw [fderiv_g_swap S p i j]
  rw [h1, h2, h3]
  ring

/-! ## Part B: the normal-coordinate map and its first and second derivatives -/

/-- Riemann normal coordinates centred at `p`, truncated after the quadratic
term: `N q = p + q - ½ Γ(q, q)`.  New coordinates `q` correspond to the old
point `N q`, with `q = 0` corresponding to `p`. -/
noncomputable def N (S : Spacetime) (p : Sp) (q : Sp) : Sp :=
  fun a => p a + q a - (1 / 2) * ∑ i : Fin 4, ∑ k : Fin 4,
    Christoffel S p a i k * (q i * q k)

/-- The differential of the normal-coordinate map at `q`. -/
noncomputable def DN (S : Spacetime) (p : Sp) (q : Sp) (a : Fin 4) : Sp →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) -
    (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k •
      (((q i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) +
        (q k) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i))

lemma N_zero (S : Spacetime) (p : Sp) : N S p 0 = p := by
  funext a
  simp [N]

lemma DN_zero (S : Spacetime) (p : Sp) (a : Fin 4) :
    DN S p 0 a = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) := by
  simp [DN]

/-- The differential of the normal-coordinate map. -/
lemma hasFDerivAt_N_apply (S : Spacetime) (p : Sp) (q : Sp) (a : Fin 4) :
    HasFDerivAt (fun y : Sp => N S p y a) (DN S p q a) q := by
  have hbase : HasFDerivAt (fun y : Sp => y a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) q :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) a q
  have hconst : HasFDerivAt (fun _ : Sp => p a) (0 : Sp →L[ℝ] ℝ) q :=
    hasFDerivAt_const (x := q) (c := p a)
  have hquad' : HasFDerivAt (∑ i : Fin 4, ∑ k : Fin 4,
      fun y : Sp => Christoffel S p a i k * (y i * y k))
      (∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k •
        (((q i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) +
          (q k) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i))) q := by
    refine HasFDerivAt.sum (𝕜 := ℝ) (u := Finset.univ) fun i _ => ?_
    refine HasFDerivAt.sum (𝕜 := ℝ) (u := Finset.univ) fun k _ => ?_
    exact (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i q).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) k q))).const_mul _
  have hquad : HasFDerivAt (fun y : Sp => ∑ i : Fin 4, ∑ k : Fin 4,
      Christoffel S p a i k * (y i * y k))
      (∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k •
        (((q i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) +
          (q k) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i))) q := by
    refine hquad'.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext y
    simp [Finset.sum_apply]
  have hmain : HasFDerivAt (fun y : Sp => y a + p a - (1 / 2) *
      (∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k * (y i * y k)))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) + 0 -
        (1 / 2 : ℝ) • (∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k •
          (((q i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) +
            (q k) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)))) q :=
    (hbase.add hconst).sub (hquad.const_mul (1 / 2))
  have hgoal : HasFDerivAt (fun y : Sp => p a + y a - (1 / 2) *
      (∑ i : Fin 4, ∑ k : Fin 4, Christoffel S p a i k * (y i * y k)))
      (DN S p q a) q := by
    simpa [DN, add_comm] using hmain
  refine hgoal.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
  funext y
  rfl

lemma fderiv_N_component (S : Spacetime) (p : Sp) (q : Sp) (a : Fin 4) :
    fderiv ℝ (fun y : Sp => N S p y a) q = DN S p q a :=
  (hasFDerivAt_N_apply S p q a).fderiv

/-- The normal-coordinate map has the identity as its differential at the
origin. -/
lemma hasFDerivAt_N_zero (S : Spacetime) (p : Sp) :
    HasFDerivAt (N S p) (1 : Sp →L[ℝ] Sp) 0 := by
  have hcomp : ∀ a : Fin 4, HasFDerivAt (fun q : Sp => N S p q a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a) 0 := by
    intro a
    have h := hasFDerivAt_N_apply S p 0 a
    rwa [DN_zero] at h
  have hpi := hasFDerivAt_pi.2 hcomp
  have hfun : (fun q : Sp => fun a => N S p q a) = N S p := rfl
  rw [hfun] at hpi
  have hpi_one : (ContinuousLinearMap.pi
      (fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a))) = (1 : Sp →L[ℝ] Sp) := by
    ext v a
    simp
  rwa [hpi_one] at hpi

/-- The differential of `N` at the origin is the identity. -/
lemma fderiv_N_zero (S : Spacetime) (p : Sp) : fderiv ℝ (N S p) 0 = 1 :=
  (hasFDerivAt_N_zero S p).fderiv

/-- Collapsing a sum against a basis vector. -/
lemma sum_stdBasis_mul (j : Fin 4) (f : Fin 4 → ℝ) :
    ∑ k : Fin 4, (stdBasis j) k * f k = f j := by
  rw [Finset.sum_eq_single j]
  · simp [EquivalencePrinciple.stdBasis]
  · intro b _ hb
    simp [EquivalencePrinciple.stdBasis, hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Collapsing a sum against a basis vector. -/
lemma sum_mul_stdBasis (j : Fin 4) (f : Fin 4 → ℝ) :
    ∑ k : Fin 4, f k * (stdBasis j) k = f j := by
  rw [Finset.sum_eq_single j]
  · simp [EquivalencePrinciple.stdBasis]
  · intro b _ hb
    simp [EquivalencePrinciple.stdBasis, hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The two halves of the symmetric Christoffel pair contribute equally. -/
lemma sum_christoffel_basis (S : Spacetime) (p : Sp) (a i : Fin 4) (q : Sp) :
    (∑ x : Fin 4, ∑ y : Fin 4, Christoffel S p a x y *
        (q x * (stdBasis i) y + q y * (stdBasis i) x))
      = (∑ x : Fin 4, Christoffel S p a x i * q x) +
        (∑ y : Fin 4, Christoffel S p a i y * q y) := by
  have hsplit : (∑ x : Fin 4, ∑ y : Fin 4, Christoffel S p a x y *
        (q x * (stdBasis i) y + q y * (stdBasis i) x))
      = (∑ x : Fin 4, ∑ y : Fin 4,
          Christoffel S p a x y * q x * (stdBasis i) y) +
        ∑ x : Fin 4, ∑ y : Fin 4,
          Christoffel S p a x y * q y * (stdBasis i) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hsplit]
  have h1 : (∑ x : Fin 4, ∑ y : Fin 4,
        Christoffel S p a x y * q x * (stdBasis i) y)
      = ∑ x : Fin 4, Christoffel S p a x i * q x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_mul_stdBasis]
  have h2 : (∑ x : Fin 4, ∑ y : Fin 4,
        Christoffel S p a x y * q y * (stdBasis i) x)
      = ∑ y : Fin 4, Christoffel S p a i y * q y := by
    have hmove : (∑ x : Fin 4, ∑ y : Fin 4,
          Christoffel S p a x y * q y * (stdBasis i) x)
        = ∑ x : Fin 4, (∑ y : Fin 4, Christoffel S p a x y * q y) * (stdBasis i) x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
    rw [hmove, sum_mul_stdBasis]
  rw [h1, h2]

/-- The evaluation of the differential on a basis vector. -/
lemma DN_apply_stdBasis (S : Spacetime) (p : Sp) (q : Sp) (a i : Fin 4) :
    (DN S p q a) (stdBasis i) = (stdBasis i) a -
      ∑ k : Fin 4, Christoffel S p a i k * q k := by
  have hswap : (∑ k : Fin 4, Christoffel S p a k i * q k) =
      ∑ k : Fin 4, Christoffel S p a i k * q k :=
    Finset.sum_congr rfl fun k _ => by rw [christoffel_swap S p a i k]
  have hsum := sum_christoffel_basis S p a i q
  simp only [DN, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul]
  rw [hsum, hswap]
  ring

/-- A linear form has itself as its derivative. -/
lemma hasFDerivAt_linear_form (S : Spacetime) (p : Sp) (a i : Fin 4) :
    HasFDerivAt (fun q : Sp => (stdBasis i) a -
        ∑ k : Fin 4, Christoffel S p a i k • q k)
      ((0 : Sp →L[ℝ] ℝ) - ∑ k : Fin 4, Christoffel S p a i k •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) 0 := by
  have hsum : HasFDerivAt (∑ k : Fin 4, fun q : Sp => Christoffel S p a i k • q k)
      (∑ k : Fin 4, Christoffel S p a i k •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) 0 := by
    refine HasFDerivAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset (Fin 4))) fun k _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt).const_smul
      (Christoffel S p a i k)
  have h : HasFDerivAt (fun q : Sp => ∑ k : Fin 4, Christoffel S p a i k • q k)
      (∑ k : Fin 4, Christoffel S p a i k •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) 0 := by
    refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext q
    simp [Finset.sum_apply]
  exact (hasFDerivAt_const (x := (0 : Sp)) (c := (stdBasis i) a)).sub h

/-- The second derivative of `N` at the origin is minus the Christoffel
symbol: the quadratic term is what cancels the first derivative of the
metric. -/
lemma fderiv_fderiv_N_stdBasis (S : Spacetime) (p : Sp) (a i v : Fin 4) :
    fderiv ℝ (fun q : Sp => fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i))
      0 (stdBasis v) = -Christoffel S p a i v := by
  have hfun : (fun q : Sp => fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i))
      = fun q : Sp => (stdBasis i) a -
          ∑ k : Fin 4, Christoffel S p a i k • q k := by
    funext q
    rw [fderiv_N_component, DN_apply_stdBasis]
    simp [smul_eq_mul]
  rw [hfun, (hasFDerivAt_linear_form S p a i).fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.sum_apply, zero_sub]
  rw [sum_mul_stdBasis v fun x => Christoffel S p a i x]

/-! ## Part C: the cut-off coordinate change -/

/-- The differential of the `a`-th component of the normal-coordinate map, as a
linear form: in the direction of a basis vector it is minus the Christoffel
symbol. -/
noncomputable def LGamma (S : Spacetime) (p : Sp) (a i : Fin 4) : Sp →L[ℝ] ℝ :=
  (0 : Sp →L[ℝ] ℝ) - ∑ k : Fin 4, Christoffel S p a i k •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)

lemma LGamma_stdBasis (S : Spacetime) (p : Sp) (a i v : Fin 4) :
    LGamma S p a i (stdBasis v) = -Christoffel S p a i v := by
  simp only [LGamma, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sum_mul_stdBasis]
  ring

/-- The Christoffel contraction is the second derivative of the
normal-coordinate map: the `q`-derivative of `q ↦ ∂_i N^a(q)`. -/
lemma hasFDerivAt_second_N (S : Spacetime) (p : Sp) (a i : Fin 4) :
    HasFDerivAt (fun q : Sp => fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i))
      (LGamma S p a i) 0 := by
  refine (hasFDerivAt_linear_form S p a i).congr_of_eventuallyEq ?_
  filter_upwards with q
  rw [fderiv_N_component, DN_apply_stdBasis]
  simp [smul_eq_mul]

/-- The differential of the normal-coordinate map evaluated on a basis vector is
the basis vector itself. -/
lemma fderiv_N_zero_apply (S : Spacetime) (p : Sp) (a k : Fin 4) :
    fderiv ℝ (fun y : Sp => N S p y a) 0 (stdBasis k) = (stdBasis k) a := by
  have h := fderiv_apply (𝕜 := ℝ) (Φ := N S p) (x := (0 : Sp))
    (hasFDerivAt_N_zero S p).differentiableAt a
  rw [h, fderiv_N_zero]
  simp [ContinuousLinearMap.comp_apply]

/-- The normal-coordinate map is differentiable everywhere. -/
lemma differentiableAt_N (S : Spacetime) (p : Sp) (q : Sp) :
    DifferentiableAt ℝ (N S p) q := by
  rw [differentiableAt_pi]
  intro a
  exact (hasFDerivAt_N_apply S p q a).differentiableAt

/-- The derivative of a component of the normal-coordinate map is the component
of its derivative. -/
lemma fderiv_N_eq_component (S : Spacetime) (p : Sp) (q : Sp) (a k : Fin 4) :
    fderiv ℝ (N S p) q (stdBasis k) a =
      fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis k) := by
  rw [fderiv_apply (Φ := N S p) (x := q) (differentiableAt_N S p q) a]
  simp [ContinuousLinearMap.comp_apply]

/-- The normal-coordinate map is smooth, hence twice differentiable. -/
lemma contDiff_N_apply (S : Spacetime) (p : Sp) (a : Fin 4) :
    ContDiff ℝ 2 (fun q : Sp => N S p q a) := by
  have hq : ∀ i : Fin 4, ContDiff ℝ 2 (fun q : Sp => q i) := fun i => by
    have hfun : (fun q : Sp => q i) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) := by
      funext q
      exact (ContinuousLinearMap.proj_apply i q).symm
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff
  simp only [N]
  exact ((contDiff_const.add (hq a)).sub (contDiff_const.mul
    (ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      contDiff_const.mul ((hq i).mul (hq k)))))

lemma contDiff_N (S : Spacetime) (p : Sp) : ContDiff ℝ 2 (N S p) :=
  contDiff_pi.2 fun a => contDiff_N_apply S p a

/-- A smooth cut-off, equal to `1` on a ball around the origin small enough
that `p` is far outside it, and equal to `0` on a ball around `p`. -/
noncomputable def rho (p : Sp) (hp : p ≠ 0) : ContDiffBump (0 : Sp) :=
  ⟨‖p‖ / 4, ‖p‖ / 2, by
    have h : 0 < ‖p‖ := norm_pos_iff.2 hp
    linarith, by
    have h : 0 < ‖p‖ := norm_pos_iff.2 hp
    linarith⟩

lemma rho_one_zero (p : Sp) (hp : p ≠ 0) : rho p hp 0 = 1 := by
  refine (rho p hp).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_self]
  exact (rho p hp).rIn_pos.le

lemma rho_at_p (p : Sp) (hp : p ≠ 0) : rho p hp p = 0 := by
  have h : 0 < ‖p‖ := norm_pos_iff.2 hp
  refine (rho p hp).zero_of_le_dist ?_
  change ‖p‖ / 2 ≤ dist p 0
  rw [show dist p 0 = ‖p‖ from by simp [dist_eq_norm]]
  linarith

lemma rho_zero_near (p : Sp) (hp : p ≠ 0) : rho p hp =ᶠ[𝓝 p] 0 := by
  have h : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hmem : {x : Sp | ‖p‖ / 2 < ‖x‖} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (half_lt_self h)
  filter_upwards [hmem] with x hx
  refine (rho p hp).zero_of_le_dist ?_
  change ‖p‖ / 2 ≤ dist x 0
  rw [show dist x 0 = ‖x‖ from by simp [dist_eq_norm]]
  exact hx.le

lemma rho_one_near (p : Sp) (hp : p ≠ 0) : rho p hp =ᶠ[𝓝 (0 : Sp)] 1 :=
  (rho p hp).eventuallyEq_one

/-- The coordinate change of the local-flatness theorem: the identity away from
the origin, the normal-coordinate map near it. -/
noncomputable def Phi (S : Spacetime) (p : Sp) (hp : p ≠ 0) : Sp → Sp :=
  fun q => (1 - rho p hp q) • (q - p) + rho p hp q • N S p q

lemma Phi_p (S : Spacetime) (p : Sp) (hp : p ≠ 0) : Phi S p hp p = 0 := by
  have h := rho_at_p p hp
  simp [Phi, h]

lemma Phi_zero (S : Spacetime) (p : Sp) (hp : p ≠ 0) : Phi S p hp 0 = p := by
  have h := rho_one_zero p hp
  simp [Phi, h, N_zero]

lemma Phi_eq_near_p (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    Phi S p hp =ᶠ[𝓝 p] fun q : Sp => q - p := by
  filter_upwards [rho_zero_near p hp] with q hq
  simp [Phi, hq]

lemma Phi_eq_near_zero (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    Phi S p hp =ᶠ[𝓝 (0 : Sp)] N S p := by
  filter_upwards [rho_one_near p hp] with q hq
  simp [Phi, hq]

lemma fderiv_sub_const (p : Sp) : fderiv ℝ (fun q : Sp => q - p) p = 1 := by
  have h1 : HasFDerivAt (fun q : Sp => q) (1 : Sp →L[ℝ] Sp) p :=
    hasFDerivAt_id (𝕜 := ℝ) p
  have h2 : HasFDerivAt (fun _ : Sp => p) (0 : Sp →L[ℝ] Sp) p :=
    hasFDerivAt_const (x := p) (c := p)
  have h3 := h1.sub h2
  have hfun : (fun q : Sp => q - p) = (fun q : Sp => q) - fun _ : Sp => p := by
    funext q
    rfl
  rw [hfun]
  simpa using h3.fderiv

lemma fderiv_Phi_p (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    fderiv ℝ (Phi S p hp) p = 1 := by
  rw [Filter.EventuallyEq.fderiv_eq (Phi_eq_near_p S p hp)]
  exact fderiv_sub_const p

lemma fderiv_Phi_zero (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    fderiv ℝ (Phi S p hp) 0 = 1 := by
  rw [Filter.EventuallyEq.fderiv_eq (Phi_eq_near_zero S p hp)]
  exact fderiv_N_zero S p

lemma contDiff_Phi (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    ContDiff ℝ 2 (Phi S p hp) := by
  have hρ : ContDiff ℝ 2 (fun q : Sp => rho p hp q) := (rho p hp).contDiff
  have h1 : ContDiff ℝ 2 (fun q : Sp => q - p) := contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ 2 (N S p) := contDiff_N S p
  exact ((contDiff_const.sub hρ).smul h1).add (hρ.smul h2)

/-- Collapsing two basis vectors against a two-variable function. -/
lemma sum_sum_stdBasis_mul (i j : Fin 4) (h : Fin 4 → Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ((stdBasis i) a * (stdBasis j) b) * h a b = h i j := by
  have h1 : ∀ a : Fin 4,
      (∑ b : Fin 4, ((stdBasis i) a * (stdBasis j) b) * h a b) =
        (stdBasis i) a * h a j := by
    intro a
    rw [show (∑ b : Fin 4, ((stdBasis i) a * (stdBasis j) b) * h a b) =
        ∑ b : Fin 4, (stdBasis i) a * ((stdBasis j) b * h a b) from
      Finset.sum_congr rfl fun b _ => by ring, ← Finset.mul_sum, sum_stdBasis_mul]
  rw [Finset.sum_congr rfl fun a _ => h1 a, sum_stdBasis_mul]

/-- A double sum of a pointwise sum splits into two double sums. -/
lemma sum_sum_add (f g : Fin 4 → Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, (f a b + g a b) =
      (∑ a : Fin 4, ∑ b : Fin 4, f a b) + ∑ a : Fin 4, ∑ b : Fin 4, g a b := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- The pullback of the metric along the normal-coordinate map is the metric at
`p`. -/
lemma matrix_pullback_N_zero (S : Spacetime) (p : Sp) :
    (Matrix.of fun i j => pullbackMetric (N S p) S.g 0 i j) =
      Matrix.of fun i j => S.g p i j := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, pullbackMetric, fderiv_N_zero, N_zero,
    ContinuousLinearMap.one_apply]
  exact sum_sum_stdBasis_mul i j fun a b => S.g p a b

lemma exists_congruence_N (S : Spacetime) (p : Sp) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
      Bᵀ * (Matrix.of fun i j => pullbackMetric (N S p) S.g 0 i j) * B =
        Matrix.diagonal minkowskiDiag := by
  obtain ⟨B, hB1, hB2⟩ := S.hB p
  exact ⟨B, hB1, by rw [matrix_pullback_N_zero]; exact hB2⟩

/-- The pullback of the metric at the origin is the metric at `p`. -/
lemma matrix_pullback_Phi_zero (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    (Matrix.of fun i j => pullbackMetric (Phi S p hp) S.g 0 i j) =
      Matrix.of fun i j => S.g p i j := by
  refine Matrix.ext fun i j => ?_
  have hD : fderiv ℝ (Phi S p hp) 0 = 1 := fderiv_Phi_zero S p hp
  have h0 : Phi S p hp 0 = p := Phi_zero S p hp
  simp only [Matrix.of_apply, pullbackMetric, hD, h0,
    ContinuousLinearMap.one_apply]
  exact sum_sum_stdBasis_mul i j fun a b => S.g p a b

/-- The metric at the origin, in the new coordinates, is Minkowski up to an
invertible congruence. -/
lemma exists_congruence_Phi (S : Spacetime) (p : Sp) (hp : p ≠ 0) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
      Bᵀ * (Matrix.of fun i j => pullbackMetric (Phi S p hp) S.g 0 i j) * B =
        Matrix.diagonal minkowskiDiag := by
  obtain ⟨B, hB1, hB2⟩ := S.hB p
  exact ⟨B, hB1, by rw [matrix_pullback_Phi_zero]; exact hB2⟩

/-- The `i`-weighted Christoffel contraction: the second half of the
cancellation, with the repeated index on the second factor of the metric. -/
lemma sum_sum_second (S : Spacetime) (p : Sp) (i j v : Fin 4) :
    ∑ a : Fin 4, ∑ b : Fin 4, S.g p a b * ((stdBasis i) a * (-Christoffel S p b j v))
      = -∑ a : Fin 4, Christoffel S p a j v * S.g p a i := by
  have hstep : ∀ a : Fin 4,
      (∑ b : Fin 4, S.g p a b * ((stdBasis i) a * (-Christoffel S p b j v))) =
        (stdBasis i) a * ∑ b : Fin 4, S.g p a b * (-Christoffel S p b j v) := by
    intro a
    rw [show (∑ b : Fin 4, S.g p a b * ((stdBasis i) a * (-Christoffel S p b j v)))
        = ∑ b : Fin 4, (stdBasis i) a * (S.g p a b * (-Christoffel S p b j v)) from
      Finset.sum_congr rfl fun b _ => by ring, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => hstep a, sum_stdBasis_mul]
  have hneg : (∑ b : Fin 4, S.g p i b * (-Christoffel S p b j v))
      = ∑ b : Fin 4, -(S.g p i b * Christoffel S p b j v) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [hneg, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [S.hsymm p i b]; ring

/-- The same contraction with the repeated index on the first factor. -/
lemma sum_sum_first (S : Spacetime) (p : Sp) (i j v : Fin 4) :
    ∑ a : Fin 4, ∑ b : Fin 4, S.g p a b * ((stdBasis j) b * (-Christoffel S p a i v))
      = -∑ a : Fin 4, Christoffel S p a i v * S.g p a j := by
  have hstep : ∀ a : Fin 4,
      (∑ b : Fin 4, S.g p a b * ((stdBasis j) b * (-Christoffel S p a i v))) =
        (-Christoffel S p a i v) * ∑ b : Fin 4, (stdBasis j) b * S.g p a b := by
    intro a
    rw [show (∑ b : Fin 4, S.g p a b * ((stdBasis j) b * (-Christoffel S p a i v)))
        = ∑ b : Fin 4, ((stdBasis j) b * S.g p a b) * (-Christoffel S p a i v) from
      Finset.sum_congr rfl fun b _ => by ring, ← Finset.sum_mul]
    ring
  have hinner : ∀ a : Fin 4, (-Christoffel S p a i v) *
      ∑ b : Fin 4, (stdBasis j) b * S.g p a b
        = (-Christoffel S p a i v) * S.g p a j := by
    intro a
    rw [sum_stdBasis_mul]
  rw [Finset.sum_congr rfl fun a _ => hstep a,
    Finset.sum_congr rfl fun a _ => hinner a]
  have hneg : (∑ a : Fin 4, (-Christoffel S p a i v) * S.g p a j)
      = ∑ a : Fin 4, -(Christoffel S p a i v * S.g p a j) :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [hneg, Finset.sum_neg_distrib]

/-- The derivative of the pulled-back metric of the normal-coordinate map
vanishes at the origin: this is the cancellation `Γg + gΓ = ∂g`. -/
lemma hasFDerivAt_pullback_N_zero (S : Spacetime) (p : Sp) (i j : Fin 4) :
    HasFDerivAt (fun q : Sp => pullbackMetric (N S p) S.g q i j)
      (0 : Sp →L[ℝ] ℝ) (0 : Sp) := by
  have hT : ∀ a k : Fin 4, HasFDerivAt
      (fun q : Sp => fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis k))
      (LGamma S p a k) 0 := fun a k => hasFDerivAt_second_N S p a k
  have hgC : ∀ a b : Fin 4, ContDiff ℝ 2 (fun y : Sp => S.g y a b) := fun a b =>
    contDiff_pi.1 (contDiff_pi.1 S.hg a) b
  have hG : ∀ a b : Fin 4, HasFDerivAt (fun q : Sp => S.g (N S p q) a b)
      ((fderiv ℝ (fun y : Sp => S.g y a b) p).comp (1 : Sp →L[ℝ] Sp)) 0 := by
    intro a b
    have hd : DifferentiableAt ℝ (fun y : Sp => S.g y a b) (N S p 0) := by
      rw [N_zero]
      exact ((hgC a b).differentiable (by simp)).differentiableAt
    have h := HasFDerivAt.comp (0 : Sp) hd.hasFDerivAt (hasFDerivAt_N_zero S p)
    rwa [N_zero] at h
  have hterm : ∀ a b : Fin 4, HasFDerivAt (fun q : Sp =>
      fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i) *
      fderiv ℝ (fun y : Sp => N S p y b) q (stdBasis j) * S.g (N S p q) a b)
      (((fderiv ℝ (fun y : Sp => N S p y a) 0 (stdBasis i) *
          fderiv ℝ (fun y : Sp => N S p y b) 0 (stdBasis j)) •
        ((fderiv ℝ (fun y : Sp => S.g y a b) p).comp (1 : Sp →L[ℝ] Sp)) +
        S.g p a b • ((fderiv ℝ (fun y : Sp => N S p y a) 0 (stdBasis i)) •
          LGamma S p b j +
          (fderiv ℝ (fun y : Sp => N S p y b) 0 (stdBasis j)) • LGamma S p a i))) 0 := by
    intro a b
    have h := ((hT a i).mul (hT b j)).mul (hG a b)
    convert h using 1
    all_goals first | rfl | (ext q; simp [N_zero]) | simp [N_zero]
  set L : Sp →L[ℝ] ℝ := ∑ a : Fin 4, ∑ b : Fin 4,
      ((fderiv ℝ (fun y : Sp => N S p y a) 0 (stdBasis i) *
          fderiv ℝ (fun y : Sp => N S p y b) 0 (stdBasis j)) •
        ((fderiv ℝ (fun y : Sp => S.g y a b) p).comp (1 : Sp →L[ℝ] Sp)) +
        S.g p a b • ((fderiv ℝ (fun y : Sp => N S p y a) 0 (stdBasis i)) •
          LGamma S p b j +
          (fderiv ℝ (fun y : Sp => N S p y b) 0 (stdBasis j)) • LGamma S p a i))
    with hL
  have hsumF : HasFDerivAt (∑ a : Fin 4, ∑ b : Fin 4, fun q : Sp =>
      fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i) *
      fderiv ℝ (fun y : Sp => N S p y b) q (stdBasis j) * S.g (N S p q) a b) L 0 := by
    rw [hL]
    refine HasFDerivAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset (Fin 4))) fun a _ => ?_
    exact HasFDerivAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset (Fin 4)))
      fun b _ => hterm a b
  have hsum : HasFDerivAt (fun q : Sp => ∑ a : Fin 4, ∑ b : Fin 4,
      fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i) *
      fderiv ℝ (fun y : Sp => N S p y b) q (stdBasis j) * S.g (N S p q) a b) L 0 := by
    refine hsumF.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext q
    simp [Finset.sum_apply]
  have hfun : (fun q : Sp => pullbackMetric (N S p) S.g q i j) = fun q : Sp =>
      ∑ a : Fin 4, ∑ b : Fin 4,
        fderiv ℝ (fun y : Sp => N S p y a) q (stdBasis i) *
        fderiv ℝ (fun y : Sp => N S p y b) q (stdBasis j) * S.g (N S p q) a b := by
    funext q
    simp only [pullbackMetric, fderiv_N_eq_component]
  have hsum' : HasFDerivAt (fun q : Sp => pullbackMetric (N S p) S.g q i j) L 0 := by
    rw [hfun]
    exact hsum
  have hvalue : ∀ v : Fin 4, L (stdBasis v) = 0 := by
    intro v
    rw [hL]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, fderiv_N_zero_apply, LGamma_stdBasis,
      smul_eq_mul]
    simp only [mul_add]
    rw [sum_sum_add (f := fun a b => ((stdBasis i) a * (stdBasis j) b) *
          fderiv ℝ (fun y : Sp => S.g y a b) p (stdBasis v))
        (g := fun a b =>
          S.g p a b * ((stdBasis i) a * (-Christoffel S p b j v)) +
          S.g p a b * ((stdBasis j) b * (-Christoffel S p a i v)))]
    rw [sum_sum_add (f := fun a b =>
          S.g p a b * ((stdBasis i) a * (-Christoffel S p b j v)))
        (g := fun a b =>
          S.g p a b * ((stdBasis j) b * (-Christoffel S p a i v)))]
    rw [sum_sum_stdBasis_mul i j
        (fun a b => fderiv ℝ (fun y : Sp => S.g y a b) p (stdBasis v)),
      sum_sum_second S p i j v, sum_sum_first S p i j v]
    linarith [christoffel_pair S p i j v]
  have hLzero : L = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.zero_apply]
    have hv : (∑ k : Fin 4, v k • stdBasis k) = v := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp [Pi.smul_apply, smul_eq_mul, EquivalencePrinciple.stdBasis]
      · intro b _ hb
        simp [Pi.smul_apply, smul_eq_mul, EquivalencePrinciple.stdBasis, Ne.symm hb]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    calc L v = L (∑ k : Fin 4, v k • stdBasis k) := by rw [hv]
      _ = ∑ k : Fin 4, v k * L (stdBasis k) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      _ = 0 := by simp [hvalue]
  exact hsum'.congr_fderiv hLzero

lemma hasFDerivAt_pullback_Phi_zero (S : Spacetime) (p : Sp) (hp : p ≠ 0)
    (i j : Fin 4) :
    HasFDerivAt (fun q : Sp => pullbackMetric (Phi S p hp) S.g q i j)
      (0 : Sp →L[ℝ] ℝ) (0 : Sp) := by
  refine (hasFDerivAt_pullback_N_zero S p i j).congr_of_eventuallyEq ?_
  have hmem : {q : Sp | Phi S p hp q = N S p q} ∈ 𝓝 (0 : Sp) := Phi_eq_near_zero S p hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  filter_upwards [Metric.ball_mem_nhds (0 : Sp) hr] with q hq
  have hval : Phi S p hp q = N S p q := hball hq
  have hev : Phi S p hp =ᶠ[𝓝 q] N S p :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) hball
  have hfd : fderiv ℝ (Phi S p hp) q = fderiv ℝ (N S p) q := hev.fderiv_eq
  simp only [pullbackMetric, hfd, hval]

/-- If every component of the pulled-back metric has vanishing derivative at
the origin, the derivative of the whole field vanishes there. -/
lemma fderiv_pullback_all (S : Spacetime) (ν : Sp → Sp)
    (hν : ∀ i j : Fin 4, HasFDerivAt (fun q : Sp => pullbackMetric ν S.g q i j)
      (0 : Sp →L[ℝ] ℝ) (0 : Sp)) :
    fderiv ℝ (fun q i j => pullbackMetric ν S.g q i j) 0 = 0 := by
  have hpi : HasFDerivAt (fun q : Sp => fun i j => pullbackMetric ν S.g q i j)
      (ContinuousLinearMap.pi (φ := fun _ : Fin 4 => Fin 4 → ℝ)
        fun i => ContinuousLinearMap.pi (φ := fun _ : Fin 4 => ℝ)
          fun j => (0 : Sp →L[ℝ] ℝ)) (0 : Sp) := by
    refine (hasFDerivAt_pi (φ' := fun i : Fin 4 => ContinuousLinearMap.pi
      (φ := fun _ : Fin 4 => ℝ) fun j => (0 : Sp →L[ℝ] ℝ))).2 fun i => ?_
    exact (hasFDerivAt_pi (φ' := fun j : Fin 4 => (0 : Sp →L[ℝ] ℝ))).2 fun j => hν i j
  have hzero : (ContinuousLinearMap.pi (φ := fun _ : Fin 4 => Fin 4 → ℝ)
      fun i => ContinuousLinearMap.pi (φ := fun _ : Fin 4 => ℝ)
        fun j => (0 : Sp →L[ℝ] ℝ)) = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    funext i j
    simp
  exact (hpi.congr_fderiv hzero).fderiv

/-- The Einstein equivalence principle in local-flatness form: at every point of
a metric spacetime there is a twice continuously differentiable coordinate
change making the metric Minkowski at the point and removing its first
derivatives there — Riemann normal coordinates to first order. -/
theorem local_minkowski_first_order (S : Spacetime) (p : Sp) :
    ∃ φ : Sp → Sp, ContDiff ℝ 2 φ ∧ φ p = 0 ∧
      IsUnit ((Matrix.of fun a i => fderiv ℝ φ p (stdBasis i) a).det) ∧
      (∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
        Bᵀ * (Matrix.of fun i j => pullbackMetric φ S.g 0 i j) * B
          = Matrix.diagonal minkowskiDiag) ∧
      fderiv ℝ (fun q i j => pullbackMetric φ S.g q i j) 0 = 0 := by
  by_cases hp : p = 0
  · subst hp
    have hmat : (Matrix.of fun a i => fderiv ℝ (N S 0) 0 (stdBasis i) a) = 1 := by
      refine Matrix.ext fun a i => ?_
      simp only [Matrix.of_apply, fderiv_N_zero, ContinuousLinearMap.one_apply,
        Matrix.one_apply, EquivalencePrinciple.stdBasis]
    refine ⟨N S 0, contDiff_N S 0, N_zero S 0, ?_,
      exists_congruence_N S 0, ?_⟩
    · rw [hmat]
      simpa using isUnit_one
    · exact fderiv_pullback_all S (N S 0) fun i j => hasFDerivAt_pullback_N_zero S 0 i j
  · refine ⟨Phi S p hp, contDiff_Phi S p hp, Phi_p S p hp, ?_,
      exists_congruence_Phi S p hp, ?_⟩
    · have hmat : (Matrix.of fun a i => fderiv ℝ (Phi S p hp) p (stdBasis i) a) = 1 := by
        refine Matrix.ext fun a i => ?_
        simp only [Matrix.of_apply, fderiv_Phi_p S p hp,
          ContinuousLinearMap.one_apply, Matrix.one_apply, EquivalencePrinciple.stdBasis]
      rw [hmat]
      simpa using isUnit_one
    · exact fderiv_pullback_all S (Phi S p hp) fun i j =>
        hasFDerivAt_pullback_Phi_zero S p hp i j

end T32

open EquivalencePrinciple in
/-- The Einstein equivalence principle in local-flatness form, proved in `T32`. -/
theorem _root_.solution (S : Spacetime) (p : Sp) :
    ∃ φ : Sp → Sp, ContDiff ℝ 2 φ ∧ φ p = 0 ∧
      IsUnit ((Matrix.of fun a i => fderiv ℝ φ p (stdBasis i) a).det) ∧
      (∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
        Bᵀ * (Matrix.of fun i j => pullbackMetric φ S.g 0 i j) * B
          = Matrix.diagonal minkowskiDiag) ∧
      fderiv ℝ (fun q i j => pullbackMetric φ S.g q i j) 0 = 0 :=
  T32.local_minkowski_first_order S p
