-- Prove2me | solution 1 for SingularityLab.MatrixODE.index_eq_picone
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:45:55.155752+00:00
-- url     : https://prove2.me/submissions/4914c175-6a3a-4b31-9a05-0d893b3214a1

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_cd.hex_e1.Thm_SingularityLab_MatrixODE_HasMDerivAt_inv
import Theorems.hex_ae.hex_a7.Thm_SingularityLab_MatrixODE_picone

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}











private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1



















end HasMDerivAt

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

private theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h



/-- **Matrix Riccati equation** on the branch `det A ≠ 0`. -/
private theorem riccati (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => expTensor (A s) (P s))
      (-K t - expTensor (A t) (P t) * expTensor (A t) (P t)) t := by
  have h := hP.mul (hA.inv hdet)
  have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  refine h.congr_deriv ?_
  simp only [expTensor, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hAA, Matrix.mul_one]
  abel





















end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}



private theorem HasVDerivAt.continuousAt (hV : HasVDerivAt V V' t) : ContinuousAt V t :=
  continuousAt_pi.2 fun i => (hV i).continuousAt

private theorem HasMDerivAt.continuousAt' {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} (hA : HasMDerivAt A A' t) : ContinuousAt A t :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hA i j).continuousAt

private theorem continuousAt_mulVec {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ContinuousAt M t)
    (hv : ContinuousAt V t) : ContinuousAt (fun s => M s *ᵥ V s) t :=
  ((continuous_fst.matrix_mulVec continuous_snd).continuousAt).comp
    (f := fun s => (M s, V s)) (hM.prodMk hv)

private theorem continuousAt_dot (hv : ContinuousAt V t) (hw : ContinuousAt W t) :
    ContinuousAt (fun s => V s ⬝ᵥ W s) t :=
  ((continuous_fst.dotProduct continuous_snd).continuousAt).comp
    (f := fun s => (V s, W s)) (hv.prodMk hw)



section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

/-- **Index form = Picone square + boundary terms** on `[a,b]` with `det A ≠ 0` throughout. -/
private theorem __p2m_sourceProof_84489dd0e0fc8236 (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hKc : ∀ t ∈ Icc a b, ContinuousAt K t)
    (hB : ∀ t ∈ Icc a b, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t))
    (hdet : ∀ t ∈ Icc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hV'c : ∀ t ∈ Icc a b, ContinuousAt V' t) :
    indexForm K V V' a b =
      (∫ t in a..b, (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ
        (V' t - expTensor (A t) (P t) *ᵥ V t)) +
      (expTensor (A b) (P b) *ᵥ V b) ⬝ᵥ V b - (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by
  set f := fun t => indexIntegrand (K t) (V t) (V' t)
  set g := fun t => (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)
  have hBc : ∀ t ∈ Icc a b, ContinuousAt (fun s => expTensor (A s) (P s)) t := fun t ht =>
    (riccati (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht)).continuousAt'
  have hfc : ContinuousOn f (Icc a b) := fun t ht => by
    have h1 := continuousAt_dot (hV'c t ht) (hV'c t ht)
    have h2 := continuousAt_dot (continuousAt_mulVec (hKc t ht) (hV t ht).continuousAt)
      (hV t ht).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => by
    have h1 : ContinuousAt (fun s => V' s - expTensor (A s) (P s) *ᵥ V s) t :=
      (hV'c t ht).sub (continuousAt_mulVec (hBc t ht) (hV t ht).continuousAt)
    exact (continuousAt_dot h1 h1).continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hftc : ∫ t in a..b, (f t - g t) =
      (expTensor (A b) (P b) *ᵥ V b) ⬝ᵥ V b - (expTensor (A a) (P a) *ᵥ V a) ⬝ᵥ V a := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t => (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t)
      (fun t ht => ?_) (hfi.sub hgi)
    rw [uIcc_of_le hab] at ht
    exact picone (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht) (hB t ht) (hV t ht)
  rw [integral_sub hfi hgi] at hftc
  simp only [indexForm]
  change ∫ t in a..b, f t = _
  linarith



end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}







end PointSource

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_84489dd0e0fc8236) := @SingularityLab.MatrixODE.__p2m_sourceProof_84489dd0e0fc8236
