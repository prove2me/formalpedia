-- Prove2me | Definitions.hex_ce.hex_8f.Def_DVScore
-- name    : DVScore
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:03:47.982488+00:00
-- url     : https://prove2.me/theorems/ce8f7c62-8068-57f9-85b4-22c6a0fc9ab3
-- title:
--   Boundary and interior estimates for the tilted score
-- statement:
--   An eigenbasis expansion represents the tilted score as a finite sum of phases. The estimates on the boundary, polynomial approximation and finite differences control the error of replacing the physical statistic by its local model.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.SMFiniteTiltMatrix, CapacityGap.SMFiniteTiltEigen, CapacityGap.SMFiniteTiltPhase, CapacityGap.SMFiniteTiltBoundary.

import Definitions.hex_b6.hex_94.Def_DVBins
import Definitions.hex_c2.hex_7a.Def_ECBase03

section

/- CapacityGap.SMFiniteTiltMatrix -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

private def hsVec (A : Mat) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)

omit [DecidableEq d] in
private theorem hs_inner (A B : Mat) : ⟪hsVec A,hsVec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold hsVec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct,mul_comm]

omit [DecidableEq d] in
private theorem hs_sq (A : Mat) : ‖hsVec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, hs_inner]
  rfl

/-- Arithmetic Cauchy--Schwarz for a bilinear trace against two positive matrices. -/
theorem trace_phase_cs (X R D : Mat) (hX : X.PosSemidef) (hR : R.PosSemidef) :
    ‖(X*D*R*D).trace‖ ≤
      ((X*D*R*Dᴴ).trace.re + (X*Dᴴ*R*D).trace.re)/2 := by
  let T := CFC.sqrt X
  let S := CFC.sqrt R
  have hT : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hTT : T*T=X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hSS : S*S=R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let A := S*Dᴴ*T
  let B := S*D*T
  have rot (M : Mat) : (T*M*T).trace = (X*M).trace := by
    rw [Matrix.trace_mul_comm (T*M),←hTT,Matrix.mul_assoc]
  have ab : (Aᴴ*B).trace = (X*D*R*D).trace := by
    change ((S*Dᴴ*T)ᴴ*(S*D*T)).trace = _
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hT,hS]
    calc
      _ = (T*(D*(S*S)*D)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have aa (E : Mat) : ((S*E*T)ᴴ*(S*E*T)).trace = (X*Eᴴ*R*E).trace := by
    simp only [Matrix.conjTranspose_mul,hT,hS]
    calc
      _ = (T*(Eᴴ*(S*S)*E)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have h := norm_inner_le_norm (𝕜 := ℂ) (hsVec A) (hsVec B)
  rw [hs_inner,ab] at h
  have turnA : ‖hsVec A‖^2 = (X*D*R*Dᴴ).trace.re := by
    rw [hs_sq,show (Aᴴ*A).trace = _ from aa Dᴴ,Matrix.conjTranspose_conjTranspose]
  have turnB : ‖hsVec B‖^2 = (X*Dᴴ*R*D).trace.re := by rw [hs_sq,show (Bᴴ*B).trace = _ from aa D]
  nlinarith only [h,turnA,turnB,sq_nonneg (‖hsVec A‖-‖hsVec B‖)]

/-- Expansion of a diagonally filtered trace in the reference eigenbasis. -/
theorem trace_diagonal_pair (X R : Mat) (u v : d → ℂ) :
    (X * Matrix.diagonal u * R * Matrix.diagonal v).trace =
      ∑ i, ∑ j, X i j * R j i * u j * v i := by
  change (∑ i, ((X * Matrix.diagonal u * R) * Matrix.diagonal v) i i) = _
  simp only [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply (M := X * Matrix.diagonal u) (N := R),Matrix.mul_diagonal,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltEigen -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Channels
open scoped Matrix MatrixOrder ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]
local notation "Mat" => Matrix d d ℂ

/-- Every function of the completely twirled state has the same expectation in the input. -/
theorem spectral_mass (U : G → unitary Mat)
    (hm : ∀ y z X, Collision.translate U y (Collision.translate U z X) = Collision.translate U (y+z) X)
    (X : Mat) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) :
    ∑ i, X i i * (f (b i) : ℂ) = ∑ i, (b i : ℂ) * (f (b i) : ℂ) := by
  have square (g : ℝ → ℝ) :
      ∑ i, X i i * (g (b i) : ℂ)^2 = ∑ i, (b i : ℂ) * (g (b i) : ℂ)^2 := by
    let B := Matrix.diagonal (fun i => (g (b i):ℂ))
    have h := Collision.bin_filter_map U hm X b href g id X
    change (KrausChannel.uniformUnitary U).map (B*X*B) = B * (KrausChannel.uniformUnitary U).map X * B at h
    have tr := congrArg Matrix.trace h
    rw [KrausChannel.trace_map,href] at tr
    have ftrace (A : Mat) : (B*A*B).trace = ∑ i, A i i * (g (b i):ℂ)^2 := by
      change (∑ i, (B*A*B) i i) = _
      simp only [B,Matrix.mul_diagonal,Matrix.diagonal_mul]
      exact sum_congr rfl fun i _ => by ring
    simpa only [ftrace,Matrix.diagonal_apply_eq] using! tr
  have pos := square (fun x => (f x + 1)/2)
  have neg := square (fun x => (f x - 1)/2)
  have eq := congrArg₂ (· - ·) pos neg
  simpa only [← Finset.sum_sub_distrib,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_ofNat,← mul_sub,
    show ∀ t : ℂ, ((t+1)/2)^2-((t-1)/2)^2=t by intro t; ring] using eq

/-- The averaged orbit is exactly the reference eigenvalue matrix. -/
theorem average_entry (U : G → unitary Mat) (X : Mat) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (i j : d) :
    (Fintype.card G : ℂ)⁻¹ * ∑ y, Collision.translate U y X i j =
      Matrix.diagonal (fun i => (b i : ℂ)) i j := by
  have eq := congrArg (fun A : Mat => A i j) href
  simpa [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Collision.translate,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum] using eq

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltPhase -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix ComplexOrder

/-- Per-displacement weight resulting from the Bernoulli average of enlarged masks. -/
def phaseWeight {m : ℕ} (p : ℕ) [NeZero p] (η K : ℝ) (y : Fin m → ZMod p) : ℝ :=
  ∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))

private theorem expand_weight {m p : ℕ} [NeZero p] (η K : ℝ) (score : (Fin m → ZMod p) → ℝ) :
    (∑ y, phaseWeight p η K y * score y) =
      ∑ b, Tilt.maskMass η b * (K⁻¹^(trueSites b).card *
        ∑ y, score (MaskAction.erase (fun i => decide (i ∈ trueSites b)) y)) := by
  let h := (p:ℝ)/K
  let hit (y : Fin m → ZMod p) (j : Fin m) := decide (y j=0)
  have product (y : Fin m → ZMod p) (b : Fin m → Bool) :
      (∏ i, (if b i then (if hit y i then h else 0) else 1)) =
      (if ∀ i ∈ trueSites b, y i=0 then h^(trueSites b).card else 0) := by
    by_cases ok : ∀ i ∈ trueSites b, y i = 0
    · rw [if_pos ok]
      have each (i : Fin m) : (if b i then (if hit y i then h else 0) else 1) =
          (if i ∈ trueSites b then h else 1) := by
        cases hb : b i
        · simp [trueSites, hb]
        · have hi : i ∈ trueSites b := by simp [trueSites,hb]
          simp [hi,hit,ok i hi]
      simp_rw [each]
      simp
    · rw [if_neg ok]
      push Not at ok
      obtain ⟨i,hi,hv⟩ := ok
      exact prod_eq_zero (mem_univ i) (by simp [hit,hv,(mem_filter.mp hi).2])
  have perMask (b : Fin m → Bool) :
      (∑ y, score y * ∏ i, (if b i then (if hit y i then h else 0) else 1)) =
      K⁻¹^(trueSites b).card * ∑ y, score (MaskAction.erase (fun i => decide (i ∈ trueSites b)) y) := by
    rw [erase_sum, ←mul_assoc, ←mul_pow, ←div_eq_inv_mul]
    simp_rw [product]
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    split <;> simp [h,mul_comm]
  rw [← show (∑ y, score y * ∏ i, (1+η*((if hit y i then h else 0)-1))) =
      ∑ y, phaseWeight p η K y * score y by
    apply sum_congr rfl
    intro y _
    rw [mul_comm]
    congr 1
    unfold phaseWeight
    apply prod_congr rfl
    intro j _
    simp only [hit, decide_eq_true_eq, h]
    ring]
  rw [←sprinkle_product]
  simp_rw [perMask]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A diagonal function of a fixed Hermitian matrix commutes with every
unitary which fixes that matrix. -/
private theorem phase_commutes (B : d → ℝ) (f : ℝ → ℂ) (V : unitary (Matrix d d ℂ))
    (fixed : (V : Matrix d d ℂ) * Matrix.diagonal (fun i => (B i:ℂ)) * (V : Matrix d d ℂ)ᴴ =
      Matrix.diagonal (fun i => (B i:ℂ))) :
    Commute (Matrix.diagonal (fun i => f (B i))) (V : Matrix d d ℂ) := by
  have comm := congrArg (fun M : Matrix d d ℂ => M*(V : Matrix d d ℂ)) fixed
  have unit : (V : Matrix d d ℂ)ᴴ*(V : Matrix d d ℂ)=1 := Unitary.coe_star_mul_self _
  rw [Matrix.mul_assoc _ (V : Matrix d d ℂ)ᴴ, unit, Matrix.mul_one] at comm
  ext i j : 1
  have entry := congrArg (fun M : Matrix d d ℂ => M i j) comm
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry ⊢
  by_cases eq : B j = B i
  · rw [eq,mul_comm]
  · have hz : (V : Matrix d d ℂ) i j = 0 := by
      have nz : (B j:ℂ) ≠ (B i:ℂ) := by exact_mod_cast eq
      apply (mul_eq_zero.mp (show ((V : Matrix d d ℂ) i j)*((B j:ℂ)-(B i:ℂ))=0 by
        rw [mul_sub,entry,mul_comm,sub_self])).resolve_right (sub_ne_zero.mpr nz)
    simp [hz]

private theorem phase_trace (X : Matrix d d ℂ) (herm : X.IsHermitian)
    (g : d → ℂ) (hg : ∀ i, ‖g i‖ ≤ 1) :
    (X*Matrix.diagonal g*X*(Matrix.diagonal g)ᴴ).trace.re ≤ (X*X).trace.re := by
  have hterm (i j : d) :
      (X i j*g j*X j i*star (g i)).re ≤ (X i j*X j i).re := by
    rw [←herm.apply j i]
    have prod : ‖g j‖ * ‖g i‖ ≤ 1 := (mul_le_mul (hg j) (hg i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have normalize : X i j*g j*star (X i j)*star (g i) =
        (X i j*star (X i j))*(g j*star (g i)) := by ring
    rw [normalize, show X i j*star (X i j) = (Complex.normSq (X i j):ℂ) from Complex.mul_conj _, Complex.re_ofReal_mul,Complex.ofReal_re]
    apply mul_le_of_le_one_right (Complex.normSq_nonneg _)
    exact (Complex.re_le_norm _).trans (by simpa using! prod)
  have middle (i : d) : ((X*Matrix.diagonal g)*X) i i = ∑ j, X i j*g j*X j i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp only [Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, middle]
  simp only [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j

/-- Weighted phase perturbations can only decrease the expected masked
purity. The phase may be any contraction obtained as a function of the
full-twirl eigenvalues, including on their zero eigenspace. -/
theorem weighted_phase_bound {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1)
    (f : ℝ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let phase := Matrix.diagonal (fun i => f (b i))
    (Fintype.card (Fin m → ZMod p):ℝ)⁻¹ * ∑ y, phaseWeight p η K y *
        (ρ * phase * ((U y : Matrix d d ℂ)*ρ*(U y : Matrix d d ℂ)ᴴ) * phaseᴴ).trace.re ≤
      ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by
  classical
  intro F
  let N := (Fintype.card (Fin m → ZMod p):ℝ)
  let s (y : Fin m → ZMod p) := (ρ*F*translate U y ρ*Fᴴ).trace.re
  have fullComm (g : ℝ → ℂ) (y) : Commute (Matrix.diagonal fun i => g (b i)) (U y : Matrix d d ℂ) :=
    phase_commutes b g _ (by simpa only [←href] using! conjugate_average U (translate_add U hmul) ρ y)
  have localBound (t : Fin m → Bool) :
      N⁻¹ * (∑ y, s (MaskAction.erase (fun i => decide (i ∈ trueSites t)) y)) ≤
        maskScore U ρ (trueSites t) := by
    let erase := MaskAction.erase (p:=p) (fun i => decide (i ∈ trueSites t))
    let V (y : Fin m → ZMod p) := U (erase y)
    let T := KrausChannel.uniformUnitary V
    let θ := T.map ρ
    let Z := F*θ*Fᴴ
    have summation : θ = (N⁻¹:ℂ) • ∑ y, translate V y ρ := by
      simp [θ,T,N,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum]
    have eqAdd (y z : Fin m → ZMod p) : erase (y+z) = erase y+erase z := by
      ext j
      by_cases hj : j ∈ trueSites t <;> simp [erase,MaskAction.erase,hj]
    have act (y z : Fin m → ZMod p) (M : Matrix d d ℂ) :
        translate V y (translate V z M) = translate V (y+z) M :=
      (translate_add U hmul _ _ M).trans (congrArg (fun a => translate U a M) (eqAdd y z).symm)
    have commuteZ (y : Fin m → ZMod p) : Commute Z (V y : Matrix d d ℂ) := by
      have inv := conjugate_average V act ρ y
      change (V y : Matrix d d ℂ)*θ*(V y : Matrix d d ℂ)ᴴ = θ at inv
      have h := congrArg (fun A : Matrix d d ℂ => A*(V y : Matrix d d ℂ)) inv
      rw [Matrix.mul_assoc _ (V y : Matrix d d ℂ)ᴴ,
        show (V y : Matrix d d ℂ)ᴴ*(V y : Matrix d d ℂ) = 1 from Unitary.coe_star_mul_self _,Matrix.mul_one] at h
      have adj : Commute Fᴴ (V y : Matrix d d ℂ) := by
        simpa only [F,Matrix.diagonal_conjTranspose] using! fullComm (fun x => star (f x)) (erase y)
      exact ((fullComm f (erase y)).mul_left h.symm).mul_left adj
    have fixed : T.adjointMap Z = Z := by
      have move (y) : Commute Z (T.kraus y) := (commuteZ y).smul_right _
      calc
        _ = (∑ y, (T.kraus y)ᴴ*T.kraus y)*Z := by
          simp only [KrausChannel.adjointMap,Finset.sum_mul]
          apply sum_congr rfl
          intro y _
          rw [Matrix.mul_assoc, (move y).eq, Matrix.mul_assoc]
        _ = Z := by rw [T.complete,Matrix.one_mul]
    have transfer := congrArg Complex.re (T.trace_duality ρ Z)
    rw [fixed] at transfer
    calc
      _ = (ρ*F*θ*Fᴴ).trace.re := by
        rw [summation]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_smul,
          Matrix.trace_sum,smul_eq_mul,←Complex.ofReal_inv, Complex.re_ofReal_mul,Complex.re_sum]
        rfl
      _ = (θ*F*θ*Fᴴ).trace.re := by simpa only [Z,θ,Matrix.mul_assoc] using! transfer.symm
      _ ≤ _ := phase_trace θ (T.map_posSemidef ρ hρ).isHermitian _ (fun i => hf (b i))
  change N⁻¹ * (∑ y, phaseWeight p η K y * s y) ≤ _
  rw [expand_weight,mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm N⁻¹, mul_left_comm N⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (localBound t) (pow_nonneg (inv_nonneg.mpr hK.le) _))
    (prod_nonneg fun i _ => by cases t i <;> simp [hη.le,sub_nonneg.mpr hη'.le])

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltBoundary -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- Diagonal flow on an eigenvalue of the reference state; the inverse at
zero is the supported pseudoinverse. -/
def diagFlow (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt x)⁻¹:ℝ) * Complex.exp (z * ((Real.log x/2 : ℝ):ℂ))

private theorem norm_flow (z : ℂ) (x : ℝ) :
    ‖diagFlow z x‖ = (Real.sqrt x)⁻¹ * Real.exp (z.re*(Real.log x/2)) := by
  rw [diagFlow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem right_flow {z : ℂ} (hz : z.re=1) (x : ℝ) : ‖diagFlow z x‖ ≤ 1 := by
  rw [norm_flow,hz,one_mul,Real.exp_half]
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h]
  · rw [Real.exp_log h, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem left_average {G : Type*} [Fintype G] [AddCommGroup G]
    (U : G → unitary (Matrix d d ℂ))
    (act : ∀ y z X, translate U y (translate U z X)=translate U (y+z) X)
    (ρ : Matrix d d ℂ) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (f : ℝ → ℂ) (radius : ∀ x, 0<x → ‖f x‖^2 = x⁻¹) :
    let F := Matrix.diagonal (fun i => f (b i))
    (Fintype.card G:ℝ)⁻¹ * ∑ y, (ρ*F*translate U y ρ*Fᴴ).trace.re = 1 := by
  intro F
  let q := (Fintype.card G:ℝ)⁻¹
  have orbit : ((q:ℂ) • ∑ y, translate U y ρ) = Matrix.diagonal (fun i => (b i:ℂ)) := by
    simpa [q,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum] using! href
  let support (x : ℝ) : ℝ := if x=0 then 0 else 1
  have localEq (i : d) : f (b i)*(b i:ℂ)*star (f (b i)) = (support (b i):ℂ) := by
    by_cases h : b i=0
    · simp [h,support]
    · rw [show f (b i)*(b i:ℂ)*star (f (b i)) = (b i:ℂ)*(f (b i)*star (f (b i))) by ring]
      rw [show f (b i)*star (f (b i)) = (Complex.normSq (f (b i)):ℂ) from Complex.mul_conj _,
        Complex.normSq_eq_norm_sq,radius _ (lt_of_le_of_ne (hb i) (Ne.symm h))]
      simp [support,h]
  have traceEq : (ρ*F*Matrix.diagonal (fun i => (b i:ℂ))*Fᴴ).trace =
      ∑ i, ρ i i*(support (b i):ℂ) := by
    simp only [F,Matrix.diagonal_conjTranspose,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
    apply sum_congr rfl
    intro i _
    change ρ i i*f (b i)*(b i:ℂ)*star (f (b i)) = _
    rw [←localEq i]
    ring
  have finalSum : (∑ i, (b i:ℂ)*(support (b i):ℂ))=1 := by
    have each (i) : (b i:ℂ)*(support (b i):ℂ)=(b i:ℂ) := by by_cases h : b i=0 <;> simp [support,h]
    simp only [each,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  calc
    _ = (ρ*F*((q:ℂ) • ∑ y,translate U y ρ)*Fᴴ).trace.re := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_smul,
        Matrix.trace_sum,smul_eq_mul,Complex.re_ofReal_mul, Complex.re_sum,q]
    _ = 1 := by rw [orbit,traceEq,spectral_mass U act ρ b href support, finalSum, Complex.one_re]

/-- The Bernoulli sum of masked purities is positive for a normalized
input, without a full-rank hypothesis. -/
theorem phase_budget_pos {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0<K) (hη : 0<η) (hη' : η<1) :
    0 < ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by
  have unit : ρ.trace=1 := by
    rw [← (KrausChannel.uniformUnitary U).trace_map ρ,href,Matrix.trace_diagonal,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  let a : DensityMatrix d := ⟨ρ,hρ,unit⟩
  apply sum_pos _ univ_nonempty
  intro t _
  refine mul_pos (prod_pos fun i _ => by cases t i <;> simp [hη, sub_pos.mpr hη']) (mul_pos (pow_pos (inv_pos.mpr hK) _) ?_)
  let σ := (MaskAction.conditionalChannel (fun i => decide (i ∈ trueSites t)) U).output a
  change 0 < (σ.matrix*σ.matrix).trace.re
  rw [σ.trace_square_eq_purity,Complex.ofReal_re]
  exact σ.purity_pos

/-- Arithmetic Hilbert--Schmidt bounds for the two diagonal phase
placements give both strip norms of the same physical orbit. -/
theorem trace_boundary {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let D (z : ℂ) := Matrix.diagonal (fun i => diagFlow z (b i))
    let q := (Fintype.card (Fin m → ZMod p):ℝ)⁻¹
    let F (z : ℂ) := ∑ y, (q:ℂ)*Complex.exp (z*((Real.log (phaseWeight p η K y)):ℂ))*
      (ρ*D z*translate U y ρ*D z).trace
    let A := ∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
    (∀ z : ℂ, z.re=0 → ‖F z‖ ≤ 1) ∧ (∀ z : ℂ, z.re=1 → ‖F z‖ ≤ A) := by
  intro D q F A
  let w := phaseWeight (m:=m) p η K
  let R y := translate U y ρ
  have posw (y) : 0 < w y := by
    apply prod_pos
    intro i _
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hη') (mul_nonneg hη.le (by split <;> positivity))
  have qp : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hR (y) : (R y).PosSemidef := hρ.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
  let V (z : ℂ) (y) := (ρ*D z*R y*(D z)ᴴ).trace.re
  let W (z : ℂ) (y) := (ρ*(D z)ᴴ*R y*D z).trace.re
  have both (z : ℂ) (a : (Fin m → ZMod p) → ℝ) {bound : ℝ}
      (weight : ∀ y, ‖Complex.exp (z*((Real.log (w y)):ℂ))‖ = a y)
      (v : q*∑ y, a y*V z y ≤ bound) (v' : q*∑ y, a y*W z y ≤ bound) : ‖F z‖ ≤ bound := by
    have each (y) : ‖(q:ℂ)*Complex.exp (z*((Real.log (w y)):ℂ))*
        (ρ*D z*R y*D z).trace‖ ≤ (q*(a y*V z y)+q*(a y*W z y))/2 := by
      simp only [norm_mul,weight,Complex.norm_real,Real.norm_of_nonneg qp]
      have scaled := mul_le_mul_of_nonneg_left (trace_phase_cs ρ (R y) (D z) hρ (hR y))
        (mul_nonneg qp (show 0 ≤ a y by rw [←weight y]; exact norm_nonneg _))
      change q * a y * _ ≤ q*a y*((V z y+W z y)/2) at scaled
      linarith only [scaled]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (s:=univ) (fun y _ => each y)).trans ?_
    rw [←sum_div,sum_add_distrib,←mul_sum,←mul_sum]
    linarith only [v,v']
  have con (z : ℂ) : (D z)ᴴ = Matrix.diagonal (fun i => star (diagFlow z (b i))) :=
    Matrix.diagonal_conjTranspose _
  constructor
  · intro z hz
    have normLeft (x : ℝ) (hx : 0 < x) : ‖diagFlow z x‖^2 = x⁻¹ := by
      rw [norm_flow,hz,zero_mul,Real.exp_zero,mul_one,inv_pow,Real.sq_sqrt hx.le]
    have v := left_average U (translate_add U hmul) ρ b hb mass href (diagFlow z) normLeft
    have v' := left_average U (translate_add U hmul) ρ b hb mass href (fun x => star (diagFlow z x))
      (fun x hx => by simpa only [norm_star] using! normLeft x hx)
    apply both z (fun _ => 1)
    · intro y
      rw [Complex.norm_exp,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,hz,zero_mul,Real.exp_zero]
    · simpa only [one_mul,V,D,q,R] using! v.le
    · simp only [one_mul,W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'.le
  · intro z hz
    have v := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (diagFlow z) (right_flow hz)
    have v' := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (fun x => star (diagFlow z x))
      (fun x => by simpa only [norm_star] using! right_flow hz x)
    apply both z w
    · intro y
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hz,one_mul,
        Real.exp_log (posw y)]
    · exact v
    · simp only [W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltLaw -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- The expected logarithmic weight uses only the one-coordinate marginals. -/
theorem log_weight_mean (μ : V → ℝ) (G : Fin m → ℝ) {K η : ℝ}
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η < 1) (mass : ∑ y, μ y = 1)
    (marginal : ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j / p) :
    ∑ y, μ y * Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      Real.log 2 * ∑ j, gain p η K⁻¹ (G j) := by
  let a := 1-η
  let v := a+η*((p:ℝ)/K)
  have ha := sub_pos.mpr hη'
  have hv : 0 < v := add_pos_of_pos_of_nonneg ha (mul_nonneg hη (div_nonneg (Nat.cast_nonneg _) hK.le))
  have valEq (y : V) (j : Fin m) : (1-η+η*(if y j=0 then (p:ℝ)/K else 0)) =
      if y j=0 then v else a := by split_ifs <;> simp [a,v]
  have entry (y : V) (j : Fin m) :
      μ y*Real.log (if y j=0 then v else a) =
        μ y*Real.log a + (if y j=0 then μ y else 0)*Real.log (v/a) := by
    by_cases h : y j = 0
    · rw [if_pos h, if_pos h, Real.log_div hv.ne' (show a ≠ 0 from ha.ne')]
      ring
    · rw [if_neg h, if_neg h, zero_mul, add_zero]
  have eq (y : V) : Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      ∑ j, Real.log (if y j=0 then v else a) := by
    simp_rw [valEq]
    exact Real.log_prod (fun j _ => by split_ifs <;> positivity)
  simp_rw [eq, Finset.mul_sum, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_add_distrib, ←sum_mul, ←sum_mul, mass, one_mul, marginal]
  dsimp only [gain,Real.logb]
  rw [show 1-η+η*(p:ℝ)*K⁻¹ = v by dsimp [v,a]; ring]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rfl

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

/-- The normalized whitened collision law realizes all the singleton collision
scores for the same physical twirl, including a singular reference spectrum. -/
theorem collision_marginals (U : V → unitary Mat)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat)*(U z : Mat) = c • (U (y+z) : Mat))
    (ρ : Mat) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ))) :
    let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ):ℂ))
    let μ (y : V) := (Fintype.card V : ℝ)⁻¹ * (ρ * Z * translate U y ρ * Z).trace.re
    (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j=0 then μ y else 0) =
      relativeSquare b ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ)/p := by
  classical
  intro Z μ
  let f (u : ℝ) := (Real.sqrt (Real.sqrt u))⁻¹
  let F := Matrix.diagonal (fun i => (f (b i) : ℂ))
  let X := F*ρ*F
  have hF : F*F = Z := by
    rw [show F*F = Matrix.diagonal (fun i => (f (b i):ℂ)*(f (b i):ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    rw [←Complex.ofReal_mul, ←sq]
    simp only [f,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have filtered (y : V) : translate U y X = F*translate U y ρ*F := by
    have h := bin_filter_map U (translate_add U hm) ρ b href f (fun _ : Unit => y) ρ
    simpa [X,F,translate,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map] using! h
  have weight (y : V) : (Fintype.card V : ℝ)⁻¹ * (X*translate U y X).trace.re = μ y := by
    dsimp only [μ]
    rw [filtered]
    have rot : (X*(F*translate U y ρ*F)).trace = (ρ*Z*translate U y ρ*Z).trace := by
      calc
        _ = (F*(ρ*(F*F)*translate U y ρ*F)).trace := by dsimp only [X]; congr 1; noncomm_ring
        _ = _ := by rw [Matrix.trace_mul_comm, ←hF]; congr 1; noncomm_ring
    rw [rot]
  have square (P : V → unitary Mat)
      (hP : ∀ y z M, translate P y (translate P z M) = translate P (y+z) M) :
      let Y := (KrausChannel.uniformUnitary P).map X
      (Y*Y).trace.re = ∑ y, (Fintype.card V : ℝ)⁻¹ *(X*translate P y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square P hP X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc
  have norm := square U (translate_add U hm)
  dsimp only at norm
  simp_rw [weight] at norm
  have full := bin_filter_map U (translate_add U hm) ρ b href f id ρ
  change (KrausChannel.uniformUnitary U).map X = F*(KrausChannel.uniformUnitary U).map ρ*F at full
  rw [full,href] at norm
  have root4 (i : d) : (Real.sqrt (Real.sqrt (b i)))^4 = b i := by
    calc _ = ((Real.sqrt (Real.sqrt (b i)))^2)^2 := by ring
         _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hb i)]
  have each (i : d) : (f (b i)*b i*f (b i))*(f (b i)*b i*f (b i)) = b i := by
    by_cases hz : b i = 0
    · simp [f,hz]
    have pos := Real.sqrt_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (hb i) (Ne.symm hz)))
    dsimp only [f]
    field_simp [pos.ne']
    nlinarith only [root4 i, congrArg (b i * ·) (root4 i)]
  simp only [F,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,
    ←Complex.ofReal_mul,Complex.ofReal_re,each,mass] at norm
  refine ⟨norm.symm,?_⟩
  intro j
  let A : Finset (Fin m) := {j}
  let T := fun i => decide (i ∈ A)
  let U' (y : V) := U (MaskAction.erase T y)
  have add (y z : V) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i
    cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : V) (M : Mat) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hm _ _ _).trans (congrArg (fun x => translate U x M) (add y z).symm)
  have m := square U' act
  dsimp only at m
  change _ = ∑ y, (Fintype.card V : ℝ)⁻¹ * (X * translate U (MaskAction.erase T y) X).trace.re at m
  simp_rw [weight] at m
  rw [show (∑ y, μ (MaskAction.erase T y)) = p * ∑ y, if y j=0 then μ y else 0 by
    simpa [T,A] using! erase_sum A μ] at m
  have fil := bin_filter_map U (translate_add U hm) ρ b href f (MaskAction.erase T) ρ
  change (KrausChannel.uniformUnitary U').map X = F*(MaskAction.conditionalChannel T U).map ρ*F at fil
  rw [fil] at m
  exact (eq_div_iff (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)).mpr ((mul_comm ..).trans m.symm)

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltPolynomial -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ

private def invRoot (x : ℝ) : ℂ := ((Real.sqrt x)⁻¹ : ℝ)
private def logRoot (x : ℝ) : ℝ := Real.log x / 2

/-- Entries of the orbit correlation with the inverse square root on its support. -/
def orbitCoeff (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ) (a : Y × d × d) : ℂ :=
  q * R a.1 a.2.2 a.2.1 *
    (X a.2.1 a.2.2 * invRoot (b a.2.1) * invRoot (b a.2.2))

def orbitExponent (w : Y → ℝ) (b : d → ℝ) (a : Y × d × d) : ℝ :=
  Real.log (w a.1) + logRoot (b a.2.1) + logRoot (b a.2.2)

private theorem average_kernel (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (k : d → d → ℂ) :
    (∑ y, ∑ i, ∑ j, (q : ℂ)*R y j i*k i j) = ∑ i, (b i : ℂ)*k i i := by
  classical
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, Matrix.diagonal (fun i => (b i : ℂ)) j i * k i j := by
      apply sum_congr rfl
      intro j _
      rw [←sum_mul,←mul_sum,avg]
    _ = _ := by simp [Matrix.diagonal]

private theorem root_support {x : ℝ} (hx : 0 ≤ x) :
    (x:ℂ) * invRoot x * invRoot x = (if x = 0 then 0 else 1 : ℂ) := by
  by_cases h : x = 0
  · simp [h,invRoot]
  rw [if_neg h]
  dsimp [invRoot]
  norm_cast
  have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm h))).ne'
  field_simp [hs]
  exact (Real.sq_sqrt hx).symm

theorem orbit_polynomial_zero (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    ∑ a, orbitCoeff X R q b a = 1 := by
  simp only [Fintype.sum_prod_type,orbitCoeff,average_kernel R q b avg]
  let f (x : ℝ) : ℝ := if x = 0 then 0 else 1
  have sf (i : d) : (b i : ℂ)*(X i i*invRoot (b i)*invRoot (b i)) =
      X i i*(f (b i):ℂ) := by
    rw [show (b i : ℂ)*(X i i*invRoot (b i)*invRoot (b i)) =
      X i i*((b i : ℂ)*invRoot (b i)*invRoot (b i)) by ring,root_support (hb i)]
    by_cases hi : b i = 0 <;> simp [f,hi]
  rw [sum_congr rfl fun i _ => sf i,geom f]
  norm_cast
  convert! mass using 1
  exact sum_congr rfl fun i _ => by by_cases hi : b i = 0 <;> simp [f,hi]

/-- The logarithmic derivative is the orbit mean of log w plus the reference entropy term. -/
theorem orbit_polynomial_derivative (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (w : Y → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    let Z := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
    (∑ a, orbitCoeff X R q b a * (orbitExponent w b a : ℂ)).re =
      (∑ y, (q*(X*Z*R y*Z).trace.re)*Real.log (w y)) + ∑ i, b i*Real.log (b i) := by
  intro Z
  let k (i j : d) : ℂ := X i j * invRoot (b i) * invRoot (b j)
  let l (i j : d) : ℂ := k i j * ((logRoot (b i) + logRoot (b j) : ℝ) : ℂ)
  let s (y : Y) (i j : d) : ℂ := (q:ℂ)*R y j i*k i j
  have split (a : Y×d×d) : orbitCoeff X R q b a*(orbitExponent w b a:ℂ) =
      s a.1 a.2.1 a.2.2*(Real.log (w a.1):ℂ) + q*R a.1 a.2.2 a.2.1*l a.2.1 a.2.2 := by
    dsimp only [orbitCoeff,orbitExponent,s,l,k]; push_cast; ring
  have weighted (y : Y) : (∑ i, ∑ j, s y i j) = (q:ℂ)*(X*Z*R y*Z).trace := by
    rw [trace_diagonal_pair]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [s,k,invRoot]; ring
  have spectral (i : d) : (b i : ℂ)*l i i = X i i * (Real.log (b i) : ℂ) := by
    calc
      _ = X i i * (((b i:ℂ)*invRoot (b i)*invRoot (b i))*(Real.log (b i):ℂ)) := by
        dsimp [l,k,logRoot]; push_cast; ring
      _ = _ := by rw [root_support (hb i)]; split_ifs with h <;> simp [*]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  simp_rw [←Finset.sum_mul,weighted]
  rw [average_kernel R q b avg l,sum_congr rfl fun i _ => spectral i,geom Real.log]
  simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

/-- Writing the exponential polynomial as a displaced-state trace at every point of the strip. -/
theorem orbit_polynomial_value (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (w : Y → ℝ) (z : ℂ) :
    let D := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) *
      Complex.exp (z * ((Real.log (b i)/2 : ℝ) : ℂ)))
    (∑ a, orbitCoeff X R q b a * Complex.exp (z*(orbitExponent w b a:ℂ))) =
      ∑ y, (q:ℂ)*Complex.exp (z*(Real.log (w y):ℂ))*(X*D*R y*D).trace := by
  intro D
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [trace_diagonal_pair]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [orbitCoeff,orbitExponent,logRoot,invRoot]
  simp only [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltCore -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Finset Channels
open scoped Matrix MatrixOrder ComplexOrder

/-- The physical collision gain for any finite projective displacement system in a
diagonal basis for the fully twirled state. The state may have zero eigenvalues. -/
theorem diagonal_core_gain {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
      ∑ j, gain p η K⁻¹ (relativeSquare b ((MaskAction.conditionalChannel
        (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t *
        (K⁻¹^(trueSites t).card * (D * maskScore U ρ (trueSites t)))) := by
  classical
  let q := (Fintype.card (Fin m → ZMod p) : ℝ)⁻¹
  let R (y : Fin m → ZMod p) := translate U y ρ
  let w := phaseWeight (m:=m) p η K
  let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
  let μ (y : Fin m → ZMod p) := q*(ρ*Z*R y*Z).trace.re
  let G (j : Fin m) := relativeSquare b ((MaskAction.conditionalChannel
    (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)
  let A := ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
  have avg (i j : d) : (q:ℂ) * ∑ y, R y i j = Matrix.diagonal (fun i => (b i:ℂ)) i j := by
    simpa only [q,R,Complex.ofReal_inv,Complex.ofReal_natCast] using! average_entry U ρ b href i j
  have geom := spectral_mass U (Collision.translate_add U hmul) ρ b href
  have normal := orbit_polynomial_zero ρ R q b hb mass avg geom
  have der := orbit_polynomial_derivative ρ R q b hb w avg geom
  change (∑ a, orbitCoeff ρ R q b a * (orbitExponent w b a : ℂ)).re =
    (∑ y, μ y * Real.log (w y)) + ∑ i, b i*Real.log (b i) at der
  have marg := collision_marginals U hmul ρ b hb mass href
  change (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j/p at marg
  have mean := log_weight_mean μ G hK hη.le hη' marg.1 marg.2
  change (∑ y, μ y * Real.log (w y)) = Real.log 2 * ∑ j, gain p η K⁻¹ (G j) at mean
  have edges := trace_boundary U hmul ρ hρ b hb mass href K η hK hη hη'
  have hA : 0 < A := phase_budget_pos U ρ hρ b mass href K η hK hη hη'
  have bounded := log_gain_of_boundary (orbitCoeff ρ R q b) (orbitExponent w b) normal hA
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.1 z hz)
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.2 z hz)
  rw [der,mean] at bounded
  have factor : (∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card *
      (D * maskScore U ρ (trueSites t)))) = D*A := by
    dsimp only [A]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [factor,Real.logb,Real.log_mul hD.ne' hA.ne']
  change (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
    ∑ j, gain p η K⁻¹ (G j) ≤ _
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right log2).mp
  rw [add_mul,div_mul_cancel₀ _ log2.ne',div_mul_cancel₀ _ log2.ne']
  linarith only [bounded,mul_comm (∑ j, gain p η K⁻¹ (G j)) (Real.log 2)]
end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltLocal -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Entropy Affinity Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- Evaluating the exact stationary log ratio at η=x/√p. The conditions
η≤x and kη≤x hold for k=floor √p. -/
theorem stationary_ratio_near {k l x η δ : ℝ} (hk : 0 < k)
    (hl : 1/2 ≤ l) (hl' : l ≤ 0.51) (hx : 0 < x) (hx' : x ≤ 1/8)
    (hη : 0 < η) (ηx : η ≤ x) (kη : k*η ≤ x) (hδ : δ ≤ η*x) :
    k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η))
      ≤ 1+7*x := by
  let a := 1 + ((1-l)/l)*η
  let L := Real.log (1+k*η/a)
  have lpos : 0 < l := by linarith
  have wpos : 0 < 1-l := by linarith
  have ratio : (1-l)/l ≤ 1 := (div_le_iff₀ lpos).mpr (by linarith)
  have ap : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg wpos.le lpos.le) hη.le)
  have aub : a ≤ 1+η := by
    dsimp [a]; linarith only [mul_le_mul_of_nonneg_right ratio hη.le]
  have lp : 0 < L := Real.log_pos (lt_add_of_pos_right _ (div_pos (mul_pos hk hη) ap))
  have gap : 0 < 1-η := by linarith
  have logbound : -Real.log (1-η) ≤ η*(1+2*η) := by
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr gap)
    rw [Real.log_inv] at t
    apply t.trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ gap]
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 1-2*η by linarith)]
  have delta : Real.log 2*δ/(1-l) ≤ 2*η*x := by
    apply (div_le_iff₀ wpos).mpr
    calc
      _ ≤ Real.log 2*(η*x) := mul_le_mul_of_nonneg_left hδ (Real.log_pos (by norm_num)).le
      _ ≤ 2*η*x*(1-l) := by
        have lt : Real.log 2 ≤ 2*(1-l) := by linarith only [hl',Real.log_two_lt_d9]
        nlinarith only [mul_le_mul_of_nonneg_right lt (mul_nonneg hη.le hx.le)]
  have num : -Real.log (1-η)+Real.log 2*δ/(1-l) ≤ η*(1+4*x) := by
    nlinarith only [delta,logbound,mul_le_mul_of_nonneg_left ηx hη.le]
  have aval : 0 < a+k*η := add_pos ap (mul_pos hk hη)
  have scale : k*η ≤ L*(1+2*x) := by
    have lower := Real.one_sub_inv_le_log_of_pos (show 0 < 1+k*η/a by positivity)
    have eq : 1-(1+k*η/a)⁻¹ = k*η/(a+k*η) := by
      rw [one_add_div ap.ne',inv_div]
      field_simp [aval.ne']; ring
    rw [eq,div_le_iff₀ aval] at lower
    exact lower.trans (mul_le_mul_of_nonneg_left (by linarith only [aub,ηx,kη]) lp.le)
  change k*_ / L ≤ _
  rw [div_le_iff₀ lp]
  calc
    _ ≤ k*(η*(1+4*x)) := mul_le_mul_of_nonneg_left num hk.le
    _ = k*η*(1+4*x) := by ring
    _ ≤ L*(1+2*x)*(1+4*x) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ (1+7*x)*L := by
      have := mul_nonneg hx.le (show 0 ≤ 1-8*x by linarith only [hx'])
      nlinarith only [mul_nonneg lp.le this]

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltOmitted -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open SMFiniteBin Entropy Affinity SMBinWidth PhysicalSprinkling MaskDerivative Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The omitted-site law turns the relative entropy in bits into the derivative
of the normalized mask deficit of the same physical input. -/
theorem omitted_slope (P : System p m d) (ρ : DensityMatrix d) (hm : 0 < m)
    {l : ℝ} (hl : l < 1) :
    let a := fun j : (Fin m → Bool) × Fin m => state P ρ (Function.update j.1 j.2 true)
    let b := fun j : (Fin m → Bool) × Fin m => state P ρ j.1
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    (∑ j, omittedWeight l j*(relativeEntropy (a j) (b j)/Real.log 2)) = deriv h l := by
  intro a b h
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have wpos := sub_pos.mpr hl
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have tangent : deriv h l = deriv (mean (deficit P ρ)) l / ((m:ℝ)*Real.log 2) :=
    (((mean_hasDerivAt (deficit P ρ) l).differentiableAt.hasDerivAt).div_const _).deriv
  let d' (T : Fin m → Bool) (i : Fin m) := deficit P ρ (Function.update T i true)-deficit P ρ T
  have derive := eligible_slope (deficit P ρ) l
  have terms (T : Fin m → Bool) (i : Fin m) :
      omittedWeight l (T,i)*(relativeEntropy (a (T,i)) (b (T,i))/Real.log 2) =
      (Tilt.maskMass l T*(if T i then 0 else d' T i))/((m:ℝ)*(1-l)*Real.log 2) := by
    cases hb : T i
    · simp only [omittedWeight, hb, Bool.false_eq_true, if_false, a, b,
        eligible_identity P ρ T i hb, d']
      field_simp [mpos.ne', wpos.ne', logpos.ne']
    · simp [omittedWeight, hb]
  rw [Fintype.sum_prod_type]
  simp_rw [terms]
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  change mean (fun T => ∑ i, if T i then 0 else d' T i) l / _ = _
  rw [derive,tangent]
  field_simp [mpos.ne', wpos.ne', logpos.ne']

/-- Replacing the sum over sites with any enumeration of the complement
recovers the normalized Bernoulli law used in the finite tilt inequality. -/
theorem omitted_average {m : ℕ} (l : ℝ) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ Collision.trueSites T})
    (f : ((Fin m → Bool) × Fin m) → ℝ) :
    (∑ j, omittedWeight l j * f j) =
      ((∑ T, Tilt.maskMass l T * ∑ j, f (T, ((e T) j).val))/(m:ℝ))/(1-l) := by
  classical
  have each (T : Fin m → Bool) (i : Fin m) : omittedWeight l (T,i)*f (T,i) =
      Tilt.maskMass l T * (if i ∈ Collision.trueSites T then 0 else f (T,i)) / ((m:ℝ)*(1-l)) := by
    cases h : T i <;> simp [omittedWeight,Collision.trueSites,h,div_mul_eq_mul_div]
  have count (T : Fin m → Bool) : (∑ i, if i ∈ Collision.trueSites T then 0 else f (T,i)) =
      ∑ j, f (T,((e T) j).val) := by
    calc
      _ = ∑ i : {i : Fin m // i ∉ Collision.trueSites T}, f (T,i.val) := by
        calc
          _ = ∑ i ∈ univ.filter (fun i => i ∉ Collision.trueSites T), f (T,i) := by
            rw [Finset.sum_filter]; simp only [ite_not]
          _ = _ := Finset.sum_subtype _ (fun _ => by simp) _
      _ = _ := ((e T).sum_comp (fun i => f (T,i.val))).symm
  rw [Fintype.sum_prod_type]
  simp_rw [each]
  simp only [←Finset.sum_div, ←Finset.mul_sum, count, div_div]

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltPhysical -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Channels Entropy NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

private theorem twirl_gain {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * (U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
    (Real.log D - b.vonNeumann)/Real.log 2 + ∑ j, gain p η K⁻¹ (collision (γ j) b) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card*(D*maskScore U ρ.matrix (trueSites t)))) := by
  classical
  let b := (KrausChannel.uniformUnitary U).output ρ
  let V := Affinity.basis b
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) V
  let U' (y : Fin m → ZMod p) := star V * U y * V
  let X := C.symm ρ.matrix
  have coef (y : Fin m → ZMod p) : (U' y : Matrix d d ℂ) = C.symm (U y : Matrix d d ℂ) := rfl
  have hX : X.PosSemidef := by
    change ((V : Matrix d d ℂ)ᴴ*ρ.matrix*(V : Matrix d d ℂ)).PosSemidef
    exact ρ.positive.conjTranspose_mul_mul_same _
  have mul (y z : Fin m → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U' y : Matrix d d ℂ) * (U' z : Matrix d d ℂ) = c • (U' (y+z) : Matrix d d ℂ) := by
    obtain ⟨c,hc,he⟩ := hm y z
    refine ⟨c,hc,?_⟩
    rw [coef,coef,coef,← map_mul,he,map_smul]
  have cov (g : (Fin m → ZMod p) → (Fin m → ZMod p)) :
      (KrausChannel.uniformUnitary (fun x => U' (g x))).map X =
      C.symm ((KrausChannel.uniformUnitary (fun x => U (g x))).map ρ.matrix) := by
    simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,map_sum,map_smul,map_mul,coef,X,
      ← Matrix.star_eq_conjTranspose,map_star]
  have bc : C (Matrix.diagonal (fun i => (b.weights i:ℂ))) = b.matrix :=
    Affinity.spectral_weights b
  have ref : (KrausChannel.uniformUnitary U').map X = Matrix.diagonal (fun i => (b.weights i:ℂ)) := by
    have h0 := cov id
    change (KrausChannel.uniformUnitary U').map X = C.symm b.matrix at h0
    rwa [← bc,C.symm_apply_apply] at h0
  let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
  have cmask (A : Finset (Fin m)) :
      (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U').map X =
      C.symm ((MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map ρ.matrix) :=
    cov (MaskAction.erase (fun i => decide (i ∈ A)))
  have tr (A : Matrix d d ℂ) : (C.symm A).trace = A.trace := by
    change (((V : Matrix d d ℂ)ᴴ * A) * (V : Matrix d d ℂ)).trace = _
    have cancel : (V : Matrix d d ℂ)*(V : Matrix d d ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
    rw [Matrix.trace_mul_cycle,cancel,Matrix.one_mul]
  have mscore (A : Finset (Fin m)) : maskScore U' X A = maskScore U ρ.matrix A := by
    dsimp only [maskScore]
    rw [cmask,←map_mul,tr]
  have eq (j : Fin m) : relativeSquare b.weights
      ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U').map X) =
      Affinity.collision (γ j) b := by
    rw [cmask]
    exact collision_in_eigenbasis (γ j) b
  have H := diagonal_core_gain U' mul X hX b.weights b.weights_nonneg b.weights_sum ref D K η hD hK hη hη'
  simp_rw [eq, mscore] at H
  simpa only [DensityMatrix.vonNeumann, Entropy.shannon, sub_neg_eq_add] using! H

/-- The fixed-mask collision gain (S15) on a physical channel. The omitted
coordinates may be enumerated in any order and the input can have any rank. -/
theorem fixed_mask_gain {p m r : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d)*(U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (T : Fin m → Bool) (e : Fin r ≃ {i : Fin m // i ∉ trueSites T})
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) : FixedMaskGain U ρ T e K η := by
  let S := trueSites T
  let D := (Fintype.card d : ℝ)
  classical
  let V (y : Fin r → ZMod p) := U (ExteriorTwirl.extend S e y)
  have mv (y z : Fin r → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (V y : Matrix d d ℂ) * (V z : Matrix d d ℂ) = c • (V (y+z) : Matrix d d ℂ) := by
    simpa only [V,ExteriorTwirl.extend_add] using! hm (ExteriorTwirl.extend S e y) (ExteriorTwirl.extend S e z)
  have lifted (t : Fin r → Bool) : (MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ =
      (MaskAction.conditionalChannel t V).output ρ :=
    Entropy.DensityMatrix.ext (ExteriorTwirl.conditional_map S e U t ρ.matrix)
  let z : Fin r → Bool := fun _ => false
  have emptyMask : ExteriorTwirl.liftMask S e z = (fun i => decide (i ∈ S)) := by
    funext i
    by_cases h : i ∈ S <;> simp [ExteriorTwirl.liftMask,z,h]
  have v0 : MaskAction.conditionalChannel z V = KrausChannel.uniformUnitary V := by
    have he (y : Fin r → ZMod p) : MaskAction.erase z y = y := by ext i; simp [MaskAction.erase,z]
    simp [MaskAction.conditionalChannel,he]
  have base : (KrausChannel.uniformUnitary V).output ρ = coreState U ρ S := by
    simpa only [v0,emptyMask,coreState] using! (lifted z).symm
  have insertMask (j : Fin r) :
      ExteriorTwirl.liftMask S e (fun k => decide (k ∈ ({j}:Finset (Fin r)))) =
        (fun i => decide (i ∈ insert (e j).val S)) := by
    funext i
    by_cases h : i ∈ S
    · simp [ExteriorTwirl.liftMask,h]
    · have eq : e.symm ⟨i,h⟩ = j ↔ i = (e j).val := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext_iff
      simp [ExteriorTwirl.liftMask,h,eq]
  have adj (j : Fin r) : (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin r)))) V).output ρ =
      coreState U ρ (insert (e j).val S) := by
    simpa only [coreState,insertMask] using! (lifted (fun k => decide (k ∈ ({j}:Finset (Fin r))))).symm
  have score (t : Fin r → Bool) : maskScore V ρ.matrix (trueSites t) =
      ((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity := by
    have hmask : (fun i => decide (i ∈ Finset.univ.filter (fun k => t k = true))) = t := by
      funext i
      cases h : t i <;> simp [h]
    dsimp only [maskScore, trueSites]
    rw [hmask,lifted]
    have h1 := congrArg Complex.re ((MaskAction.conditionalChannel t V).output ρ).trace_square_eq_purity
    exact h1
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have bound := twirl_gain V mv ρ D K η hD hK hη hη'
  dsimp only at bound
  simp_rw [base, adj, score] at bound
  exact bound

/-- The finite original-mask tilt (S16). A single radial Weyl moment
of the input controls its actual neighboring conditional states. -/
theorem original_mask_tilt {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (S : PhysicalSprinkling.System p m d)
    (ρ : DensityMatrix d) (hm : 0 < m) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ trueSites T})
    {k u l η slack : ℝ} (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (rate : (p:ℝ)/k = 1 + ((p:ℝ)-1)*u)
    (contact : l = u*((p:ℝ)/k)/(1+((p:ℝ)-1)*u^2))
    (radial : ∑ v, u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*S.W v).trace ≤
      Real.exp ((m:ℝ)*(Real.log 2 * slack + Real.log (1+((p:ℝ)-1)*u^2)/2))) :
    let f := fun T => (Real.log (Fintype.card d)-(coreState S.U ρ (trueSites T)).vonNeumann)/Real.log 2
    let deficit := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2 + slack -
      (∑ T, Tilt.maskMass l T * f T)/m
    let G := fun T (j : Fin (r T)) => collision
      (coreState S.U ρ (insert ((e T) j).val (trueSites T))) (coreState S.U ρ (trueSites T))
    ((∑ T, Tilt.maskMass l T * ∑ j, k*G T j/p) / m)/(1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*deficit/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  apply original_mask_tilt_of_fixed_gain S ρ hm r e hk hu hu1 hl hl1 hη hη' rate contact radial
  intro T
  have hη1 : η < 1 := by linarith only [hη']
  have hμpos := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have hμ1 : l+(1-l)*η < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)]
  exact fixed_mask_gain S.U S.mul ρ T (e T) _ η (reciprocalTilt_pos hu hu1 hμpos hμ1) hη hη1

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMPhysicalSecants -/
noncomputable section
namespace Nonadditivity.SMPhysicalSecants

open Entropy Contact NonadditiveSingleWeight MaskDerivative PhysicalSprinkling Finset

variable {p N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fact p.Prime] in
/-- Evaluating the Bernoulli tilt at the physical retention probability gives
the exact affine term in the contact bound. -/
private theorem contact_identity (Q : QualitativeParameters.Bounds p) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1) :
    binaryKL v Q.u + Real.log (1+Q.k*Q.u^2)/2 =
      v*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + binaryKL v Q.l := by
  have hl : 0 < Q.l := by linarith [Q.retention_lo]
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have hcost : 0 < 1+Q.k*Q.u^2 := by nlinarith [mul_nonneg Q.kpos.le (sq_nonneg Q.u)]
  have ratio : (1-Q.l)/(1-Q.u) = 1/(1+Q.k*Q.u^2) := by
    rw [div_eq_div_iff (sub_pos.mpr Q.u_lt_one).ne' hcost.ne', sub_mul, Q.contact,
      div_mul_cancel₀ _ hcost.ne']
    ring
  have tilt := tilt_kl Q.u_pos Q.u_lt_one hl hl' hv hv'
  rw [ratio, one_div, Real.log_inv,
    show reciprocalTilt Q.u Q.l = 1+Q.k*Q.u by
      rw [Q.contact, reciprocalTilt_contact Q.k Q.u Q.kpos.le Q.u_pos Q.u_lt_one],
    Q.ratio, ← Q.theta_eq] at tilt
  linarith only [tilt]

/-- The moment hypothesis concerns the given input at the sole weight α.
The output states in the conclusion are the actual conditional Kraus outputs.
The parameter ε is the moment overhead in bits per coordinate. -/
theorem mask_contact (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε v : ℝ} (hv : 0 < v) (hv' : v < 1)
    (radial : (∑ w : Fin N → ZMod p, Q.u^(univ.filter (fun i => w i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W w).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let rate := Real.logb 2 ((p:ℝ)/Q.root)
    let ceiling := Q.l*rate - Real.logb 2 (1+Q.k*Q.u^2)/2 + ε
    mean (deficit P ρ) v / ((N:ℝ)*Real.log 2) ≤
      ceiling+(v-Q.l)*rate + binaryKL v Q.l / Real.log 2 := by
  intro rate ceiling
  have ln2 := Real.log_pos one_lt_two
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have expChange :
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) =
        Real.exp ((N:ℝ)*(Real.log (1+Q.k*Q.u^2)/2+ε*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.logb]
    congr 1
    field_simp
  have bound := radial_upper P ρ Q.k Q.u v (ε*Real.log 2) hv hv' Q.u_pos Q.u_lt_one
    (radial.trans_eq expChange)
  rw [contact_identity Q hv hv'] at bound
  rw [div_le_iff₀ (mul_pos size ln2)]
  dsimp only [ceiling, rate, Real.logb]
  rw [← Q.theta_eq]
  convert! bound using 1
  field_simp
  ring

end Nonadditivity.SMPhysicalSecants

end
end

section

/- CapacityGap.SMWideContact -/
noncomputable section
namespace Nonadditivity.SMFiniteContact
open Contact MaskDerivative PhysicalSprinkling

/-- On the contact interval the curvature of binary relative entropy in bits is
at most 5.84. Subtracting it from the quadratic leaves a convex function with
a horizontal tangent at the reference density. -/
theorem wide_bernoulli_quadratic {v l : ℝ} (hv : v ∈ Set.Icc 0.45 0.55)
    (hl : l ∈ Set.Icc 0.45 0.55) :
    binaryKL v l / Real.log 2 ≤ 2.92*(v-l)^2 := by
  let domain : Set ℝ := Set.Icc 0.45 0.55
  let c := 2.92 * Real.log 2
  let gap (x : ℝ) := c*(x-l)^2 -
    (x*(Real.log x-Real.log l)+(1-x)*(Real.log (1-x)-Real.log (1-l)))
  let slope (x : ℝ) := 2*c*(x-l) -
    ((Real.log x-Real.log l)-(Real.log (1-x)-Real.log (1-l)))
  have derivGap (x : ℝ) (hx : x ∈ domain) : HasDerivAt gap (slope x) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [gap, slope]
    convert! (((hasDerivAt_id x).sub_const l).pow 2 |>.const_mul c).sub
      (((hasDerivAt_id x).mul ((Real.hasDerivAt_log xpos.ne').sub_const _)).add
        (((hasDerivAt_id x).const_sub 1).mul
          ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _))) using 1
    simp [id]
    field_simp
    ring
  have derivSlope (x : ℝ) (hx : x ∈ domain) :
      HasDerivAt slope (2*c - 1/(x*(1-x))) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [slope]
    convert! (((hasDerivAt_id x).sub_const l).const_mul (2*c)).sub
      (((Real.hasDerivAt_log xpos.ne').sub_const _).sub
        ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _)) using 1
    simp [id]
    field_simp
    ring
  have cv : ConvexOn ℝ domain gap := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (derivGap x hx).continuousAt.continuousWithinAt)
      (fun x hx => (derivGap x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (derivSlope x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    obtain ⟨lo, hi⟩ := (interior_subset hx : x ∈ domain)
    have bound : 0.2475 ≤ x*(1-x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < x*(1-x))).2
    dsimp [c]
    nlinarith only [mul_nonneg (show 0 ≤ Real.log 2-0.693 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ x*(1-x) by linarith), bound]
  have flat : HasDerivAt gap 0 l := by simpa [slope] using! derivGap l hl
  have minGap : gap l ≤ gap v := by
    rcases lt_trichotomy l v with h | rfl | h
    · have tangent := cv.le_slope_of_hasDerivAt hl hv h flat
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at tangent
      linarith
    · rfl
    · have tangent := cv.slope_le_of_hasDerivAt hv hl h flat
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at tangent
      linarith
  have vl : 0 < v := by linarith [hv.1]
  have vr : 0 < 1-v := by linarith [hv.2]
  have ll : 0 < l := by linarith [hl.1]
  have lr : 0 < 1-l := by linarith [hl.2]
  rw [div_le_iff₀ (Real.log_pos one_lt_two), binaryKL, Real.log_div vl.ne' ll.ne',
    Real.log_div vr.ne' lr.ne']
  simp [gap,c] at minGap
  linarith only [minGap]

/-- The two finite secants from the contact bound, for any admissible step and any
finite deficit, including zero. Both estimates use the same function and tangent. -/
theorem wide_secants (h : ℝ → ℝ) {l rate ceiling η θ : ℝ}
    (hl : l ∈ Set.Icc (1/2) 0.5001) (hη : 0 < η) (hη' : η ≤ 0.05)
    (hθ : 0 < θ) (hr : l+2*θ ≤ 0.55)
    (cv : ConvexOn ℝ (Set.Icc 0 1) h) (hd : DifferentiableAt ℝ h l)
    (contact : ∀ v ∈ Set.Icc (0.45:ℝ) 0.55,
      h v ≤ ceiling+(v-l)*rate+binaryKL v l/Real.log 2) :
    let δ := ceiling-h l
    rate-2.92*η-δ/η ≤ deriv h l ∧
      h (l+2*θ)-h (l+θ) ≤ θ*rate+11.68*θ^2+δ+θ*(2.92*η+δ/η) := by
  intro δ
  obtain ⟨lo, hi⟩ := hl
  have ll : l ∈ Set.Icc (0.45:ℝ) 0.55 := ⟨by linarith, by linarith⟩
  have mid : l ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have quadratic (v : ℝ) (hv : v ∈ Set.Icc (0.45:ℝ) 0.55) :
      h v ≤ ceiling+(v-l)*rate+2.92*(v-l)^2 :=
    (contact v hv).trans (add_le_add_right (wide_bernoulli_quadratic hv ll) _)
  have left := quadratic (l-η) ⟨by linarith, by linarith⟩
  have leftSlope := cv.slope_le_deriv (x := l-η) ⟨by linarith, by linarith⟩ mid (by linarith) hd
  rw [slope_def_field, show l-(l-η)=η by ring, div_le_iff₀ hη] at leftSlope
  have lower : rate-2.92*η-δ/η ≤ deriv h l := by
    apply (mul_le_mul_iff_of_pos_right hη).mp
    dsimp [δ]
    field_simp
    nlinarith only [left,leftSlope]
  have tangent := cv.deriv_le_slope mid (y := l+θ) ⟨by linarith,by linarith⟩ (by linarith) hd
  rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hθ] at tangent
  have right := quadratic (l+2*θ) ⟨by linarith,hr⟩
  dsimp only [δ] at lower ⊢
  refine ⟨lower,?_⟩
  nlinarith only [right,tangent,mul_le_mul_of_nonneg_left lower hθ.le]

end Nonadditivity.SMFiniteContact

end
end

section

/- CapacityGap.SMWidePhysicalSecants -/
noncomputable section
namespace Nonadditivity.SMPhysicalSecants
open Entropy Contact MaskDerivative PhysicalSprinkling Finset DeterministicCatalogue

theorem wide_mask_secants {p N : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε θ : ℝ} (big : 336 ≤ Q.L) (hθ : 0 < θ) (hθ' : Q.l+2*θ ≤ 0.55)
    (radial : (∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W v).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let h := fun v => mean (deficit P ρ) v / ((N:ℝ)*Real.log 2)
    let W := Real.logb 2 ((p:ℝ)/Q.root)
    let x := ((10^6*Q.L)^4)⁻¹
    let s := sharpShortfall p
    let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
    δ ≤ s → W-2*x ≤ deriv h Q.l ∧
      h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+s+2*θ*x := by
  intro h W x s δ sat
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith
  have scale : 0 ≤ ((N:ℝ)*Real.log 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have raw : ConvexOn ℝ (Set.Icc 0 1) (mean (deficit P ρ)) :=
    MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have convex : ConvexOn ℝ (Set.Icc 0 1) h := by
    simpa only [smul_eq_mul, h, div_eq_inv_mul] using! raw.smul scale
  have pars := QualitativeParameters.wide_channel_parameters Q big
  have hr : 3 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [Q.L_eq] at big
    linarith only [big,Real.log_le_sub_one_of_pos hp]
  have rp : 0 < Real.sqrt p := by linarith
  have xp : 0 < x := by dsimp [x]; positivity
  have xsmall : x ≤ 0.05 := by
    have a : 10 ≤ 10^6*Q.L := by linarith only [big]
    have ap := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) a 4
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0<(10^6*Q.L)^4)).2
    nlinarith only [ap]
  let η := x/Real.sqrt p
  have hη : 0<η := div_pos xp rp
  have small : η ≤ 0.05 := (div_le_self xp.le (by linarith : 1≤Real.sqrt p)).trans xsmall
  have S := SMFiniteContact.wide_secants h (l:=Q.l) (rate:=W)
    (ceiling:=Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε)
    ⟨pars.1,pars.2.1⟩ hη small hθ hθ' convex
    ((mean_hasDerivAt (deficit P ρ) Q.l).div_const _).differentiableAt
    (fun v range => mask_contact P ρ Q hN (by linarith [range.1]) (by linarith [range.2]) radial)
  change W-2.92*η-δ/η ≤ deriv h Q.l ∧
    h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+δ+θ*(2.92*η+δ/η) at S
  have ratio : δ/η ≤ x := by
    apply (div_le_iff₀ hη).2
    apply sat.trans_eq
    dsimp only [s,sharpShortfall,x,η]
    rw [←Q.L_eq]
    simp only [mul_inv,div_eq_mul_inv]
    ring
  have step : 2.92*η ≤ x := by
    change 2.92*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_left hr xp.le,xp]
  refine ⟨by linarith only [S.1,step,ratio],?_⟩
  linarith only [S.2,sat,mul_le_mul_of_nonneg_left (show 2.92*η+δ/η ≤ 2*x by
    linarith only [step,ratio]) hθ.le,mul_assoc θ 2 x,mul_comm θ 2]

end Nonadditivity.SMPhysicalSecants

end
end

section

/- CapacityGap.SMWideTiltBin -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

/-- The actual one-site effects supplied by near-contact collision and divergence.
All averages use the same mask law and the same quantum input. -/
theorem wide_effects_of_means {p m : ℕ} [NeZero p] {d I : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K x ω : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hω : 0 < ω) (hω' : ω ≤ 1)
    (width : 125*x ≤ ω^4)
    (collisionMean : (∑ i, w i * (collision
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ) / K)) ≤ 1+7*x)
    (divergenceMean : Real.logb 2 K-2*x ≤ ∑ i,w i*(relativeEntropy
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ)/Real.log 2)) :
    let original i := MaskAction.conditionalChannel (mask i) S.U
    let restored i := MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    ∃ L : I → Mat d, (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (∑ i, w i*(1-(((restored i).output ρ).matrix * L i).trace.re)) ≤ 3*ω := by
  intro original restored
  let a i := (restored i).output ρ
  let b i := (original i).output ρ
  let τ i := collision (a i) (b i)/K
  let E i := relativeEntropy (a i) (b i)/Real.log 2
  let Δ i := ∑ r, SMBinWidth.pairMass (a i) (b i) r *
    SMBinWidth.defect (SMBinWidth.mismatch (a i) (b i) K r)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have each (i : I) := SMFiniteBin.spectral_defect_bounds (a i) (b i) hK
    (MaskAffinity.adjacent_domination S.U (mask i) (site i) ρ)
  have nonneg : 0 ≤ ∑ i, w i*Δ i := sum_nonneg fun i _ => mul_nonneg (hw i) (each i).1
  have avg : 2*(∑ i, w i*Δ i) ≤ (∑ i,w i*τ i)-1 -
      Real.log 2*((∑ i,w i*E i)-Real.logb 2 K) := by
    have bound (i : I) : 2*Δ i ≤ τ i-1-Real.log 2*(E i-Real.logb 2 K) := by
      have e := (each i).2.1.trans (each i).2.2
      change Δ i ≤ (τ i-1-Real.log 2*(E i-Real.logb 2 K))/2 at e
      linarith only [e]
    calc
      _ = ∑ i,w i*(2*Δ i) := by simp only [mul_left_comm (w _) 2,←mul_sum]
      _ ≤ ∑ i,w i*(τ i-1-Real.log 2*(E i-Real.logb 2 K)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i)
      _ = _ := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm (w _) (Real.log 2),
          ←mul_sum,←sum_mul,hn,one_mul]
  change (∑ i,w i*τ i) ≤ 1+7*x at collisionMean
  change Real.logb 2 K-2*x ≤ ∑ i,w i*E i at divergenceMean
  have small : ∑ i,w i*Δ i ≤ 5*x := by
    nlinarith only [avg,collisionMean,hx,mul_le_mul_of_nonneg_left divergenceMean log2.le,
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hx]
  obtain ⟨L, pack, hit⟩ := SMFiniteBin.original_mask_test S ρ mask site w hw hn hK hω hω'
  change (2:ℝ)^(-ω)*(max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0)^2 ≤
    ∑ i,w i*((a i).matrix*L i).trace.re at hit
  refine ⟨L,pack,?_⟩
  have root : 5*Real.sqrt (∑ i,w i*Δ i) ≤ ω^2 := by
    nlinarith only [Real.sq_sqrt nonneg,Real.sqrt_nonneg (∑ i,w i*Δ i),sq_nonneg ω,small,width,
      sq_nonneg (5*Real.sqrt (∑ i,w i*Δ i)-ω^2)]
  have dv : 5*Real.sqrt (∑ i,w i*Δ i)/ω ≤ ω := (div_le_iff₀ hω).mpr (by nlinarith only [root])
  have tail : 1-ω ≤ max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0 :=
    (sub_le_sub_left dv 1).trans (le_max_left _ _)
  have factor : 1-ω ≤ (2:ℝ)^(-ω) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [Real.add_one_le_exp (Real.log 2 * -ω),
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hω.le]
  have absorb : 1-3*ω ≤ ∑ i,w i*((a i).matrix*L i).trace.re := by
    apply le_trans _ hit
    calc
      _ ≤ (1-ω)*(1-ω)^2 := by nlinarith only [sq_nonneg ω,mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hω')]
      _ ≤ _ := mul_le_mul factor (pow_le_pow_left₀ (sub_nonneg.mpr hω') tail 2) (sq_nonneg _)
        (Real.rpow_nonneg (by norm_num) _)
  change (∑ i,w i*(1-((a i).matrix*L i).trace.re)) ≤ _
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn]
  linarith only [absorb]

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltWideAccuracy -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

/-- Lemma S17 at its specified finite parameters. The rejection bound is
uniform in the joint input and in the number of constituent blocks. -/
theorem wide_original_effects {p m : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p m d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hm : 0 < m) {ε : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (radial : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*P.W v).trace ≤
      (2:ℝ)^((m:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let K := (p:ℝ)/Q.root
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    let δ := Q.l*Real.logb 2 K - Real.logb 2 (1+Q.k*Q.u^2)/2+ε - h Q.l
    let ω := 4/(10^6*Real.log (p:ℝ))
    δ ≤ DeterministicCatalogue.sharpShortfall p →
    ∃ L : ((Fin m → Bool) × Fin m) → Mat d,
      (∀ j, 0 ≤ L j ∧ L j ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (MaskAction.conditionalChannel j.1 P.U).map (L j) ≤ K⁻¹ • (1 : Mat d) ∧
        (MaskAction.conditionalChannel (Function.update j.1 j.2 true) P.U).map (L j) = L j) ∧
      (∑ j, omittedWeight Q.l j*(1-((state P ρ (Function.update j.1 j.2 true)).matrix*L j).trace.re)) ≤ 3*ω := by
  intro K h δ ω sat
  let u := (10^6:ℝ)*Real.log (p:ℝ)
  let x := (u^4)⁻¹
  have u10 : 10 ≤ u := by dsimp only [u]; linarith only [big]
  have up : 0 < u := by linarith
  have hx : 0 < x := inv_pos.mpr (pow_pos up 4)
  have hx' : x ≤ 0.09 := by
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (10:ℝ)) u10 4
    exact (inv_le_iff_one_le_mul₀ (pow_pos up 4)).mpr (by linarith only [hpow])
  have hω : 0 < ω := div_pos (by norm_num) up
  have hω' : ω ≤ 1 := (div_le_iff₀ up).mpr (by linarith)
  have width : 125*x ≤ ω^4 := by
    change 125*(u^4)⁻¹ ≤ (4/u)^4
    rw [div_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg up.le _)
  have margin : δ ≤ x^2/Real.sqrt p := by
    apply sat.trans_eq
    dsimp only [DeterministicCatalogue.sharpShortfall,x,u]
    rw [mul_inv,inv_pow,div_eq_mul_inv]
    ring
  classical
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have root1 := Real.one_le_sqrt.mpr hp1
  have rp : 0 < Real.sqrt p := by linarith
  have floorroot : Q.root ≤ Real.sqrt p := by
    rw [Q.root_eq]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by simpa only [sq] using! Nat.sqrt_le p : (Nat.sqrt p)^2 ≤ p)
  have kpos : 0<K := div_pos (by linarith) Q.root_pos
  let η := x/Real.sqrt p
  have ηp : 0<η := div_pos hx rp
  have ηx : η ≤ x := div_le_self hx.le root1
  have kη : Q.root*η ≤ x := by
    change Q.root*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_right floorroot hx.le]
  have hη' : η≤1/2 := by linarith
  have half : 1/2 ≤ Q.l := by
    rw [Q.l_eq,Q.root_eq]
    exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  have hl : 0 < Q.l := by linarith
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have mass := omitted_probability hm hl.le hl'
  apply wide_effects_of_means P ρ Prod.fst Prod.snd _ mass.1 mass.2 kpos hx.le hω hω' width
  · let r (T : Fin m → Bool) := Fintype.card {i : Fin m // i ∉ trueSites T}
    let e (T : Fin m → Bool) : Fin (r T) ≃ {i : Fin m // i ∉ trueSites T} := (Fintype.equivFin _).symm
    have contact : Q.l = Q.u*((p:ℝ)/Q.root)/(1+((p:ℝ)-1)*Q.u^2) := by
      rw [←Q.ratio,←Q.k_eq,Q.contact]
    have rad : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card*Complex.normSq (ρ.matrix*P.W v).trace ≤
        Real.exp ((m:ℝ)*(Real.log 2*ε+Real.log (1+((p:ℝ)-1)*Q.u^2)/2)) := by
      rw [←Q.k_eq]
      apply radial.trans
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply (Real.exp_le_exp.mpr _)
      dsimp only [Real.logb]
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [h2]
      ring_nf
      exact le_rfl
    have H := original_mask_tilt P ρ hm r e Q.root_pos Q.u_pos Q.u_lt_one hl hl' ηp hη'
      (by rw [←Q.k_eq,←Q.ratio]) contact rad
    have truth (T : Fin m → Bool) : PhysicalSprinkling.bits (trueSites T) = T := by
      funext i; cases h : T i <;> simp [PhysicalSprinkling.bits,trueSites,h]
    have base (T : Fin m → Bool) : coreState P.U ρ (trueSites T) = state P ρ T := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (trueSites T)) P.U).output ρ = _
      rw [truth]; rfl
    have localState (T : Fin m → Bool) (i : Fin m) :
        coreState P.U ρ (insert i (trueSites T)) = state P ρ (Function.update T i true) := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (insert i (trueSites T))) P.U).output ρ = _
      have ins : PhysicalSprinkling.bits (insert i (trueSites T)) = Function.update T i true := by
        funext j
        by_cases eq : j=i
        · subst j; simp [PhysicalSprinkling.bits]
        · simp [PhysicalSprinkling.bits,trueSites,eq,Function.update_of_ne]
      rw [ins]; rfl
    let g (j : (Fin m → Bool) × Fin m) := collision (state P ρ (Function.update j.1 j.2 true)) (state P ρ j.1)/K
    change ∑ j, omittedWeight Q.l j*g j ≤ _
    have norm : ∑ j, omittedWeight Q.l j*g j =
        ((∑ T, Tilt.maskMass Q.l T * ∑ i, Q.root*collision
        (coreState P.U ρ (insert ((e T) i).val (trueSites T)))
        (coreState P.U ρ (trueSites T))/p)/(m:ℝ))/(1-Q.l) := by
      rw [omitted_average Q.l r e]
      simp only [g,localState,base,K,div_div_eq_mul_div]
      congr 2
      exact sum_congr rfl fun T _ => congrArg (Tilt.maskMass Q.l T * ·)
        (sum_congr rfl fun i _ => by ring)
    have deficit_eq :
        Q.l*Real.logb 2 ((p:ℝ)/Q.root) - Real.logb 2 (1+((p:ℝ)-1)*Q.u^2)/2+ε -
        (∑ T,Tilt.maskMass Q.l T*((Real.log (Fintype.card d)-
          (coreState P.U ρ (trueSites T)).vonNeumann)/Real.log 2))/m = δ := by
      simp only [base,δ,h,deficit,K,Q.k_eq,mean,Tilt.maskMass,MaskDerivative.bit,
        mul_div_assoc',←Finset.sum_div]
      ring
    dsimp only at H
    rw [deficit_eq] at H
    rw [norm]
    apply H.trans
    apply stationary_ratio_near Q.root_pos half Q.retention_hi hx (by linarith) ηp ηx kη
    simpa only [η,sq,div_mul_eq_mul_div] using! margin
  · have big' : 336 ≤ Q.L := by rwa [Q.L_eq]
    have sec := SMPhysicalSecants.wide_mask_secants P ρ Q hm (θ:=0.01) big'
      (by norm_num) (by linarith only [Q.retention_hi]) radial sat
    have id := omitted_slope P ρ hm hl'
    change (∑ j, omittedWeight Q.l j*(relativeEntropy (state P ρ (Function.update j.1 j.2 true))
      (state P ρ j.1)/Real.log 2)) = deriv h Q.l at id
    apply LE.le.trans_eq _ id.symm
    simpa only [Q.L_eq] using! sec.1

end Nonadditivity.SMFiniteTilt

end
end


