-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bose_faithfulness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:06.461937+00:00
-- url     : https://prove2.me/submissions/439479b5-88df-4627-a654-7c184962867e

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
private theorem trpos {P X : M A} (hp : P.PosSemidef) (hx : X.PosSemidef) : 0 ≤ (P*X).trace.re := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem adj_kraus {k : ℕ} (E : Fin k → Matrix B A ℂ) (Q : M B) :
    hsChannelAdjoint (krausApply E) Q = ∑ l,(E l)ᴴ*Q*E l := by
  have unit (l) (a b : B) (i j : A) : (E l*Matrix.single i j (1:ℂ)*(E l)ᴴ) a b = E l a i * star (E l b j) := by
    simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
  ext i j
  simp only [hsChannelAdjoint,Matrix.of_apply,krausApply,Matrix.sum_apply,unit,map_sum,map_mul,
    Complex.conj_conj,Finset.sum_mul,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  change star (E l a i) * star (star (E l b j)) * Q a b = _
  rw [star_star]; ring

theorem adjoint_pair {N : Superop A B} (hn : IsChannel N) (Q : M B) (X : M A) :
    (hsChannelAdjoint N Q*X).trace = (Q*N X).trace := by
  obtain ⟨k,E,_,he⟩ := hn
  have n : N=krausApply E := funext he
  rw [n,adj_kraus]
  simp only [krausApply,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (E l)ᴴ]
  simp only [Matrix.mul_assoc]

theorem acceptance_mono {N : Superop A B} {P : M A} {Q : M B} (hn : BoseChannel P Q N)
    {X : M A} (hx : X.PosSemidef) : effectProb P X ≤ effectProb Q (N X) := by
  have h := trpos hn.2 hx
  simpa [Matrix.sub_mul,trace_sub,adjoint_pair hn.1,effectProb] using h

variable {G : Type*} [Fintype G] [Group G]
theorem group_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g).val)
    Pᴴ=P ∧ P*P=P := by
  intro P
  let D : ℂ := Fintype.card G
  have nz : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mult (g h) : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
  have inv (g) : (U g).valᴴ=(U g⁻¹).val := by rw [map_inv]; rfl
  have fixed g : (U g).val*P=P := by
    change (U g).val*(D⁻¹ • ∑ h,(U h).val)=_
    rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [mult]
    exact congrArg (D⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  constructor
  · dsimp only [P,symmetryControlAverage]
    rw [conjTranspose_smul,conjTranspose_sum]; simp_rw [inv]
    have eq : (∑ x, (U x⁻¹).val) = ∑ x,(U x).val := Equiv.sum_comp (Equiv.inv G) (fun h => (U h).val)
    rw [eq]; simp
  · change (D⁻¹ • ∑ h,(U h).val)*P=P
    rw [Matrix.smul_mul,Matrix.sum_mul]; simp_rw [fixed]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [D]

theorem support_of_acceptance {P X : M A} (ph : Pᴴ=P) (pp : P*P=P)
    (hx : IsDensityMatrix X) (h : 1 ≤ effectProb P X) : X=P*X*P := by
  let F := 1-P
  have fh : Fᴴ=F := by simp [F,ph]
  have ff : F*F=F := by dsimp [F]; noncomm_ring [pp]
  let C := CFC.sqrt X
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*C=X := CFC.sqrt_mul_sqrt_self _ hx.1.nonneg
  have pos := hx.1.mul_mul_conjTranspose_same F
  have u : (F*X*Fᴴ).trace.re ≤ 0 := by
    rw [trace_mul_cycle,fh,ff]
    simpa [F,Matrix.sub_mul,hx.2,effectProb] using sub_nonpos.mpr h
  have tc := Complex.nonneg_iff.mp pos.trace_nonneg
  have z := pos.trace_eq_zero_iff.mp (Complex.ext (le_antisymm u tc.1) (by simpa using tc.2.symm))
  have zc : F*C=0 := Matrix.self_mul_conjTranspose_eq_zero.mp (by
    simpa only [conjTranspose_mul,ch,Matrix.mul_assoc,← Matrix.mul_assoc C C,cc] using z)
  have fx : F*X=0 := by rw [← cc,← Matrix.mul_assoc,zc,Matrix.zero_mul]
  have px : P*X=X := by simpa [F,Matrix.sub_mul,sub_eq_zero,eq_comm] using fx
  have xp : X*P=X := by simpa only [conjTranspose_mul,hx.1.1.eq,ph] using congrArg Matrix.conjTranspose px
  rw [px,xp]
end SymmetryResource
end

open Matrix

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/-- PDF pp.6–7, (36)–(37): acceptance one, including the zero-projector case. -/
theorem _root_.solution [Nonempty S] (U : G →* Matrix.unitaryGroup S ℂ)
    (rho : Mat S) (hrho : IsDensityMatrix rho) :
    (controlReturnProbability (symmetryControlAverage (fun g => (U g : Mat S))) rho = 1 ↔
      Bose (symmetryControlAverage (fun g => (U g : Mat S))) rho) ∧
    (∀ psi : EuclideanSpace ℂ S, ‖psi‖ = 1 →
      (act (symmetryControlAverage (fun g => (U g : Mat S))) psi = psi ↔
        ∀ g, act (U g : Mat S) psi = psi)) := by
  let P := symmetryControlAverage (fun g => (U g : Mat S))
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  change (controlReturnProbability P rho = 1 ↔ Bose P rho) ∧ _
  have ac : controlReturnProbability P rho = effectProb P rho := by simp [controlReturnProbability,P,ph,pp]
  constructor
  · rw [ac]; constructor
    · exact fun h => ⟨hrho, SymmetryResource.support_of_acceptance ph pp hrho h.ge⟩
    · rintro ⟨_,h⟩
      have px : P*rho=rho := calc
        P*rho=P*(P*rho*P) := congrArg (P*·) h
        _ = P*rho*P := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show P*P=P from pp]
        _ = rho := h.symm
      simp [effectProb,px,hrho.2]
  · intro psi _
    have fixed_iff (M : Mat S) : act M psi = psi ↔ M *ᵥ psi.ofLp = psi.ofLp := by
      exact (WithLp.toLp_injective 2).eq_iff
    simp only [fixed_iff]
    change (P *ᵥ (WithLp.ofLp psi) = WithLp.ofLp psi) ↔ ∀ g, (U g).val *ᵥ (WithLp.ofLp psi) = WithLp.ofLp psi
    constructor
    · intro h g
      have gp : (U g).val*P=P := by
        unfold P symmetryControlAverage
        rw [Matrix.mul_smul,Matrix.mul_sum]
        have mult (j) : (U g).val*(U j).val=(U (g*j)).val := by rw [map_mul]; rfl
        simp_rw [mult]
        exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun j => (U j).val))
      rw [← h, Matrix.mulVec_mulVec, gp]
    · intro h
      simp only [P,symmetryControlAverage,Matrix.smul_mulVec,Matrix.sum_mulVec,h,Finset.sum_const,Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      simp


end QAlgorithms.Papers.Independent.Extend50.P47

end
