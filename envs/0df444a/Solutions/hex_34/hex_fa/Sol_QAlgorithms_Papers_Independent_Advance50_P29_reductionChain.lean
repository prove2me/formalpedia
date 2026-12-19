-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.reductionChain
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:54:10.720353+00:00
-- url     : https://prove2.me/submissions/753bafab-bb64-4251-91d9-73a9d10e1707

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

open Matrix

namespace RecoveryChain

theorem allWords (A : L → Matrix J I ℂ) (n : ℕ) :
    piSuperop (fun _ : Fin n => krausApply A) =
    krausApply (fun w : Fin n → L => tensorKraus A w) := by
  have single (a b : I) (x y : J) :
      krausApply A (Matrix.single a b 1) x y = ∑ l, A l x a * star (A l y b) := by
    simp [krausApply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
      Matrix.single_apply,ite_and,mul_ite,ite_mul]
  funext X
  ext x y
  simp only [piSuperop,Matrix.of_apply,single]
  have e (a b : Fin n → I) :
      (∏ i, ∑ l, A l (x i) (a i) * star (A l (y i) (b i))) =
      ∑ w : Fin n → L, tensorKraus A w x a * star (tensorKraus A w y b) := by
    rw [Fintype.prod_sum (κ := fun _ : Fin n => L)
      (fun i l => A l (x i) (a i) * star (A l (y i) (b i)))]
    simp [Finset.prod_mul_distrib,tensorKraus]
  simp only [e,Finset.mul_sum,krausApply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Finset.sum_mul]
  simp_rw [show ∀ f : (Fin n → I) → (Fin n → L) → ℂ,
    (∑ a, ∑ w, f a w) = ∑ w, ∑ a, f a w from fun _ => Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end RecoveryChain
open Matrix
namespace FidelitySum
def lift (A : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0

lemma applyLift (A : L → Matrix I I ℂ) (X : Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply A) X =
    ∑ l, lift (A l) * X * (lift (A l))ᴴ := by
  ext ⟨i,j⟩ ⟨k,m⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,lift]
  apply Finset.sum_congr rfl
  intro l _
  simp [Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite]

lemma pos (v : EuclideanSpace ℂ (I × I)) (A : Matrix I I ℂ) :
    0 ≤ (pureDensity v * (lift A * pureDensity v * (lift A)ᴴ)).trace.re := by
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => v i)
  have e : pureDensity v = M * Mᴴ := by
    ext i j
    simp [M,pureDensity,mul_apply]
  rw [e,Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
  have h := (posSemidef_self_mul_conjTranspose (Mᴴ * lift A * M)).trace_nonneg
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h ⊢
  exact (Complex.nonneg_iff.mp h).1
end FidelitySum
open Matrix Finset
namespace SpectralWords
abbrev Mat (X : Type) := Matrix X X ℂ
variable {Y : Mat I}
end SpectralWords
open SpectralWords
namespace Reduced
open Matrix
set_option maxHeartbeats 1000000
lemma posTrace {A B : Mat I} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Mat I := a.isHermitian.eigenvectorUnitary
  let d := a.isHermitian.eigenvalues
  have eq : A = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine a.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [eq, Matrix.mul_assoc _ Uᴴ B, trace_mul_cycle, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ B]
  have p := b.conjTranspose_mul_mul_same U
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply,mul_diagonal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (show 0 ≤ (Uᴴ * B * U) i i from p.diag_nonneg)).1 (a.eigenvalues_nonneg i)

lemma window {S : Mat I} (h : S.IsHermitian) (a b : ℝ) (hb : 0 ≤ b) :
    let P := cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S
    Pᴴ = P ∧ P * P = P ∧ ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let e := fun i => if a ≤ d i ∧ d i ≤ b then (1:ℂ) else 0
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : S = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hp : cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S =
      U * diagonal e * Uᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    simp only [Function.comp_def,apply_ite,Complex.ofReal_one,Complex.ofReal_zero,RCLike.ofReal_eq_complex_ofReal]
    rfl
  have mul (x y : I → ℂ) :
      U * diagonal x * Uᴴ * (U * diagonal y * Uᴴ) =
      U * diagonal (fun i => x i * y i) * Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]
  dsimp only
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      ← Matrix.mul_assoc]
    have he : (diagonal e)ᴴ = diagonal e := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [e,apply_ite]
      · simp [conjTranspose_apply,diagonal_apply,hij,Ne.symm hij]
    rw [he]
  · rw [mul,show (fun i => e i * e i) = e by funext i; unfold e; split <;> simp]
  · rw [hs,mul,mul]
    have hd : (diagonal (fun i : I => (b:ℂ)) -
        diagonal (fun i => e i * (d i:ℂ) * e i)).PosSemidef := by
      rw [diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      change 0 ≤ (b:ℂ) - e i * (d i:ℂ) * e i
      unfold e
      split
      · rename_i hi
        simpa [Complex.ofReal_sub] using Complex.zero_le_real.mpr (sub_nonneg.mpr hi.2)
      · simpa using Complex.zero_le_real.mpr hb
    have hh := hd.mul_mul_conjTranspose_same U
    have eq : diagonal (fun _ : I => (b:ℂ)) = (b:ℂ) • (1 : Mat I) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply,mul_ite]
    rw [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu'] at hh
    exact hh

end Reduced

namespace RecoveryChain
open FidelitySum
variable {K : Type} [Fintype K]
lemma chan (A : K → Matrix J I ℂ) (hA : IsKrausFamily A) : IsChannel (krausApply A) := by
  let e := Fintype.equivFin K
  refine ⟨_,fun i => A (e.symm i),?_,?_⟩
  · exact (e.symm.sum_comp (fun i => (A i)ᴴ * A i)).trans hA
  · intro X
    exact (e.symm.sum_comp (fun i => A i * X * (A i)ᴴ)).symm

lemma hasDec [Nonempty I] (J : Type) [DecidableEq J] [Fintype J] :
    ∃ D : Superop J I, IsChannel D := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let A := fun j : J => (Matrix.single i j (1:ℂ) : Matrix I J ℂ)
  refine ⟨_,chan A ?_⟩
  simp only [IsKrausFamily,A,conjTranspose_single,star_one,single_mul_single_same,one_mul,
    sum_single_eq_diagonal,diagonal_one]

lemma comp (A : L → Matrix J I ℂ) (D : K → Matrix I J ℂ) :
    krausApply D ∘ krausApply A = krausApply (fun u : L × K => D u.2 * A u.1) := by
  funext X
  simp only [Function.comp_apply,krausApply,Matrix.mul_sum,Matrix.sum_mul,
    Fintype.sum_prod_type,conjTranspose_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm]

lemma traceDec (D : K → Matrix I J ℂ) (hD : IsKrausFamily D) (X : Mat J) :
    (krausApply D X).trace = X.trace := by
  rw [krausApply,trace_sum]
  simp only [trace_mul_cycle (D _) X]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i, (D i)ᴴ * D i = 1 from hD,Matrix.one_mul]

lemma boundMatrix (X : Mat I) (h : X.IsHermitian) :
    ∃ r : ℝ, ((r:ℂ) • (1:Mat I) - X).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let r := ∑ i, |d i|
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : X = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hd : (diagonal (fun _ : I => (r:ℂ)) - diagonal (fun i => (d i:ℂ))).PosSemidef := by
    rw [diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hle : d i ≤ r := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact (show 0 ≤ (r:ℂ) - (d i:ℂ) by rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle))
  have ht := hd.mul_mul_conjTranspose_same U
  have he : diagonal (fun _ : I => (r:ℂ)) = (r:ℂ) • (1:Mat I) := by
    ext i j; simp [diagonal_apply,Matrix.one_apply,mul_ite]
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu,← hs] at ht
  exact ⟨r,ht⟩

def vals (N : Superop I J) (rho : Mat I) :=
  {f | ∃ D : Superop J I, IsChannel D ∧ f = stateEntanglementFidelity (D ∘ N) rho}

lemma bounded (A : L → Matrix J I ℂ) (rho : Mat I) :
    BddAbove (vals (krausApply A) rho) := by
  let v := densityPurification rho
  let X := pureDensity v
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => v i)
  have e : X = M * Mᴴ := by ext i j; simp [X,pureDensity,M,Matrix.mul_apply]
  have hx : X.PosSemidef := e.symm ▸ posSemidef_self_mul_conjTranspose M
  obtain ⟨r,hr⟩ := boundMatrix X hx.isHermitian
  refine ⟨r * (idTensorSuperop (R := I) (krausApply A) X).trace.re,?_⟩
  rintro _ ⟨D,⟨n,E,hE,h⟩,rfl⟩
  have he : D = krausApply E := funext h
  subst D
  let Y := idTensorSuperop (R := I) (krausApply E ∘ krausApply A) X
  have hy : Y.PosSemidef := by
    unfold Y
    rw [comp,applyLift]
    exact posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same _
  have ht : Y.trace = (idTensorSuperop (R := I) (krausApply A) X).trace := by
    simp only [Y,Matrix.trace,Fintype.sum_prod_type,diag_apply,idTensorSuperop,
      Matrix.of_apply,Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => traceDec E hE _
  have z := Reduced.posTrace hr hy
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,ht,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  exact sub_nonneg.mp z


lemma compare [Nonempty I] (N : Superop I J) (A : L → Matrix J I ℂ) (rho : Mat I)
    (inc : ∀ (n : ℕ) (D : Fin n → Matrix I J ℂ), IsKrausFamily D →
      ∃ D' : Superop J I, IsChannel D' ∧
      stateEntanglementFidelity (krausApply D ∘ N) rho ≤
      stateEntanglementFidelity (D' ∘ krausApply A) rho) :
    recoveredEntanglementFidelity N rho ≤ recoveredEntanglementFidelity (krausApply A) rho := by
  obtain ⟨D,hD⟩ := hasDec (I := I) J
  change sSup (vals N rho) ≤ sSup (vals (krausApply A) rho)
  refine csSup_le (show (vals N rho).Nonempty from ⟨_,D,hD,rfl⟩) ?_
  rintro _ ⟨D,⟨n,E,hE,h⟩,rfl⟩
  rw [show D = krausApply E from funext h]
  obtain ⟨F,hF,hf⟩ := inc n E hE
  exact hf.trans (le_csSup (bounded A rho) ⟨F,hF,rfl⟩)

def score (rho : Mat I) (A : Mat I) :=
  let X := pureDensity (densityPurification rho)
  (X * (lift A * X * (lift A)ᴴ)).trace.re

lemma eval (rho : Mat I) (A : L → Matrix J I ℂ) (D : K → Matrix I J ℂ) :
    stateEntanglementFidelity (krausApply D ∘ krausApply A) rho =
    ∑ i, ∑ j, score rho (D j * A i) := by
  simp only [comp,stateEntanglementFidelity,applyLift,Matrix.mul_sum,trace_sum,
    Complex.re_sum,Fintype.sum_prod_type,score]

lemma restrict [Nonempty I] (rho : Mat I) (A : L → Matrix J I ℂ) (s : Finset L) :
    recoveredEntanglementFidelity (krausApply (fun i : s => A i)) rho ≤
    recoveredEntanglementFidelity (krausApply A) rho := by
  apply compare
  intro n D hD
  refine ⟨_,chan D hD,?_⟩
  rw [eval,eval]
  let f := fun i => ∑ j, score rho (D j * A i)
  rw [show (∑ i : s, f i.val) = ∑ i ∈ s, f i from Finset.sum_coe_sort s f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun i _ _ => Finset.sum_nonneg fun j _ => FidelitySum.pos _ _

lemma pinch [Nonempty I] (rho : Mat I) (A : L → Matrix J I ℂ)
    (P : Mat J) (hp : Pᴴ = P) (h2 : P * P = P) :
    recoveredEntanglementFidelity (fun X => P * krausApply A X * P) rho ≤
    recoveredEntanglementFidelity (krausApply A) rho := by
  apply compare
  intro n D hD
  let F : Fin n ⊕ Fin n → Matrix I J ℂ :=
    Sum.elim (fun j => D j * P) (fun j => D j * (1-P))
  have tp (B : Mat J) : ∑ j, (D j * B)ᴴ * (D j * B) = Bᴴ * B := by
    have e (j : Fin n) : (D j * B)ᴴ * (D j * B) = Bᴴ * ((D j)ᴴ * D j) * B := by
      simp [Matrix.mul_assoc]
    simp_rw [e]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ j, (D j)ᴴ * D j = 1 from hD,Matrix.mul_one]
  have hf : IsKrausFamily F := by
    simp only [IsKrausFamily,F,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,tp,
      conjTranspose_sub,conjTranspose_one,hp,h2]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h2,sub_self,sub_zero]
    abel
  refine ⟨_,chan F hf,?_⟩
  have eq : (fun X => P * krausApply A X * P) = krausApply (fun i => P * A i) := by
    funext X
    simp only [krausApply,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,hp,Matrix.mul_assoc]
  rw [eq,eval,eval]
  apply Finset.sum_le_sum
  intro i _
  simp only [F,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.mul_assoc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => FidelitySum.pos _ _)
lemma window {S : Mat I} (h : S.IsHermitian) (a b : ℝ) (hb : 0 ≤ b) :
    let P := cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S
    Pᴴ = P ∧ P * P = P ∧ ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let e := fun i => if a ≤ d i ∧ d i ≤ b then (1:ℂ) else 0
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs : S = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hp : cfc (fun x : ℝ => if a ≤ x ∧ x ≤ b then 1 else 0) S =
      U * diagonal e * Uᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    simp only [Function.comp_def,apply_ite,Complex.ofReal_one,Complex.ofReal_zero,RCLike.ofReal_eq_complex_ofReal]
    rfl
  have mul (x y : I → ℂ) :
      U * diagonal x * Uᴴ * (U * diagonal y * Uᴴ) =
      U * diagonal (fun i => x i * y i) * Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]
  dsimp only
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      ← Matrix.mul_assoc]
    have he : (diagonal e)ᴴ = diagonal e := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [e,apply_ite]
      · simp [conjTranspose_apply,diagonal_apply,hij,Ne.symm hij]
    rw [he]
  · rw [mul,show (fun i => e i * e i) = e by funext i; unfold e; split <;> simp]
  · rw [hs,mul,mul]
    have hd : (diagonal (fun i : I => (b:ℂ)) -
        diagonal (fun i => e i * (d i:ℂ) * e i)).PosSemidef := by
      rw [diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      change 0 ≤ (b:ℂ) - e i * (d i:ℂ) * e i
      unfold e
      split
      · rename_i hi
        simpa [Complex.ofReal_sub] using Complex.zero_le_real.mpr (sub_nonneg.mpr hi.2)
      · simpa using Complex.zero_le_real.mpr hb
    have hh := hd.mul_mul_conjTranspose_same U
    have eq : diagonal (fun _ : I => (b:ℂ)) = (b:ℂ) • (1 : Mat I) := by
      ext i j
      simp [diagonal_apply,Matrix.one_apply,mul_ite]
    rw [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu'] at hh
    exact hh

lemma mix (I : Type) [DecidableEq I] [Fintype I] : (mixed I).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1 : Mat I)
  rw [conjTranspose_one,Matrix.one_mul] at h
  have hz : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  exact h.smul (by simpa using Complex.zero_le_real.mpr hz : (0:ℂ) ≤ (Fintype.card I:ℂ)⁻¹)

lemma tensorOut (A : L → Matrix J I ℂ) (n : ℕ) :
    tensorDensity (krausApply A (mixed I)) n =
    ∑ w : Fin n → L, tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ := by
  have single (w : Fin n → L) (x y : Fin n → J) :
      (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ) x y =
      ∏ t, (A (w t) * mixed I * (A (w t))ᴴ) (x t) (y t) := by
    simp only [mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_apply,
      smul_eq_mul,Matrix.mul_apply,conjTranspose_apply,tensorKraus,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,inv_pow]
    rw [Fintype.prod_sum (κ := fun _ : Fin n => I)
      (fun t j => (Fintype.card I : ℂ)⁻¹ * A (w t) (x t) j * star (A (w t) (y t) j))]
    simp [Finset.prod_mul_distrib,inv_pow]
  ext x y
  simp only [tensorDensity,krausApply,Matrix.sum_apply,single]
  exact Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun t l => (A l * mixed I * (A l)ᴴ) (x t) (y t))


end RecoveryChain
open RecoveryChain

theorem solution [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) (n : ℕ) (hn : 0 < n)
    (C : CodeProjection (Fin n → I)) :
    recoveredEntanglementFidelity (reducedOperation A epsilon n) (codeDensity C) ≤
      recoveredEntanglementFidelity (typicalOperation A epsilon n) (codeDensity C) ∧
    recoveredEntanglementFidelity (typicalOperation A epsilon n) (codeDensity C) ≤
      recoveredEntanglementFidelity (piSuperop (fun _ : Fin n => krausApply A)) (codeDensity C) := by
  let s := weakTypicalWords (krausWeight A) epsilon n
  let B := fun w : Fin n → L => tensorKraus A w
  let S := krausApply A (mixed I)
  let P := weakTypicalProjector S epsilon n
  have hs : (tensorDensity S n).PosSemidef := by
    unfold S
    rw [tensorOut]
    exact posSemidef_sum _ fun _ _ => (mix _).mul_mul_conjTranspose_same _
  obtain ⟨hp,h2,_⟩ := window hs.isHermitian ((2:ℝ)^(-(n:ℝ)*(vnEntropy S + epsilon)))
    ((2:ℝ)^(-(n:ℝ)*(vnEntropy S - epsilon))) (by positivity)
  have ht : typicalOperation A epsilon n = krausApply (fun i : s => B i) := by
    funext X
    exact (Finset.sum_coe_sort s (fun i => B i * X * (B i)ᴴ)).symm
  unfold reducedOperation
  rw [ht,allWords]
  exact ⟨pinch _ _ P hp h2,RecoveryChain.restrict _ B s⟩

end
