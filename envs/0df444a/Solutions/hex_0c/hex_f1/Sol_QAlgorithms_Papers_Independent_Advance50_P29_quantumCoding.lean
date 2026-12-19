-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.quantumCoding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T18:24:42.314356+00:00
-- url     : https://prove2.me/submissions/a802e943-5fe7-4c26-81be-ab4b551b13fb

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

namespace Recover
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


def score (rho : Mat I) (A : Mat I) :=
  let X := pureDensity (densityPurification rho)
  (X * (lift A * X * (lift A)ᴴ)).trace.re

lemma eval (rho : Mat I) (A : L → Matrix J I ℂ) (D : K → Matrix I J ℂ) :
    stateEntanglementFidelity (krausApply D ∘ krausApply A) rho =
    ∑ i, ∑ j, score rho (D j * A i) := by
  simp only [comp,stateEntanglementFidelity,applyLift,Matrix.mul_sum,trace_sum,
    Complex.re_sum,Fintype.sum_prod_type,score]


end RecoveryChain
open RecoveryChain
namespace Direct
open Matrix 
set_option maxHeartbeats 1200000
open scoped MatrixOrder
lemma root (X : Mat I) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

lemma diagProd (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℂ) :
    U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma absolute (D : Mat I) (h : D.IsHermitian) :
    ∃ Z : Mat I, Z.trace.re = traceNorm D ∧ (Z-D).PosSemidef ∧ (Z+D).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let Z := U * diagonal (fun i => ((|d i|:ℝ):ℂ)) * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : D = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hz : Z.PosSemidef := (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr
    (abs_nonneg (d i)))).mul_mul_conjTranspose_same U
  have he : Z * Z = Dᴴ * D := by
    unfold Z
    rw [h.eq,hd,diagProd U hu,diagProd U hu]
    simp only [← Complex.ofReal_mul,abs_mul_abs_self]
  refine ⟨Z,?_,?_,?_⟩
  · have hr := CFC.sqrt_unique he hz.nonneg
    rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self D).nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)] at hr
    rw [traceNorm,hr]
  · unfold Z
    rw [hd,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) - (d i:ℂ) by
      rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr (le_abs_self _)))
  · unfold Z
    rw [hd,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) + (d i:ℂ) by
      rw [← Complex.ofReal_add]; exact Complex.zero_le_real.mpr (by linarith [neg_le_abs (d i)]))

lemma frob (X : Mat I) : (frobeniusSq X:ℂ) = (Xᴴ * X).trace := by
  simp only [frobeniusSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply]
  rw [Finset.sum_comm]

lemma ps (A B D : Mat I) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) (he : D = (r:ℂ) • (A*A - B*B)) :
    r * frobeniusSq (A-B) ≤ traceNorm D := by
  have h := ha.isHermitian.sub hb.isHermitian
  have hd : D.IsHermitian := by
    rw [he]
    unfold Matrix.IsHermitian
    simp [conjTranspose_smul,ha.isHermitian.eq,hb.isHermitian.eq]
  obtain ⟨Z,hz,hm,hp⟩ := absolute D hd
  let U : Mat I := h.eigenvectorUnitary
  let t := h.eigenvalues
  let T := diagonal (fun i => (t i:ℂ))
  let f := fun X : Mat I => Uᴴ * X * U
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have mul (X Y) : f (X*Y) = f X * f Y := by
    unfold f
    rw [← Matrix.mul_assoc _ (Uᴴ * Y) U,← Matrix.mul_assoc _ Uᴴ Y,
      Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have tr (X) : (f X).trace = X.trace := by
    unfold f
    rw [trace_mul_cycle,hv,Matrix.one_mul]
  have lin (X Y) : f (X-Y) = f X - f Y := by simp [f,Matrix.mul_sub,Matrix.sub_mul]
  have eq : f (A-B) = T := by
    have hs : A-B = U*T*Uᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    unfold f
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hd' : f D = (r:ℂ) • (f A * T + T * f B) := by
    rw [he,show f ((r:ℂ) • (A*A - B*B)) = (r:ℂ) • f (A*A - B*B) by
      simp only [f,Matrix.mul_smul,Matrix.smul_mul],lin,mul,mul,← eq,lin,
      Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]
  have ht : frobeniusSq (A-B) = (T*T).trace.re := by
    rw [← Complex.ofReal_re (frobeniusSq _),frob,h.eq,← tr,mul,eq]
  rw [ht,← hz,← tr Z,Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have pos (X : Mat I) (hx : X.PosSemidef) : 0 ≤ (f X i i).re :=
    (Complex.nonneg_iff.mp (show 0 ≤ f X i i from (hx.conjTranspose_mul_mul_same U).diag_nonneg)).1
  have u := pos _ hm
  have v := pos _ hp
  rw [lin,Matrix.sub_apply,Complex.sub_re] at u
  rw [show f (Z+D) = f Z + f D by simp [f,Matrix.mul_add,Matrix.add_mul],
    Matrix.add_apply,Complex.add_re] at v
  have z := congrArg (fun X : Mat I => (X i i).re) eq
  rw [lin] at z
  simp only [Matrix.sub_apply,Complex.sub_re,T,diagonal_apply_eq,Complex.ofReal_re] at z
  have dd : (f D i i).re = r * ((f A i i).re * t i + t i * (f B i i).re) := by
    rw [hd']
    simp [T,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [dd] at u v
  simp only [diag_apply,T,diagonal_mul_diagonal,diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re]
  rcases le_total 0 (t i) with hi|hi
  · nlinarith [mul_nonneg (mul_nonneg hr hi) (pos _ hb),congrArg (fun x => r * t i * x) z]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (pos _ ha)) hi,congrArg (fun x => r * t i * x) z]

lemma polar (W : Matrix J I ℂ) :
    ∃ D : Matrix I J ℂ, (D*W).PosSemidef ∧ (D*W)*(D*W) = Wᴴ*W ∧
      (Dᴴ*D)*(Dᴴ*D) = Dᴴ*D := by
  have p := posSemidef_conjTranspose_mul_self W
  let h := p.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let s := fun i => Real.sqrt (d i)
  let g := fun i => ((s i:ℂ)⁻¹)
  let R := U * diagonal g * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : Wᴴ*W = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hs (i : I) : (s i:ℂ) * (s i:ℂ) = (d i:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (p.eigenvalues_nonneg i)]
  have hr : Rᴴ = R := by
    have hg : (diagonal g)ᴴ = diagonal g := by
      ext i j
      by_cases e : i = j
      · subst j; simp [g]
      · simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
    unfold R
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hg,Matrix.mul_assoc]
  let D := R * Wᴴ
  have e : D*W = U * diagonal (fun i => (s i:ℂ)) * Uᴴ := by
    unfold D R
    rw [Matrix.mul_assoc _ Wᴴ,hd,diagProd U hu]
    have eg : (fun i => g i * (d i:ℂ)) = fun i => (s i:ℂ) := by
      funext i
      rw [← hs i]
      unfold g
      by_cases z : (s i:ℂ) = 0
      · simp [z]
      rw [← mul_assoc,inv_mul_cancel₀ z,one_mul]
    rw [eg]
  refine ⟨D,?_,?_,?_⟩
  · rw [e]
    exact (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (Real.sqrt_nonneg (d i)))).mul_mul_conjTranspose_same _
  · rw [e,diagProd U hu,hd,funext hs]
  · have q : R*R * (Wᴴ*W) * (R*R) = R*R := by
      unfold R
      rw [hd,diagProd U hu,diagProd U hu,diagProd U hu]
      have eg : (fun i => g i * g i * (d i:ℂ) * (g i * g i)) = fun i => g i * g i := by
        funext i
        rw [← hs i]
        unfold g
        by_cases z : (s i:ℂ) = 0
        · simp [z]
        field_simp
      rw [eg]
    have ed : Dᴴ*D = W*(R*R)*Wᴴ := by
      unfold D
      rw [conjTranspose_mul,conjTranspose_conjTranspose,hr]
      simp only [Matrix.mul_assoc]
    rw [ed]
    calc
      _ = W * (R*R * (Wᴴ*W) * (R*R)) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [q]

lemma sc (ρ : Mat I) (hp : ρ.PosSemidef) (B : Mat I) :
    RecoveryChain.score ρ B = Complex.normSq (B * ρ).trace := by
  let S := cfc Real.sqrt ρ
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => S i.2 i.1)
  let F := FidelitySum.lift B
  obtain ⟨hs,h2⟩ := root ρ hp
  have e : pureDensity (densityPurification ρ) = M * Mᴴ := by
    ext i j
    simp [M,pureDensity,densityPurification,S,Matrix.mul_apply]
  have hm (i j : I) : (F*M) (i,j) () = (B*S) j i := by
    simp [M,F,FidelitySum.lift,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  have ht : (Mᴴ * F * M) () () = (B*ρ).trace := by
    have he : S * Sᴴ = ρ := by rw [hs.isHermitian.eq]; exact h2
    rw [Matrix.mul_assoc,Matrix.mul_apply,← he,← Matrix.mul_assoc,trace_mul_comm,
      Matrix.trace,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [diag_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hm]; rfl
  unfold RecoveryChain.score
  dsimp only
  rw [e]
  change ((M * Mᴴ) * (F * (M * Mᴴ) * Fᴴ)).trace.re = _
  have hex : ((M * Mᴴ) * (F * (M * Mᴴ) * Fᴴ)).trace =
      ((Mᴴ*F*M)*(Mᴴ*F*M)ᴴ).trace := by
    rw [Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
    simp only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hex]
  have u (K : Mat Unit) : (K*Kᴴ).trace.re = Complex.normSq (K () ()) := by
    simp [Matrix.trace,Matrix.mul_apply,← starRingEnd_apply,Complex.mul_conj]
  rw [u,ht]

variable (C : CodeProjection I)

lemma props : (codeDensity C).PosSemidef ∧
    codeDensity C * C.projector = codeDensity C ∧
    (C.dimension:ℂ) • (codeDensity C * codeDensity C) = codeDensity C := by
  have hp := posSemidef_conjTranspose_mul_self C.projector
  rw [C.hermitian.eq,C.idempotent] at hp
  have hn : 0 ≤ (C.dimension:ℂ)⁻¹ := by
    simpa using Complex.zero_le_real.mpr (show 0 ≤ (C.dimension:ℝ)⁻¹ by positivity)
  have hd : (C.dimension:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  refine ⟨hp.smul hn,?_,?_⟩
  · rw [codeDensity,Matrix.smul_mul,C.idempotent]
  · rw [codeDensity,Matrix.smul_mul,Matrix.mul_smul,C.idempotent,smul_smul,mul_inv_cancel₀ hd,one_smul]

lemma distance (X : Mat I) (hx : X * C.projector = X) (z : ℂ) :
    C.dimension * frobeniusSq X - Complex.normSq X.trace ≤
    C.dimension * frobeniusSq (X - z • C.projector) := by
  have e : C.dimension * frobeniusSq (X - z • C.projector) =
      C.dimension * frobeniusSq X - Complex.normSq X.trace +
      Complex.normSq (X.trace - C.dimension * z) := by
    apply Complex.ofReal_injective
    have ht : (Xᴴ * C.projector).trace = Xᴴ.trace := by
      have h := congrArg Matrix.conjTranspose hx
      rw [conjTranspose_mul,C.hermitian.eq] at h
      rw [trace_mul_comm,h]
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.normSq_eq_conj_mul_self,frob,conjTranspose_sub,conjTranspose_smul,C.hermitian.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,C.idempotent,
      trace_sub,trace_smul,ht,trace_conjTranspose,C.trace_eq,smul_eq_mul,← starRingEnd_apply,
      map_sub,map_mul,map_natCast]
    rw [trace_mul_comm C.projector X,hx]
    ring
  rw [e]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

def W (A : L → Matrix J I ℂ) : Matrix J (I × L) ℂ :=
  Matrix.of fun x y => (A y.2 * codeDensity C) x y.1
def slice (D : Matrix (I × L) J ℂ) (i : L) : Matrix I J ℂ :=
  Matrix.of fun x y => D (x,i) y
def part (X : Mat (I × L)) (i j : L) : Mat I := Matrix.of fun x y => X (x,i) (y,j)

lemma gram (A : L → Matrix J I ℂ) (i j : L) :
    part ((W C A)ᴴ * W C A) i j = codeDensity C * (A i)ᴴ * A j * codeDensity C := by
  have h : part ((W C A)ᴴ * W C A) i j = (A i * codeDensity C)ᴴ * (A j * codeDensity C) := by
    ext x y; rfl
  rw [h,conjTranspose_mul,(props C).1.isHermitian.eq,Matrix.mul_assoc _ (A j)]

lemma mass (A : L → Matrix J I ℂ) :
    (krausApply A (codeDensity C)).trace.re =
    C.dimension * ((W C A)ᴴ * W C A).trace.re := by
  have h : (krausApply A (codeDensity C)).trace =
      (C.dimension:ℂ) * ((W C A)ᴴ * W C A).trace := by
    rw [krausApply,trace_sum,show ((W C A)ᴴ * W C A).trace =
        ∑ i, (part ((W C A)ᴴ * W C A) i i).trace by
          simp only [Matrix.trace,diag_apply,part,Matrix.of_apply,Fintype.sum_prod_type]
          rw [Finset.sum_comm],Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [gram,trace_mul_cycle _ _ (codeDensity C),← Matrix.mul_assoc,
      ← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← Matrix.smul_mul,(props C).2.2,
      Matrix.mul_assoc (A i),trace_mul_comm (A i)]
  rw [h]
  simp

lemma parts (X : Mat (I × L)) :
    frobeniusSq X = ∑ j, ∑ i, frobeniusSq (part X i j) := by
  simp only [frobeniusSq,part,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [show ∀ f : I → L → ℝ, (∑ x, ∑ j, f x j) = ∑ j, ∑ x, f x j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
lemma compareState (A : L → Matrix J I ℂ) :
    ∃ Z : Mat L, (kronecker C.projector Z).PosSemidef ∧
    decoupling A C.dimension (codeDensity C) =
      (C.dimension:ℂ) • ((W C A)ᴴ * W C A -
        kronecker C.projector Z * kronecker C.projector Z) := by
  let G := (W C A)ᴴ * W C A
  have hg : (traceLeft G).PosSemidef := by
    have e : traceLeft G = ∑ k : I, G.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
      ext i j; simp [traceLeft,Matrix.sum_apply]
    rw [e]
    exact posSemidef_sum _ fun _ _ => (posSemidef_conjTranspose_mul_self _).submatrix _
  have h0 : 0 ≤ (C.dimension:ℂ)⁻¹ := by
    simpa using Complex.zero_le_real.mpr (show 0 ≤ (C.dimension:ℝ)⁻¹ by positivity)
  obtain ⟨hz,h2⟩ := root _ (hg.smul h0)
  have hp := posSemidef_conjTranspose_mul_self C.projector
  rw [C.hermitian.eq,C.idempotent] at hp
  refine ⟨_,hp.kronecker hz,?_⟩
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul,C.idempotent,h2]
  ext ⟨x,i⟩ ⟨y,j⟩
  have h : G (x,i) (y,j) = (codeDensity C * (A i)ᴴ * A j * codeDensity C) x y :=
    congrArg (fun M : Mat I => M x y) (gram C A i j)
  have t : traceLeft G i j = (codeDensity C * (A i)ᴴ * A j * codeDensity C).trace :=
    congrArg Matrix.trace (gram C A i j)
  simp only [decoupling,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,kronecker_apply]
  unfold G at h t
  rw [h,t]
  simp only [codeDensity,Matrix.smul_apply,smul_eq_mul]
  ring

lemma family [Nonempty I] (D : Matrix (I × L) J ℂ) (hd : Dᴴ*D*(Dᴴ*D) = Dᴴ*D) :
    ∃ E : J → Matrix I J ℂ, IsKrausFamily (Sum.elim (slice D) E) := by
  obtain ⟨u⟩ := ‹Nonempty I›
  let Q := (1 : Mat J) - Dᴴ * D
  let F := fun j : J => (single u j (1:ℂ) : Matrix I J ℂ)
  have hq : Qᴴ * Q = Q := by
    unfold Q
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hd,sub_self,sub_zero]
  have hf : ∑ j, (F j)ᴴ * F j = 1 := by
    simp only [F,conjTranspose_single,star_one,single_mul_single_same,one_mul,
      sum_single_eq_diagonal,diagonal_one]
  have h : ∑ i, (slice D i)ᴴ * slice D i = Dᴴ * D := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
      slice,Matrix.of_apply]
    rw [Finset.sum_comm]
  refine ⟨fun j => F j * Q,?_⟩
  have g (j : J) : (F j * Q)ᴴ * (F j * Q) = Qᴴ * ((F j)ᴴ * F j) * Q := by
    simp [Matrix.mul_assoc]
  simp only [IsKrausFamily,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h,g]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hf,Matrix.mul_one,hq]
  unfold Q
  abel

end Direct
open Direct

theorem aux7bc0 [Nonempty I] [Nonempty J] (A : L → Matrix J I ℂ)
    (C : CodeProjection I) :
    (krausApply A (codeDensity C)).trace.re - traceNorm (decoupling A C.dimension (codeDensity C)) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity C) := by
  obtain ⟨D,hD,h2,hd⟩ := polar (W C A)
  obtain ⟨Z,hZ,he⟩ := compareState C A
  let Y := D * W C A
  let T := kronecker C.projector Z
  have hh : decoupling A C.dimension (codeDensity C) =
      (C.dimension:ℂ) • (Y*Y - T*T) := by unfold Y T; rw [h2]; exact he
  have bound := ps Y T (decoupling A C.dimension (codeDensity C)) hD hZ (C.dimension:ℝ) (by positivity)
    (by simpa only [Complex.ofReal_natCast] using hh)
  obtain ⟨E,hE⟩ := family D hd
  let F := Sum.elim (Direct.slice D) E
  have hf : stateEntanglementFidelity (krausApply F ∘ krausApply A) (codeDensity C) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity C) :=
    le_csSup (RecoveryChain.bounded A (codeDensity C)) ⟨_,RecoveryChain.chan _ hE,rfl⟩
  have hy : frobeniusSq Y = ((W C A)ᴴ * W C A).trace.re := by
    rw [← Complex.ofReal_re (frobeniusSq Y),frob,hD.isHermitian.eq,h2]
  rw [mass,← hy]
  apply le_trans (sub_le_sub_left bound _)
  apply le_trans _ hf
  rw [parts,parts,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,RecoveryChain.eval]
  apply Finset.sum_le_sum
  intro j _
  rw [Fintype.sum_sum_type]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => FidelitySum.pos _ _))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : part Y i j = Direct.slice D i * A j * codeDensity C := by
    rw [Matrix.mul_assoc]
    ext x y
    simp only [Y,part,Matrix.of_apply,Matrix.mul_apply,Direct.slice,W]
  have eq : part (Y-T) i j = part Y i j - Z i j • C.projector := by
    ext x y
    simp [T,part,kronecker_apply,mul_comm]
  have eh : part Y i j * C.projector = part Y i j := by
    rw [e,Matrix.mul_assoc _ (codeDensity C),(props C).2.1]
  rw [eq,sc _ (props C).1]
  change _ ≤ Complex.normSq (Direct.slice D i * A j * codeDensity C).trace
  rw [← e]
  linarith [distance C (part Y i j) eh (Z i j)]


end Recover
namespace Moment
namespace Invariant
open Matrix
abbrev Mat (I : Type) := Matrix I I ℂ
def mu (i j : I) : Mat I := single i j 1
variable {b : Mat I → Mat I → ℂ}
def Inv (b : Mat I → Mat I → ℂ) := ∀ (U : Matrix.unitaryGroup I ℂ) V W,
  b (U.val * V * U.valᴴ) (U.val * W * U.valᴴ) = b V W

lemma perm (h : Inv b) (p : Equiv.Perm I) (i j : I) :
    b (mu (p i) (p i)) (mu (p j) (p j)) = b (mu i i) (mu j j) := by
  let U : Mat I := Matrix.of fun x y => if p.symm x = y then 1 else 0
  have hu : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    ext x y
    simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,Matrix.one_apply,apply_ite,eq_comm]
  have he (k : I) : U * mu k k * Uᴴ = mu (p k) (p k) := by
    ext x y
    have g : k = p.symm x ↔ p k = x := by rw [Equiv.eq_symm_apply]
    have f : k = p.symm y ↔ p k = y := by rw [Equiv.eq_symm_apply]
    have act (B : Mat I) : (U * B * Uᴴ) x y = B (p.symm x) (p.symm y) := by
      simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,mul_ite,apply_ite]
    rw [act]; simp [mu,single_apply,g,f]
  simpa only [he] using h ⟨U,hu⟩ (mu i i) (mu j j)

lemma coeff [Nonempty I] (h : Inv b) :
    ∃ a c : ℂ, ∀ i j : I, b (mu i i) (mu j j) = (if i = j then a else 0) + c := by
  obtain ⟨x⟩ := ‹Nonempty I›
  by_cases hx : ∃ y, x ≠ y
  · obtain ⟨y,hy⟩ := hx
    refine ⟨b (mu x x) (mu x x) - b (mu x x) (mu y y), b (mu x x) (mu y y),fun i j => ?_⟩
    by_cases hij : i = j
    · subst j; simpa using perm h (Equiv.swap x i) x x
    let σ := Equiv.swap x i
    have he : σ x = i := Equiv.swap_apply_left _ _
    have hne : σ y ≠ i := he ▸ σ.injective.ne (Ne.symm hy)
    have e := perm h (σ.trans (Equiv.swap (σ y) j)) x y
    simpa [he,Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hij,hij] using e
  · push Not at hx
    refine ⟨0,b (mu x x) (mu x x),fun i j => ?_⟩
    rw [← hx i,← hx j]; simp

lemma off (hb : HermitianForm b) (h : Inv b) (i j k : I) (hj : j ≠ k) :
    b (mu i i) (mu j k) = 0 := by
  let d : I → ℂ := fun x => if x = j then -1 else 1
  let U := diagonal d
  have hu : Uᴴ = U := by
    ext x y
    by_cases e : x = y
    · subst y; by_cases g : x = j <;> simp [U,d,g]
    simp [U,conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  have un : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,hu]
    unfold U
    rw [diagonal_mul_diagonal,show (fun x => d x * d x) = fun _ => 1 by funext t; unfold d; split <;> simp,diagonal_one]
  have eval (x y : I) : U * mu x y * Uᴴ = (d x * d y) • mu x y := by
    rw [hu]
    ext u v
    simp only [U,mu,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,single_apply]
    split
    · rename_i he; rw [he.1,he.2]; simp
    · simp
  have g := h ⟨U,un⟩ (mu i i) (mu j k)
  change b (U * mu i i * Uᴴ) (U * mu j k * Uᴴ) = _ at g
  rw [eval,eval,show d i * d i = 1 by unfold d; split <;> simp,one_smul,hb.2.2.2.1,
    show d j * d k = -1 by simp [d,Ne.symm hj]] at g
  linear_combination -g / 2

lemma right (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (i : I) (W : Mat I) : b (mu i i) W = a * W i i + c * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := b (mu i i)
    map_zero' := by simpa using hb.2.2.2.1 0 (mu i i) (0:Mat I)
    map_add' := hb.2.2.1 (mu i i) }
  have hs (j k : I) : f (single j k (W j k)) =
      if k = j then (if i = j then a * W j j else 0) + c * W j j else 0 := by
    have ee : single j k (W j k) = (W j k) • mu j k := by simp [mu,smul_single]
    change b (mu i i) _ = _
    rw [ee,hb.2.2.2.1]
    by_cases g : k = j
    · subst k
      rw [he,if_pos rfl]
      split <;> ring
    rw [if_neg g,off hb h _ _ _ (Ne.symm g),mul_zero]
  change f W = _
  conv => lhs; rw [matrix_eq_sum_single W]
  simp only [map_sum,hs,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_add_distrib,
    Finset.sum_ite_eq,← Finset.mul_sum,Matrix.trace,Matrix.diag_apply]

lemma diag (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (d : I → ℂ) (W : Mat I) : b (diagonal d) W =
    a * ((diagonal d)ᴴ * W).trace + c * (diagonal d)ᴴ.trace * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := fun X => b X W
    map_zero' := by simpa using hb.2.1 0 (0:Mat I) W
    map_add' := fun X Y => hb.1 X Y W }
  have hs (i : I) : f (single i i (d i)) = conj (d i) * (a * W i i + c * W.trace) := by
    change b _ _ = _
    rw [show single i i (d i) = (d i) • mu i i by simp [mu,smul_single],
      hb.2.1,right hb h a c he]
  have ed : (diagonal d)ᴴ = diagonal (fun i => conj (d i)) := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  change f (diagonal d) = _
  rw [ed,← sum_single_eq_diagonal d,map_sum,trace_diagonal]
  have eq : (diagonal (fun i => conj (d i)) * W).trace = ∑ i, conj (d i) * W i i := by
    simp [Matrix.trace,diagonal_mul]
  rw [eq,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  simp only [hs]
  exact Finset.sum_congr rfl fun i _ => by ring

end Invariant
open Invariant Matrix

 theorem invariantForm [Nonempty I]
    (b : Matrix I I ℂ → Matrix I I ℂ → ℂ) (hb : HermitianForm b)
    (hinv : ∀ (U : Matrix.unitaryGroup I ℂ) V W,
      b ((U : Matrix I I ℂ) * V * (U : Matrix I I ℂ)ᴴ)
        ((U : Matrix I I ℂ) * W * (U : Matrix I I ℂ)ᴴ) = b V W) :
    ∃ alpha beta : ℂ, ∀ V W,
      b V W = alpha * (Vᴴ * W).trace + beta * (Vᴴ).trace * W.trace := by
  obtain ⟨a,c,he⟩ := Invariant.coeff (b := b) hinv
  refine ⟨a,c,fun V W => ?_⟩
  let F := fun X : Mat I => b X W - (a * (Xᴴ * W).trace + c * Xᴴ.trace * W.trace)
  have herm (X : Mat I) (h : X.IsHermitian) : F X = 0 := by
    let U := h.eigenvectorUnitary
    let D := diagonal (fun i => (h.eigenvalues i : ℂ))
    have hu : U.val * U.valᴴ = 1 := U.property.2
    have hx : X = U.val * D * U.valᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have e := hinv U D (U.valᴴ * W * U.val)
    rw [← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,hu,Matrix.one_mul,
      Matrix.mul_assoc W,hu,Matrix.mul_one] at e
    unfold F
    rw [hx,e,Invariant.diag hb hinv a c he,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc U.val Dᴴ,
      trace_mul_cycle U.val Dᴴ U.valᴴ]
    have hv : U.valᴴ * U.val = 1 := U.property.1
    rw [hv,Matrix.one_mul,Matrix.mul_assoc _ U.valᴴ W,trace_mul_cycle U.val Dᴴ,
      trace_mul_comm _ Dᴴ]
    rw [trace_mul_cycle U.valᴴ W U.val,hu,Matrix.one_mul]
    simp only [Matrix.mul_assoc,sub_self,D]
  have add (X Y : Mat I) : F (X + Y) = F X + F Y := by
    unfold F
    rw [hb.1,conjTranspose_add,Matrix.add_mul,trace_add,trace_add]; ring
  have scale (r : ℂ) (X : Mat I) : F (r • X) = conj r * F X := by
    unfold F
    rw [hb.2.1,conjTranspose_smul,Matrix.smul_mul,trace_smul,trace_smul,← starRingEnd_apply,
      smul_eq_mul,smul_eq_mul]; ring
  have u := herm (V + Vᴴ) (by unfold Matrix.IsHermitian; simp [add_comm])
  have v := herm (Complex.I • V + (-Complex.I) • Vᴴ) (by
    unfold Matrix.IsHermitian
    simp [conjTranspose_smul,← starRingEnd_apply,add_comm])
  rw [add] at u
  rw [add,scale,scale,map_neg,Complex.conj_I,neg_neg] at v
  have hv : F V = F Vᴴ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show Complex.I * (F V - F Vᴴ) = 0 by linear_combination -v)).resolve_left
    exact Complex.I_ne_zero
  apply sub_eq_zero.mp
  change F V = 0
  linear_combination (u + hv) / 2

namespace DecMom
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
abbrev G (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
abbrev UG (X : Type) [Fintype X] := G (Fintype.card X)
local instance prob (m : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar m) := ⟨Measure.haarMeasure_self⟩

lemma onMul (U V : UG I) :
    unitaryOn (I := I) (U*V) = unitaryOn U * unitaryOn V := by
  ext i j
  let e := Fintype.equivFin I
  change (U.val * V.val) (e i) (e j) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (e.sum_comp (fun k => U (e i) k * V k (e j))).symm

lemma liftU (W : Matrix.unitaryGroup I ℂ) :
    ∃ V : UG I, unitaryOn (I := I) V = W.val := by
  let e := Fintype.equivFin I
  let A := W.val.submatrix e.symm e.symm
  have h : A ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    have hh : W.valᴴ * W.val = 1 := W.property.1
    ext i j
    have t := congrArg (fun B : Matrix I I ℂ => B (e.symm i) (e.symm j)) hh
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at t
    rw [Matrix.mul_apply,Matrix.one_apply,← t]
    exact e.symm.sum_comp (fun k => star (W k (e.symm i)) * W k (e.symm j))
  refine ⟨⟨A,h⟩,?_⟩
  ext i j
  change W.val (e.symm (e i)) (e.symm (e j)) = _
  simp

def B (C : CodeProjection I) (X Y : Mat I) (U : UG I) : ℂ :=
  let R := rotatedDensity C U
  (Xᴴ * R * Y * R).trace - (C.dimension:ℂ)⁻¹ * (Xᴴ * R).trace * (Y * R).trace
def avg (C : CodeProjection I) (X Y : Mat I) := ∫ U, B C X Y U ∂Schur.unitaryHaar (Fintype.card I)
variable (C : CodeProjection I)
lemma rc : Continuous (rotatedDensity C) := by
  have h : Continuous (fun U : UG I => unitaryOn (I := I) U) := by
    apply continuous_matrix
    intro x y
    exact Continuous.matrix_elem continuous_subtype_val _ _
  exact (h.mul continuous_const).mul h.star
lemma bi (X Y : Mat I) : Integrable (B C X Y) (Schur.unitaryHaar (Fintype.card I)) := by
  have h := rc C
  have hc : Continuous (B C X Y) := by
    unfold B
    dsimp only
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma props (U : UG I) :
    let R := rotatedDensity C U
    Rᴴ = R ∧ R.trace = 1 ∧ R * R = (C.dimension:ℂ)⁻¹ • R := by
  let V : Mat I := unitaryOn U
  have hu : Vᴴ * V = 1 := by
    have he := onMul (I := I) U⁻¹ U
    rw [inv_mul_cancel] at he
    change Vᴴ * V = _
    refine Eq.trans he.symm ?_
    ext i j
    change (1 : Matrix (Fin (Fintype.card I)) _ ℂ) _ _ = _
    simp [unitaryOn,Matrix.one_apply]
  have hz : (C.dimension:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  have hp : (codeDensity C)ᴴ = codeDensity C := by
    simp [codeDensity,conjTranspose_smul,C.hermitian.eq]
  dsimp only [rotatedDensity]
  change (V * _ * Vᴴ)ᴴ = _ ∧ (V * _ * Vᴴ).trace = _ ∧ V * _ * Vᴴ * (V * _ * Vᴴ) = _
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hp,← Matrix.mul_assoc]
  · rw [trace_mul_cycle,hu,Matrix.one_mul,codeDensity,trace_smul,C.trace_eq,smul_eq_mul,
      inv_mul_cancel₀ hz]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc V]
    have e : codeDensity C * codeDensity C = (C.dimension:ℂ)⁻¹ • codeDensity C := by
      rw [codeDensity,Matrix.smul_mul,Matrix.mul_smul,C.idempotent]
    rw [e,Matrix.mul_smul,Matrix.smul_mul]

lemma form : HermitianForm (avg C) := by
  refine ⟨fun X Y Z => ?_, fun a X Y => ?_, fun X Y Z => ?_, fun a X Y => ?_, fun X Y => ?_⟩
  · unfold avg
    rw [← integral_add (bi C X Z) (bi C Y Z)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_add,Matrix.add_mul,trace_add]; ring
  · unfold avg
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← starRingEnd_apply]; ring
  · unfold avg
    rw [← integral_add (bi C X Y) (bi C X Z)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,Matrix.mul_add,Matrix.add_mul,trace_add]; ring
  · unfold avg
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [B,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]; ring
  · unfold avg
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with U
    have ht (M : Mat I) : conj M.trace = Mᴴ.trace := by simp
    simp only [B,map_sub,map_mul,map_inv₀,map_natCast,ht,conjTranspose_mul,(props C U).1,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (rotatedDensity C U) (Xᴴ * _),trace_mul_comm (rotatedDensity C U) Y,
      trace_mul_comm (rotatedDensity C U) Xᴴ]
    simp only [Matrix.mul_assoc]; ring

lemma inv : Inv (avg C) := by
  intro V X Y
  obtain ⟨H,he⟩ := liftU V
  have hm : (Schur.unitaryHaar (Fintype.card I)).IsMulLeftInvariant := by unfold Schur.unitaryHaar; infer_instance
  unfold avg
  rw [← integral_mul_left_eq_self _ H]
  apply integral_congr_ae
  filter_upwards with U
  let f := fun Z : Mat I => V.val * Z * V.valᴴ
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have fm (D E : Mat I) : f D * f E = f (D*E) := by
    unfold f
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V.valᴴ,hv,Matrix.mul_one,
      Matrix.mul_assoc V.val]
  have ft (D : Mat I) : (f D).trace = D.trace := by
    unfold f
    rw [trace_mul_cycle,hv,Matrix.one_mul]
  have hs : (f X)ᴴ = f Xᴴ := by
    unfold f
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hr : rotatedDensity C (H * U) = f (rotatedDensity C U) := by
    simp only [rotatedDensity,onMul,he,f,conjTranspose_mul,Matrix.mul_assoc]
  change B C (f X) (f Y) (H*U) = B C X Y U
  simp only [B,hr,hs,fm,ft]

lemma sumB (U : UG I) :
    ∑ i, ∑ j, B C (mu i j) (mu i j) U = 1 - ((C.dimension:ℂ) ^ 2)⁻¹ := by
  let R := rotatedDensity C U
  obtain ⟨hr,ht,h2⟩ := props C U
  change Rᴴ = R at hr
  change R.trace = 1 at ht
  change R * R = _ at h2
  have tr (i j : I) (X : Mat I) : (mu i j * X).trace = X j i := by
    simp [Matrix.trace,diag_apply,mu,Matrix.mul_apply,single_apply,ite_mul,ite_and]
  have e (i j : I) : B C (mu i j) (mu i j) U =
      R i i * R j j - (C.dimension:ℂ)⁻¹ * R i j * R j i := by
    have t : (mu i j)ᴴ = mu j i := by simp [mu]
    simp only [B,t,Matrix.mul_assoc,tr]
    change (R * (mu i j * R)) i j - _ = _
    congr 1
    have u (t : I) : (mu i j * R) t j = if i = t then R j j else 0 := by simp [mu,Matrix.mul_apply,single_apply,ite_and,ite_mul]
    rw [Matrix.mul_apply]
    simp [u,mul_ite]
  have hs : ∑ i, R i i = 1 := ht
  have hq : ∑ i, ∑ j, R i j * R j i = (C.dimension:ℂ)⁻¹ := by
    change (R * R).trace = _
    rw [h2,trace_smul,ht,smul_eq_mul,mul_one]
  simp only [e,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,hs,mul_one,hq,sq,_root_.mul_inv_rev]

lemma summed : ∑ i, ∑ j, avg C (mu i j) (mu i j) = 1 - ((C.dimension:ℂ) ^ 2)⁻¹ := by
  unfold avg
  simp_rw [← integral_finsetSum _ (fun _ _ => bi C _ _)]
  rw [← integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => bi C _ _)]
  simp [sumB]

lemma coeffs [Nonempty I] :
    ∃ a c : ℂ, (∀ X Y, avg C X Y = a * (Xᴴ * Y).trace + c * Xᴴ.trace * Y.trace) ∧
    a + c * (Fintype.card I:ℂ) = 0 ∧
    a * (Fintype.card I:ℂ)^2 + c * (Fintype.card I:ℂ) =
      1 - ((C.dimension:ℂ)^2)⁻¹ := by
  obtain ⟨a,c,h⟩ := invariantForm _ (form C) (inv C)
  refine ⟨a,c,h,?_,?_⟩
  · have hz : avg C 1 1 = 0 := by
      unfold avg
      have hh (U : UG I) : B C 1 1 U = 0 := by
        obtain ⟨_,ht,h2⟩ := props C U
        simp [B,h2,ht,trace_smul]
      simp [hh]
    rw [h,conjTranspose_one,Matrix.one_mul,trace_one,← add_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (by positivity)
  · have hm (i j : I) : avg C (mu i j) (mu i j) = a + if i = j then c else 0 := by
      rw [h,mu,conjTranspose_single,star_one,single_mul_single_same,one_mul]
      have tr (i j : I) : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
        simp [Matrix.trace,diag_apply,single_apply,ite_and,eq_comm]
      by_cases g : i = j
      · subst j; simp [tr]
      simp [tr,g,Ne.symm g]
    have he := summed C
    simp only [hm,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true] at he
    linear_combination he

lemma frob (X : Mat I) : (frobeniusSq X:ℂ) = (Xᴴ * X).trace := by
  simp only [frobeniusSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply]
  rw [Finset.sum_comm]

def block (R X : Mat I) :=
  (C.dimension:ℂ) • (R * X * R - (R * X * R).trace • R)

lemma norm (X : Mat I) (U : UG I) :
    (frobeniusSq (block C (rotatedDensity C U) X):ℂ) = B C X X U := by
  let R := rotatedDensity C U
  let d := (C.dimension:ℂ)
  obtain ⟨hr,ht,h2⟩ := props C U
  change Rᴴ = R at hr
  change R.trace = 1 at ht
  change R * R = d⁻¹ • R at h2
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  let Y := R * X * R
  have yt : Y.trace = d⁻¹ * (X * R).trace := by
    unfold Y
    rw [trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm]
  have hy : Yᴴ = R * Xᴴ * R := by unfold Y; rw [conjTranspose_mul,conjTranspose_mul,hr,Matrix.mul_assoc]
  have ty : Yᴴ.trace = d⁻¹ * (Xᴴ * R).trace := by
    rw [hy,trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm]
  have e : (Yᴴ * Y).trace = d⁻¹ * (d⁻¹ * (Xᴴ * R * X * R).trace) := by
    have hy' : Yᴴ * Y = d⁻¹ • (R * (Xᴴ * R * X) * R) := by
      rw [hy]
      unfold Y
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ R R,h2,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [hy',trace_smul,smul_eq_mul,trace_mul_cycle,h2,Matrix.smul_mul,trace_smul,
      smul_eq_mul,trace_mul_comm]
  have l : Yᴴ * R = d⁻¹ • Yᴴ := by rw [hy,Matrix.mul_assoc _ R R,h2,Matrix.mul_smul]
  have r : R * Y = d⁻¹ • Y := by unfold Y; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h2,Matrix.smul_mul,Matrix.smul_mul]
  rw [frob]
  change ((d • (Y - Y.trace • R))ᴴ * (d • (Y - Y.trace • R))).trace =
    (Xᴴ * R * X * R).trace - d⁻¹ * (Xᴴ * R).trace * (X * R).trace
  have sd : star d = d := by simp [d]
  have sy : star Y.trace = Yᴴ.trace := by simp
  rw [conjTranspose_smul,sd,conjTranspose_sub,conjTranspose_smul,sy,hr,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,l,r,h2]
  simp only [trace_smul,trace_sub,e,ht,ty,yt,smul_eq_mul]
  field_simp
  <;> ring

def scale (I : Type) [Fintype I] (d : ℕ) : ℝ :=
  if Fintype.card I = 1 then 0 else
    (1 - ((d:ℝ)^2)⁻¹) / ((Fintype.card I:ℝ)^2 - 1)

lemma value [Nonempty I] (X : Mat I) : avg C X X =
    ((scale I C.dimension * (frobeniusSq X -
      Complex.normSq X.trace / (Fintype.card I:ℝ)) : ℝ):ℂ) := by
  obtain ⟨a,c,h,hz,ht⟩ := coeffs C
  rw [h,scale]
  split
  · rename_i hm
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hm
    letI : Unique I := ⟨⟨i⟩,hi⟩
    rw [hm,Nat.cast_one,mul_one] at hz
    have hh : a = -c := eq_neg_of_add_eq_zero_left hz
    simp [hh,Matrix.trace,Matrix.mul_apply,conjTranspose_apply]
    <;> ring
  · rename_i hm
    have hp : (1:ℝ) < (Fintype.card I:ℝ) := by
      have : 0 < Fintype.card I := Fintype.card_pos
      exact_mod_cast (show 1 < Fintype.card I by omega)
    have h0 : (Fintype.card I:ℂ)^2 - 1 ≠ 0 := by
      exact_mod_cast (show (Fintype.card I:ℝ)^2 - 1 ≠ 0 by nlinarith)
    have ha : a = (1 - ((C.dimension:ℂ)^2)⁻¹) / ((Fintype.card I:ℂ)^2 - 1) := by
      apply (eq_div_iff h0).mpr
      linear_combination ht - hz
    have hc : c = -a / (Fintype.card I:ℂ) := by
      apply (eq_div_iff (by positivity : (Fintype.card I:ℂ) ≠ 0)).mpr
      linear_combination hz
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,← ha,← frob,
      Complex.normSq_eq_conj_mul_self,hc,trace_conjTranspose,← starRingEnd_apply]
    ring

lemma splitBlock (A : L → Matrix J I ℂ) (U : UG I) :
    frobeniusSq (decoupling A C.dimension (rotatedDensity C U)) =
    ∑ i, ∑ j, (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re := by
  simp only [← norm,Complex.ofReal_re,frobeniusSq,decoupling,block,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,Matrix.mul_assoc,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ f : I → L → ℝ, (∑ x, ∑ j, f x j) = ∑ j, ∑ x, f x j from fun _ => Finset.sum_comm]

end DecMom
open DecMom
theorem exactMoment [Nonempty I] [Nonempty J] (A : L → Matrix J I ℂ)
     (C : CodeProjection I) :
    Integrable (fun U => frobeniusSq (decoupling A C.dimension (rotatedDensity C U)))
      (Schur.unitaryHaar (Fintype.card I)) ∧
    codeAverage C (fun rho => frobeniusSq (decoupling A C.dimension rho)) =
      if Fintype.card I = 1 then 0 else
      ((1 - ((C.dimension : ℝ) ^ 2)⁻¹) / ((Fintype.card I : ℝ) ^ 2 - 1)) *
        ∑ i, ∑ j, (frobeniusSq ((A i)ᴴ * A j) -
          Complex.normSq (((A i)ᴴ * A j).trace) / (Fintype.card I : ℝ)) := by
  unfold codeAverage
  simp_rw [splitBlock]
  have hi (i j : L) : Integrable (fun U => (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re) (Schur.unitaryHaar (Fintype.card I)) := (bi C ((A i)ᴴ * A j) ((A i)ᴴ * A j)).re
  have hr (i : L) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hr i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  have he (i : L) :
      (∫ U, ∑ j, (B C ((A i)ᴴ * A j) ((A i)ᴴ * A j) U).re
        ∂Schur.unitaryHaar (Fintype.card I)) =
      scale I C.dimension * ∑ j, (frobeniusSq ((A i)ᴴ * A j) -
          Complex.normSq (((A i)ᴴ * A j).trace) / (Fintype.card I:ℝ)) := by
    rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    refine Eq.trans (integral_re (bi C ((A i)ᴴ * A j) ((A i)ᴴ * A j))) ?_
    exact congrArg Complex.re (value C _)
  simp_rw [he]
  rw [← Finset.mul_sum,scale]
  split <;> simp


namespace DecMom
lemma traceIdentity (A : L → Matrix J I ℂ) :
    ∑ i, ∑ j, frobeniusSq ((A i)ᴴ * A j) =
    frobeniusSq (∑ i, A i * (A i)ᴴ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,frob,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma mixedNorm (A : L → Matrix J I ℂ) :
    frobeniusSq (krausApply A (mixed I)) =
      ((Fintype.card I:ℝ)^2)⁻¹ * (∑ i, ∑ j, frobeniusSq ((A i)ᴴ * A j)) := by
  rw [traceIdentity]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
    frob,krausApply,mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← Finset.smul_sum,
    conjTranspose_smul,star_inv₀,star_natCast,trace_smul,smul_eq_mul,_root_.mul_inv_rev,sq,mul_assoc]

lemma nn (X : Mat I) : 0 ≤ frobeniusSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end DecMom

theorem aux4e2a [Nonempty I] [Nonempty J]
    (A : L → Matrix J I ℂ) 
    (C : CodeProjection I) :
    Integrable (fun U => frobeniusSq (decoupling A C.dimension (rotatedDensity C U)))
      (Schur.unitaryHaar (Fintype.card I)) ∧
    codeAverage C (fun rho => frobeniusSq (decoupling A C.dimension rho)) ≤
      frobeniusSq (krausApply A (mixed I)) := by
  obtain ⟨hi,he⟩ := exactMoment A C
  refine ⟨hi,?_⟩
  rw [he]
  split
  · exact nn _
  rename_i hm'
  let m := (Fintype.card I:ℝ)
  let d := (C.dimension:ℝ)
  have h1 : 1 < m := by
    have : 0 < Fintype.card I := Fintype.card_pos
    unfold m
    exact_mod_cast (show 1 < Fintype.card I by omega)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ C.dimension from C.positive)
  have hle : d ≤ m := by unfold d m; exact_mod_cast C.le_ambient
  have h2 : 0 < m^2 - 1 := by nlinarith
  have hd' : 1 ≤ d^2 := by nlinarith
  have hd2 : 0 < d^2 := by linarith
  have hm2 : 0 < m^2 := by linarith
  have hp : 0 ≤ (1 - (d^2)⁻¹) / (m^2 - 1) :=
    div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd')) h2.le
  have hu : (1 - (d^2)⁻¹) / (m^2 - 1) ≤ (m^2)⁻¹ := by
    rw [← one_div (m^2),div_le_div_iff₀ h2 hm2,sub_mul,one_mul,one_mul,
      inv_mul_eq_div]
    have : 1 ≤ m^2 / d^2 := (one_le_div hd2).mpr (by nlinarith)
    linarith
  rw [mixedNorm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => nn _))
  apply mul_le_mul_of_nonneg_left _ hp
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    sub_le_self _ (div_nonneg (Complex.normSq_nonneg _) (by positivity))


end Moment

namespace Average
open Matrix MeasureTheory Recover.RecoveryChain Recover.Direct Moment.DecMom
open scoped Matrix.Norms.L2Operator
abbrev Sq (T : Type) := Matrix T T ℂ
local instance probability (m : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar m) := ⟨Measure.haarMeasure_self⟩
set_option maxHeartbeats 1200000

lemma variance (X B : Sq I) (hx : X.PosSemidef) (ht : X.trace = 1) :
    Complex.normSq (B*X).trace ≤ (B*X*Bᴴ).trace.re := by
  let z := (B*X).trace
  have e : (X * Bᴴ).trace = conj z := by
    rw [show X * Bᴴ = (B * X)ᴴ by rw [conjTranspose_mul,hx.isHermitian.eq],trace_conjTranspose]
    rfl
  have h := (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same (B - z • 1)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,trace_sub,trace_sub,trace_smul,trace_smul,
    trace_sub,trace_smul,ht,e,smul_eq_mul,smul_eq_mul,smul_eq_mul,← starRingEnd_apply,
    mul_one,sub_self,mul_zero,sub_zero,show conj z * (B*X).trace = (Complex.normSq z:ℂ) from
      Complex.normSq_eq_conj_mul_self.symm,Complex.sub_re,Complex.ofReal_re] at h
  exact sub_nonneg.mp h

variable (C : CodeProjection I)
def rotated (U : UG I) : CodeProjection I where
  dimension := C.dimension
  positive := C.positive
  le_ambient := C.le_ambient
  projector := unitaryOn U * C.projector * (unitaryOn U)ᴴ
  hermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,C.hermitian.eq,Matrix.mul_assoc]
  idempotent := by
    have hu : (unitaryOn (I := I) U)ᴴ * unitaryOn U = 1 := by
      have he := onMul (I := I) U⁻¹ U
      rw [inv_mul_cancel] at he
      refine Eq.trans he.symm ?_
      ext i j
      change (1 : Matrix (Fin (Fintype.card I)) _ ℂ) _ _ = _
      simp [Matrix.one_apply]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (unitaryOn U),hu,
      Matrix.mul_one,Matrix.mul_assoc _ C.projector C.projector,C.idempotent]
  trace_eq := by
    have hu : (unitaryOn (I := I) U)ᴴ * unitaryOn U = 1 := by
      have he := onMul (I := I) U⁻¹ U
      rw [inv_mul_cancel] at he
      refine Eq.trans he.symm ?_
      ext i j
      change (1 : Matrix (Fin (Fintype.card I)) _ ℂ) _ _ = _
      simp [Matrix.one_apply]
    rw [trace_mul_cycle,hu,Matrix.one_mul,C.trace_eq]

lemma code (U : UG I) : codeDensity (rotated C U) = rotatedDensity C U := by
  simp only [codeDensity,rotated,rotatedDensity,Matrix.mul_smul,Matrix.smul_mul]
lemma pos (U : UG I) : (rotatedDensity C U).PosSemidef := by
  rw [← code]
  exact (Recover.Direct.props _).1

variable (A : L → Matrix J I ℂ)
def success (U : UG I) := (krausApply A (rotatedDensity C U)).trace.re
lemma successInt : Integrable (success C A) (Schur.unitaryHaar (Fintype.card I)) := by
  have h : Continuous (success C A) := by
    have h' := rc C
    unfold success krausApply
    fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma scoreBound {n : ℕ} (D : Fin n → Matrix I J ℂ) (hD : IsKrausFamily D) (U : UG I) :
    stateEntanglementFidelity (krausApply D ∘ krausApply A) (rotatedDensity C U) ≤ success C A U := by
  let E := fun u : L × Fin n => D u.2 * A u.1
  have e : success C A U = (krausApply E (rotatedDensity C U)).trace.re := by
    rw [show krausApply E = krausApply D ∘ krausApply A from (comp A D).symm,Function.comp_apply,
      traceDec D hD]
    rfl
  rw [e,Recover.RecoveryChain.eval,krausApply,trace_sum,Complex.re_sum,Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    rw [sc _ (pos C U)]
    exact variance _ _ (pos C U) (Moment.DecMom.props C U).2.1

lemma recoveryInt [Nonempty I] :
    Integrable (fun U => recoveredEntanglementFidelity (krausApply A) (rotatedDensity C U))
      (Schur.unitaryHaar (Fintype.card I)) := by
  let f := fun U => recoveredEntanglementFidelity (krausApply A) (rotatedDensity C U)
  have hn (U : UG I) : (vals (krausApply A) (rotatedDensity C U)).Nonempty := by
    obtain ⟨D,hD⟩ := hasDec (I := I) J
    exact ⟨_,D,hD,rfl⟩
  have lc : LowerSemicontinuous f := by
    intro U
    apply lowerSemicontinuousAt_iff.mpr
    intro y hy
    obtain ⟨_,⟨D,⟨n,E,hE,he⟩,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup (hn U) hy
    have hD : D = krausApply E := funext he
    have hc : Continuous (fun V => stateEntanglementFidelity (D ∘ krausApply A) (rotatedDensity C V)) := by
      simp_rw [hD,Recover.RecoveryChain.eval,fun V => sc _ (pos C V)]
      have hh := rc C
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      apply Complex.continuous_normSq.comp
      fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with V hv
    exact lt_of_lt_of_le hv (le_csSup (bounded A _) ⟨D,⟨n,E,hE,he⟩,rfl⟩)
  refine (successInt C A).mono' lc.measurable.aestronglyMeasurable ?_
  filter_upwards with U
  have nn : 0 ≤ f U := by
    obtain ⟨D,hD⟩ := hasDec (I := I) J
    apply le_trans _ (le_csSup (bounded A (rotatedDensity C U)) ⟨D,hD,rfl⟩)
    obtain ⟨n,E,_,he⟩ := hD
    rw [show D = krausApply E from funext he,Recover.RecoveryChain.eval]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Recover.FidelitySum.pos _ _
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  apply csSup_le (hn U)
  rintro _ ⟨D,⟨n,E,hE,he⟩,rfl⟩
  rw [show D = krausApply E from funext he]
  exact scoreBound C A E hE U


lemma firstMoment [Nonempty I] :
    ∫ U, rotatedDensity C U ∂Schur.unitaryHaar (Fintype.card I) = mixed I := by
  let μ := Schur.unitaryHaar (Fintype.card I)
  let R := ∫ U, rotatedDensity C U ∂μ
  have hi : Integrable (rotatedDensity C) μ :=
    (rc C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have invR (V : Matrix.unitaryGroup I ℂ) : V.val * R * V.valᴴ = R := by
    obtain ⟨H,hH⟩ := liftU V
    have hm : μ.IsMulLeftInvariant := by unfold μ Schur.unitaryHaar; infer_instance
    let f : Sq I →ₗ[ℂ] Sq I :=
      { toFun := fun X => V.val * X * V.valᴴ
        map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
        map_smul' := by intros; simp [Matrix.mul_smul,Matrix.smul_mul] }
    refine (f.toContinuousLinearMap.integral_comp_comm hi).symm.trans ?_
    refine Eq.trans ?_ (integral_mul_left_eq_self (rotatedDensity C) H (μ := μ))
    apply integral_congr_ae
    filter_upwards with U
    change V.val * rotatedDensity C U * V.valᴴ = rotatedDensity C (H*U)
    simp only [rotatedDensity,onMul,hH,conjTranspose_mul,Matrix.mul_assoc]
  have ht : R.trace = 1 := by
    refine ((Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap.integral_comp_comm hi).symm.trans ?_
    change ∫ U, (rotatedDensity C U).trace ∂μ = 1
    simp [fun U => (Moment.DecMom.props C U).2.1,μ]
  have diag (i k : I) : R k k = R i i := by
    let p := Equiv.swap i k
    let U : Sq I := Matrix.of fun x y => if p.symm x = y then 1 else 0
    have hu : U ∈ Matrix.unitaryGroup I ℂ := by
      rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
      ext x y
      simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,Matrix.one_apply,apply_ite,eq_comm]
    have act : (U * R * Uᴴ) i i = R (p.symm i) (p.symm i) := by
      simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,mul_ite,apply_ite]
    have e : U * R * Uᴴ = R := invR ⟨U,hu⟩
    simpa [e,p] using act.symm
  change R = mixed I
  ext i j
  by_cases h : j = i
  · subst j
    have t : (Fintype.card I:ℂ) * R i i = 1 := by
      simpa [Matrix.trace,Matrix.diag,diag i] using ht
    simp only [mixed,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
    exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans t)
  let d : I → ℂ := fun x => if x = i then -1 else 1
  let U := diagonal d
  have hu : Uᴴ = U := by
    ext x y
    by_cases e : x = y
    · subst y; by_cases g : x = i <;> simp [U,d,g]
    simp [U,conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  have un : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,hu]
    unfold U
    rw [diagonal_mul_diagonal,show (fun x => d x * d x) = fun _ => 1 by funext t; unfold d; split <;> simp,diagonal_one]
  have e : U * R * Uᴴ = R := invR ⟨U,un⟩
  have a := congrArg (fun X : Sq I => X i j) e
  rw [hu] at a
  simp [U,Matrix.mul_diagonal,Matrix.diagonal_mul,d,h] at a
  simp [mixed,Matrix.one_apply,Ne.symm h]
  linear_combination -a / 2

lemma mean [Nonempty I] :
    ∫ U, success C A U ∂Schur.unitaryHaar (Fintype.card I) = (krausApply A (mixed I)).trace.re := by
  let f : Sq I →ₗ[ℂ] ℂ :=
    { toFun := fun X => (krausApply A X).trace
      map_add' := by intros; simp [krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [krausApply,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum] }
  have hi : Integrable (rotatedDensity C) (Schur.unitaryHaar (Fintype.card I)) :=
    (rc C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := f.toContinuousLinearMap.integral_comp_comm hi
  rw [firstMoment C] at he
  exact (integral_re (f.toContinuousLinearMap.integrable_comp hi)).trans (congrArg Complex.re he)

lemma trace_le (X P : Sq I) (h : X * P = X) (hp : Pᴴ = P) (h2 : P * P = P) (t : ℝ) :
    2*t*traceNorm X ≤ t^2 * P.trace.re + frobeniusSq X := by
  let Y := cfc Real.sqrt (Xᴴ*X)
  obtain ⟨hy,he⟩ := Recover.Direct.root _ (posSemidef_conjTranspose_mul_self X)
  change Y * Y = Xᴴ * X at he
  have hy' : Yᴴ = Y := hy.isHermitian.eq
  have hyp : Y * P = Y := by
    have hz : Y * (1-P) = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,hy',← Matrix.mul_assoc,Matrix.mul_assoc _ Y Y,he,
        Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_sub X,Matrix.mul_one,h,sub_self,Matrix.mul_zero,Matrix.mul_zero]
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
    exact hz.symm
  have hpy : P * Y = Y := by
    simpa only [conjTranspose_mul,hy',hp] using congrArg Matrix.conjTranspose hyp
  have hh := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
    (Y - (t:ℂ) • P)).trace_nonneg).1
  simp only [conjTranspose_sub,conjTranspose_smul,hy',hp,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,h2,hpy,hyp,he,
    ← Recover.Direct.frob,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  change 2*t*Y.trace.re ≤ _
  linarith

lemma smallSupport (t : ℝ) :
    2*t*traceNorm (decoupling A C.dimension (codeDensity C)) ≤
      t^2 * ((C.dimension:ℝ) * Fintype.card L) +
        frobeniusSq (decoupling A C.dimension (codeDensity C)) := by
  let P := kronecker C.projector (1 : Sq L)
  have hp : Pᴴ = P := by
    have h1 := posSemidef_conjTranspose_mul_self C.projector
    rw [C.hermitian.eq,C.idempotent] at h1
    exact (h1.kronecker Matrix.PosSemidef.one).isHermitian.eq
  have h2 : P * P = P := by
    unfold P Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul,C.idempotent,Matrix.mul_one]
  have ht : P.trace.re = (C.dimension:ℝ) * Fintype.card L := by
    unfold P Matrix.kronecker
    rw [trace_kronecker,C.trace_eq,trace_one]
    simp
  rw [← ht]
  apply trace_le _ _ _ hp h2
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [P,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  let R := codeDensity C
  let B := R * (A i)ᴴ * A j * R
  have hR : R * C.projector = R := (Recover.Direct.props C).2.1
  have hB : B * C.projector = B := by unfold B; rw [Matrix.mul_assoc,hR]
  change (∑ k, ((C.dimension:ℂ) * (B x k - B.trace * R x k)) * C.projector k y) =
    (C.dimension:ℂ) * (B x y - B.trace * R x y)
  simp only [mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  change (C.dimension:ℂ) * ((B * C.projector) x y - B.trace * (R * C.projector) x y) = _
  rw [hB,hR]

lemma optimize (x r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2*t*x ≤ t^2*r + b) :
    x ≤ Real.sqrt r * Real.sqrt b := by
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hpos := lt_of_not_ge hx
  rcases hr.eq_or_lt with e|e
  · have hh := h ((b+1)/(2*x)) (by positivity)
    rw [← e,mul_zero,zero_add] at hh
    field_simp at hh
    linarith
  have hh := h (x/r) (by positivity)
  field_simp at hh
  have he : (Real.sqrt r * Real.sqrt b)^2 = r*b := by
    rw [mul_pow,Real.sq_sqrt hr,Real.sq_sqrt hb]
  nlinarith [show 0 ≤ Real.sqrt r * Real.sqrt b by positivity]

lemma random [Nonempty I] [Nonempty J] :
    Integrable (fun U => recoveredEntanglementFidelity (krausApply A) (rotatedDensity C U))
      (Schur.unitaryHaar (Fintype.card I)) ∧
    (krausApply A (mixed I)).trace.re -
      Real.sqrt ((C.dimension : ℝ) * Fintype.card L) * Real.sqrt (frobeniusSq (krausApply A (mixed I))) ≤
        codeAverage C (recoveredEntanglementFidelity (krausApply A)) := by
  have hi := recoveryInt C A
  refine ⟨hi,?_⟩
  rw [sub_le_comm]
  apply optimize _ _ _ (by positivity) (by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  intro t ht
  obtain ⟨hint,hb⟩ := Moment.aux4e2a A C
  have h := integral_mono (((successInt C A).sub hi).const_mul (2*t))
    ((integrable_const (t^2 * ((C.dimension:ℝ) * Fintype.card L))).add hint) (by
      intro U
      have hh := Recover.aux7bc0 A (rotated C U)
      have hz := smallSupport (rotated C U) A t
      rw [code] at hh hz
      exact (mul_le_mul_of_nonneg_left (sub_le_comm.mp hh) (by positivity : (0:ℝ) ≤ 2*t)).trans hz)
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,integral_const_mul,
    integral_sub (successInt C A) hi,mean C A,integral_add (integrable_const _) hint,integral_const,
    probReal_univ,one_smul] at h
  exact h.trans (add_le_add_right hb _)
end Average

namespace Block

theorem local70d7 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) (n : ℕ) (hn : 0 < n) :
    ((weakTypicalWords P epsilon n).card : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * (shannon P + epsilon)) := by
  let H := shannon P
  have hx : ∃ x, (2:ℝ) ^ (-(H + epsilon)) < P x := by
    by_contra! h
    have hle : ∑ i, P i * Real.logb 2 (P i) ≤ ∑ i, P i * (-(H + epsilon)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hP i).eq_or_lt with hi|hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left
        ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hi).2 (h i)) hi.le
    rw [← Finset.sum_mul,hsum,one_mul] at hle
    unfold H shannon at hle
    linarith
  obtain ⟨x,hx⟩ := hx
  let a := (2:ℝ) ^ (-(n:ℝ) * (H + epsilon))
  let T := weakTypicalWords P epsilon n
  have hp (w : Fin n → L) : 0 ≤ wordProbability P w :=
    Finset.prod_nonneg (fun i _ => hP (w i))
  have hstrict : a < wordProbability P (fun _ : Fin n => x) := by
    unfold a wordProbability
    rw [show -(n:ℝ)*(H+epsilon) = -(H+epsilon)*(n:ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    exact pow_lt_pow_left₀ hx (by positivity) hn.ne'
  have ht : (∑ w : Fin n → L, if w ∈ T then a else 0) <
      ∑ w : Fin n → L, wordProbability P w := by
    apply Finset.sum_lt_sum
    · intro w _
      split
      · rename_i hw
        exact (Finset.mem_filter.mp hw).2.1
      · exact hp w
    · refine ⟨fun _ => x,Finset.mem_univ _,?_⟩
      split
      · exact hstrict
      · exact lt_trans (by unfold a; positivity) hstrict
  have norm : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  rw [norm,← Finset.sum_filter,show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp,
    Finset.sum_const,nsmul_eq_mul] at ht
  unfold a at ht
  rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv] at ht
  have hz := (div_lt_iff₀ (by positivity : 0 < (2:ℝ) ^ ((n:ℝ)*(H+epsilon)))).mp ht
  rwa [one_mul] at hz

namespace TypicalTail

def mgf (P D : L → ℝ) (t : ℝ) := ∑ i, P i * Real.exp (t * D i)

theorem tilt (P D : L → ℝ) (hn : ∑ i, P i = 1)
    (h : ∑ i, P i * D i < 0) : ∃ t : ℝ, 0 < t ∧ mgf P D t < 1 := by
  have hd : HasDerivAt (mgf P D) (∑ i, P i * D i) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => P i * Real.exp (t * D i))
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D i)).exp.const_mul (P i))
  obtain ⟨t,ht,hs⟩ := (eventually_mem_nhdsWithin.and
    (hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h))).exists
  change 0 < t at ht
  change t⁻¹ * (mgf P D (0 + t) - mgf P D 0) < 0 at hs
  rw [zero_add,show mgf P D 0 = 1 by simp [mgf,hn]] at hs
  exact ⟨t,ht,sub_neg.mp (lt_of_not_ge fun hh =>
    (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hh)) hs)⟩

def term (P D : L → ℝ) (t : ℝ) {n : ℕ} (w : Fin n → L) :=
  wordProbability P w * Real.exp (t * ∑ j, D (w j))

theorem total (P D : L → ℝ) (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → L, term P D t w) = mgf P D t ^ n := by
  have h := (Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun _ i => P i * Real.exp (t * D i))).symm
  simpa only [term,wordProbability,Finset.mul_sum,Real.exp_sum,mgf,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end TypicalTail

open TypicalTail

theorem local6bf1 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) < weakTypicalMass P epsilon n := by
  let H := shannon P
  let A := fun i => -Real.logb 2 (P i) - (H + epsilon)
  let B := fun i => (H - epsilon) + Real.logb 2 (P i)
  have ha : ∑ i, P i * A i < 0 := by
    simp only [A,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  have hb : ∑ i, P i * B i < 0 := by
    simp only [B,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  obtain ⟨s,hs,hs'⟩ := tilt P A hsum ha
  obtain ⟨t,ht,ht'⟩ := tilt P B hsum hb
  have hn0 (D : L → ℝ) (u : ℝ) : 0 ≤ mgf P D u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (Real.exp_pos _).le
  let r := (1 + max (mgf P A s) (mgf P B t)) / 2
  have hr : 0 < r := by
    have := le_trans (hn0 A s) (le_max_left (mgf P A s) (mgf P B t))
    unfold r
    linarith
  have hm := max_lt hs' ht'
  have hmr : max (mgf P A s) (mgf P B t) < r := by unfold r; linarith
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr (by unfold r; linarith)),?_⟩
  intro n hn
  let T := weakTypicalWords P epsilon n
  have bound (w : Fin n → L) : wordProbability P w ≤
      (if w ∈ T then wordProbability P w else 0) + term P A s w + term P B t w := by
    have hw : 0 ≤ wordProbability P w := Finset.prod_nonneg fun i _ => hP (w i)
    have hterm (D : L → ℝ) (u : ℝ) : 0 ≤ term P D u w :=
      mul_nonneg hw (Real.exp_pos _).le
    have hbig (D : L → ℝ) (u : ℝ) (hu : 0 < u) (hd : 0 < ∑ j, D (w j)) :
        wordProbability P w ≤ term P D u w :=
      le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (mul_pos hu hd).le)
    split
    · exact le_trans (le_add_of_nonneg_right (hterm A s)) (le_add_of_nonneg_right (hterm B t))
    rename_i hout
    rw [zero_add]
    rcases hw.eq_or_lt with hz|hp
    · exact hz.ge.trans (add_nonneg (hterm A s) (hterm B t))
    by_cases h1 : 0 < ∑ j, A (w j)
    · exact (hbig A s hs h1).trans (le_add_of_nonneg_right (hterm B t))
    by_cases h2 : 0 < ∑ j, B (w j)
    · exact (hbig B t ht h2).trans (le_add_of_nonneg_left (hterm A s))
    exfalso
    apply hout
    simp only [A,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,not_lt] at h1 h2
    have hl : Real.logb 2 (wordProbability P w) = ∑ j, Real.logb 2 (P (w j)) :=
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hp.ne')
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · by_contra! h
      have hlt := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hp h
      rw [hl,Real.logb_rpow (by norm_num) (by norm_num)] at hlt
      unfold H at h1
      linarith
    · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mp
      rw [hl]
      unfold H at h2
      linarith
  have hsumw : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rw [hsumw,Finset.sum_add_distrib,Finset.sum_add_distrib,total,total,← Finset.sum_filter,
    show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp] at hall
  have ha' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).1 (hn0 A s) hn.ne'
  have hb' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).2 (hn0 B t) hn.ne'
  rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log hr]
  change 1 - 2 * r ^ n < ∑ w ∈ T, wordProbability P w
  linarith

open Matrix
open scoped ComplexConjugate
namespace Exchange
attribute [local instance] Classical.decEq
variable {K F X : Type*} [Fintype K] [Fintype F] [Fintype X] [DecidableEq K] [DecidableEq F]

def g (z : ℂ) : ℝ := z.re * Real.logb 2 z.re

lemma spectral (M : Matrix K K ℂ) (h : M.IsHermitian) :
    vnEntropy M = -((M.charpoly.roots.map g).sum) := by
  let V : Matrix K K ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (f : ℝ → ℝ) : cfc f M =
      V * diagonal (fun i => (f (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum,
    h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map,Function.comp_def,g,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
  rfl

lemma gram (M : Matrix K F ℂ) :
    vnEntropy (M * Mᴴ) = vnEntropy (Mᴴ * M) := by
  rw [spectral _ (isHermitian_mul_conjTranspose_self _),
    spectral _ (isHermitian_conjTranspose_mul_self _)]
  have h := charpoly_mul_comm' M Mᴴ
  have r := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (charpoly_monic _).ne_zero),Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at r
  have e := congrArg (fun a : Multiset ℂ => (a.map g).sum) r
  have hz : g 0 = 0 := by simp [g]
  have zeros (n : ℕ) : ((n • ({0} : Multiset ℂ)).map g).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [hz]
  simpa [zeros] using e

lemma diagEnt (p : L → ℝ) : vnEntropy (diagonal (fun i => (p i:ℂ))) = shannon p := by
  have h : (diagonal (fun i => (p i:ℂ))).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext; simp [← starRingEnd_apply])
  have ne := (charpoly_monic (diagonal (fun i => (p i:ℂ)))).ne_zero
  rw [charpoly_diagonal] at ne
  rw [spectral _ h,Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ ne]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map,g,shannon,
    Function.comp_def,Complex.ofReal_re]
  rfl

def factor (I : Type) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I : ℝ)⁻¹ : ℂ)
lemma mixedSqrt (I : Type) [Fintype I] [DecidableEq I] :
    cfc Real.sqrt (mixed I) = factor I • (1 : Matrix I I ℂ) := by
  have alg (r : ℝ) : algebraMap ℝ (Matrix I I ℂ) r = (r:ℂ) • (1 : Matrix I I ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Complex.real_smul]
  have he : mixed I = algebraMap ℝ (Matrix I I ℂ) (Fintype.card I:ℝ)⁻¹ := by rw [alg]; simp [mixed]
  rw [he,cfc_algebraMap,alg]; rfl

def columns (A : L → Matrix J I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun p k => factor I * A k p.2 p.1

lemma state (A : L → Matrix J I ℂ) :
    idTensorSuperop (R := I) (krausApply A) (pureDensity (densityPurification (mixed I))) =
    columns A * (columns A)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,pureDensity,densityPurification,mixedSqrt,Matrix.smul_apply,
    smul_eq_mul,columns,Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [apply_ite,ite_mul]
  ring

lemma scale (I : Type) [Fintype I] :
    star (factor I) * factor I = (Fintype.card I:ℂ)⁻¹ := by
  simp only [factor,← starRingEnd_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

lemma dot (A : L → Matrix J I ℂ) (i j : L) :
    ((columns A)ᴴ * columns A) i j = ((A i)ᴴ * A j).trace * (Fintype.card I:ℂ)⁻¹ := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,star_mul]
  rw [← scale]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pos (X : Matrix J I ℂ) : 0 ≤ (Xᴴ * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

lemma diagonalGram (A : L → Matrix J I ℂ) (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    (columns A)ᴴ * columns A = diagonal (fun i => (krausWeight A i:ℂ)) := by
  ext i j
  rw [dot,Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    have he : (((A i)ᴴ*A i).trace.re:ℂ) = ((A i)ᴴ*A i).trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp (pos (A i))).2
    simp [krausWeight,he,div_eq_mul_inv]
  · rw [ho i j h,zero_mul]
end Exchange

theorem localbe03 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    (∀ i, 0 ≤ krausWeight A i) ∧ (∑ i, krausWeight A i) = 1 ∧
    shannon (krausWeight A) = exchangeEntropy (krausApply A) (mixed I) := by
  refine ⟨fun i => div_nonneg (Complex.nonneg_iff.mp (Exchange.pos (A i))).1 (by positivity),?_,?_⟩
  · unfold IsKrausFamily at hA
    unfold krausWeight
    rw [← Finset.sum_div,← Complex.re_sum,← Matrix.trace_sum,hA,Matrix.trace_one,Complex.natCast_re]
    exact div_self (by positivity)
  · rw [exchangeEntropy,Exchange.state,Exchange.gram,Exchange.diagonalGram A ho,Exchange.diagEnt]

namespace TypicalMap

lemma productTrace (A : L → Matrix J I ℂ) {n : ℕ} (w : Fin n → L) :
    ((tensorKraus A w)ᴴ * tensorKraus A w).trace =
      ∏ t, ((A (w t))ᴴ * A (w t)).trace := by
  have e (x : Fin n → I) :
      ((tensorKraus A w)ᴴ * tensorKraus A w) x x =
        ∏ t, ((A (w t))ᴴ * A (w t)) (x t) (x t) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorKraus]
    rw [Fintype.prod_sum (κ := fun _ : Fin n => J)
      (fun t y => star (A (w t) y (x t)) * A (w t) y (x t))]
    simp [Finset.prod_mul_distrib]
  simp only [Matrix.trace,Matrix.diag_apply,e]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => I)
    (fun t x => ((A (w t))ᴴ * A (w t)) x x)).symm

lemma prob (A : L → Matrix J I ℂ) {n : ℕ} (w : Fin n → L) :
    (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ).trace.re =
      wordProbability (krausWeight A) w := by
  have hc (i : L) : (((A i)ᴴ * A i).trace.re:ℂ) = ((A i)ᴴ * A i).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (Exchange.pos (A i))).2
  have he : ((wordProbability (krausWeight A) w : ℝ):ℂ) =
      (tensorKraus A w * mixed (Fin n → I) * (tensorKraus A w)ᴴ).trace := by
    rw [Matrix.trace_mul_cycle,mixed,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_smul,productTrace]
    simp only [wordProbability,krausWeight,Complex.ofReal_prod,Complex.ofReal_div,hc,
      Complex.ofReal_natCast,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Fintype.card_fun,Nat.cast_pow,smul_eq_mul]
    rw [div_eq_mul_inv]
    simp [mul_comm]
  rw [← he,Complex.ofReal_re]

lemma lengthBound (A : L → Matrix J I ℂ) (epsilon : ℝ) (n : ℕ) :
    operationLength (typicalOperation A epsilon n) ≤
      (weakTypicalWords (krausWeight A) epsilon n).card := by
  let T := weakTypicalWords (krausWeight A) epsilon n
  let e := T.equivFin
  refine Nat.sInf_le (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
    ∀ X, typicalOperation A epsilon n X = krausApply B X})
    ⟨fun i => tensorKraus A (e.symm i).val,fun X => ?_⟩
  unfold typicalOperation krausApply
  rw [e.symm.sum_comp (fun i : T =>
    tensorKraus A i.val * X * (tensorKraus A i.val)ᴴ)]
  simp [T]
  exact (Finset.sum_attach T (fun w => tensorKraus A w * X * (tensorKraus A w)ᴴ)).symm

end TypicalMap

theorem local9ae1 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      (operationLength (typicalOperation A epsilon n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (exchangeEntropy (krausApply A) (mixed I) + epsilon)) ∧
      1 - 2 * Real.exp (-(n : ℝ) * psi) ≤
        (typicalOperation A epsilon n (mixed (Fin n → I))).trace.re := by
  obtain ⟨hp,hs,hx⟩ := localbe03 A hA hm ho
  obtain ⟨psi,hpsi,hb⟩ := local6bf1 (krausWeight A) hp hs epsilon he
  refine ⟨psi,hpsi,fun n hn => ⟨?_,?_⟩⟩
  · rw [← hx]
    exact le_trans (Nat.cast_le.mpr (TypicalMap.lengthBound A epsilon n))
      (local70d7 (krausWeight A) hp hs epsilon he n hn).le
  · rw [typicalOperation,Matrix.trace_sum,Complex.re_sum]
    simp only [TypicalMap.prob]
    exact (hb n hn).le

open Matrix Finset
namespace SpectralWords
abbrev Mat (X : Type) := Matrix X X ℂ
variable {Y : Mat I}
def tensorPower (n : ℕ) (M : Mat I) := tensorDensity M n
lemma tensorMul (n : ℕ) (A B : Mat I) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower,tensorDensity, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l k => A (i l) k * B k (j l))]
  simp [prod_mul_distrib]

lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (wordProbability p w:ℂ)) := by
  ext i j
  simp only [tensorPower,tensorDensity,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    wordProbability,Complex.ofReal_prod,funext_iff]

lemma tensorOne (n : ℕ) :
    tensorPower n (1 : Mat I) = 1 := by
  ext i j
  simp only [tensorPower,tensorDensity,Matrix.one_apply,prod_ite_zero, mem_univ,forall_true_left,prod_const_one,funext_iff]

lemma tensorStar (n : ℕ) (A : Mat I) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp [tensorPower,tensorDensity,conjTranspose_apply]

lemma trOne (hY : IsDensityMatrix Y) : ∑ i, hY.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := hY.2
  rw [hY.1.isHermitian.trace_eq_sum_eigenvalues] at e
  exact e

lemma tensorState (hY : IsDensityMatrix Y) (n : ℕ) :
    ∃ h : (tensorPower n Y).IsHermitian, ∀ g : ℝ → ℝ,
      ∑ i, g ((h.eigenvalues i)) = ∑ w : Fin n → I, g (wordProbability hY.1.isHermitian.eigenvalues w) := by
  let p := hY.1.isHermitian.eigenvalues
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  let D := diagonal (fun w : Fin n → I => (wordProbability p w:ℂ))
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hu : Uᴴ * U = 1 := by unfold U; rw [← tensorStar,← tensorMul,hv,tensorOne]
  have sp : Y = V * diagonal (fun i => (p i:ℂ)) * Vᴴ := by
    have hs := hY.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have eq : tensorPower n Y = U * D * Uᴴ := by
    calc
      _ = tensorPower n (V * diagonal (fun i => (p i:ℂ)) * Vᴴ) := congrArg (tensorPower n) sp
      _ = _ := by rw [tensorMul,tensorMul,tensorDiag,tensorStar]
  have hd : D.PosSemidef := PosSemidef.diagonal (fun w => Complex.zero_le_real.mpr
    (prod_nonneg fun i _ => hY.1.eigenvalues_nonneg _))
  have ht : (tensorPower n Y).IsHermitian := by
    rw [eq]
    exact (hd.mul_mul_conjTranspose_same _).isHermitian
  refine ⟨ht,?_⟩
  intro g
  have hc : (tensorPower n Y).charpoly = D.charpoly := by
    rw [eq,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr := ht.roots_charpoly_eq_eigenvalues
  rw [hc] at hr
  have hd' : D.charpoly.roots = Multiset.map
      (fun w : Fin n → I => (wordProbability p w:ℂ)) Finset.univ.val := by
    unfold D
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) (hr.symm.trans hd')
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  exact e

lemma entropy (hY : IsDensityMatrix Y) :
    vnEntropy Y = shannon hY.1.isHermitian.eigenvalues := by
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (hY.1.isHermitian.eigenvalues i):ℂ)) * Vᴴ := by
    rw [hY.1.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,shannon]

lemma spectral (h : Y.IsHermitian) (g : ℝ → ℝ) :
    (cfc g Y).trace.re = ∑ i, g (h.eigenvalues i) ∧
    (cfc g Y * Y).trace.re = ∑ i, g (h.eigenvalues i) * h.eigenvalues i := by
  let V : Mat I := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh : cfc g Y =
      V * diagonal (fun i => (g (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have hy : Y = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  constructor
  · rw [hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
  · rw [hh]
    conv => lhs; arg 1; arg 1; arg 2; rw [hy]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hv,Matrix.mul_one,
      Matrix.mul_assoc V,diagonal_mul_diagonal,trace_mul_cycle,hv,Matrix.one_mul,
      trace_diagonal,Complex.re_sum]
    simp

end SpectralWords
open SpectralWords

theorem local990f [Nonempty I] (rho : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) <
        (weakTypicalProjector rho epsilon n * tensorDensity rho n).trace.re := by
  let P := hrho.1.isHermitian.eigenvalues
  obtain ⟨psi,hpsi,hm⟩ := local6bf1 P hrho.1.eigenvalues_nonneg (trOne hrho) epsilon he
  refine ⟨psi,hpsi,fun n hn => ?_⟩
  obtain ⟨h,hh⟩ := tensorState hrho n
  rw [weakTypicalProjector,entropy hrho]
  unfold tensorPower at h hh
  rw [(spectral h _).2,hh (fun x => (if
    (2:ℝ)^(-(n:ℝ)*(shannon P + epsilon)) ≤ x ∧ x ≤ (2:ℝ)^(-(n:ℝ)*(shannon P - epsilon))
    then 1 else 0) * x)]
  simpa only [weakTypicalMass,weakTypicalWords,Finset.sum_filter,ite_mul,one_mul,zero_mul] using hm n hn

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

lemma compress {S T P : Mat I} (hS : S.trace = 1) (hT : T.PosSemidef)
    (hD : (S - T).PosSemidef) (hp : Pᴴ = P) (h2 : P * P = P)
    (b : ℝ) (hb : 0 ≤ b) (hw : ((b:ℂ) • (1:Mat I) - P * S * P).PosSemidef) :
    (P*S).trace.re - 1 + T.trace.re ≤ (P*T*P).trace.re ∧
    frobeniusSq (P*T*P) ≤ b := by
  have ht (X : Mat I) (hx : X.PosSemidef) :
      0 ≤ (P*X).trace.re ∧ (P*X).trace.re ≤ X.trace.re := by
    have p := posSemidef_conjTranspose_mul_self P
    rw [hp,h2] at p
    refine ⟨posTrace p hx,?_⟩
    have q := posSemidef_conjTranspose_mul_self (1-P)
    rw [conjTranspose_sub,conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h2,sub_self,sub_zero] at q
    have z := posTrace q hx
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at z
    exact sub_nonneg.mp z
  have he : (P*T*P).trace = (P*T).trace := by rw [trace_mul_cycle,h2]
  have hd := (ht _ hD).2
  rw [Matrix.mul_sub,trace_sub,trace_sub,hS,Complex.sub_re,Complex.sub_re,Complex.one_re] at hd
  refine ⟨by rw [he]; linarith,?_⟩
  let R := P*T*P
  have r : R.PosSemidef := by simpa only [hp] using hT.mul_mul_conjTranspose_same P
  have w := hw.add (hD.mul_mul_conjTranspose_same P)
  rw [hp,Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel] at w
  have z := posTrace w r
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at z
  have hu : R.trace.re ≤ 1 := by
    have q := (Complex.nonneg_iff.mp hD.trace_nonneg).1
    rw [trace_sub,hS,Complex.sub_re,Complex.one_re] at q
    unfold R
    rw [he]
    exact (ht _ hT).2.trans (sub_nonneg.mp q)
  have hf : frobeniusSq R = (R*Rᴴ).trace.re := by
    simp only [frobeniusSq,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
      Complex.re_sum,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re]
  change frobeniusSq R ≤ b
  rw [hf,r.isHermitian.eq]
  exact (sub_nonneg.mp z).trans (mul_le_of_le_one_right hb hu)


lemma mix (I : Type) [DecidableEq I] [Fintype I] : (mixed I).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1 : Mat I)
  rw [conjTranspose_one,Matrix.one_mul] at h
  have hz : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  exact h.smul (by simpa using Complex.zero_le_real.mpr hz : (0:ℂ) ≤ (Fintype.card I:ℂ)⁻¹)

lemma output [Nonempty I] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) :
    IsDensityMatrix (krausApply A (mixed I)) := by
  unfold krausApply
  refine ⟨posSemidef_sum _ fun i _ => (mix I).mul_mul_conjTranspose_same _,?_⟩
  rw [trace_sum]
  simp only [trace_mul_cycle (A _) (mixed I)]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i, (A i)ᴴ * A i = 1 from ha,
    Matrix.one_mul,mixed,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by positivity)]

lemma tensorTr (S : Mat J) (hs : S.trace = 1) (n : ℕ) : (tensorDensity S n).trace = 1 := by
  simp only [Matrix.trace,diag_apply,tensorDensity] at hs ⊢
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => S j j)]
  simp [hs]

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

lemma len (A : L → Matrix J I ℂ) (epsilon : ℝ) (n : ℕ)
    (P : Mat (Fin n → J)) (hp : Pᴴ = P) :
    operationLength (fun X => P * typicalOperation A epsilon n X * P) ≤
      (weakTypicalWords (krausWeight A) epsilon n).card := by
  let T := weakTypicalWords (krausWeight A) epsilon n
  let e := T.equivFin
  refine Nat.sInf_le (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
    ∀ X, P * typicalOperation A epsilon n X * P = krausApply B X})
    ⟨fun i => P * tensorKraus A (e.symm i).val,fun X => ?_⟩
  unfold typicalOperation krausApply
  rw [e.symm.sum_comp (fun i : T =>
    P * tensorKraus A i.val * X * (P * tensorKraus A i.val)ᴴ)]
  simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,hp,Matrix.mul_assoc]
  exact (Finset.sum_attach T (fun w => P * (tensorKraus A w * (X * ((tensorKraus A w)ᴴ * P))))).symm

end Reduced
open Reduced

theorem aux71d1 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      (operationLength (reducedOperation A epsilon n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (exchangeEntropy (krausApply A) (mixed I) + epsilon)) ∧
      1 - 4 * Real.exp (-(n : ℝ) * psi) ≤
        (reducedOperation A epsilon n (mixed (Fin n → I))).trace.re ∧
      frobeniusSq (reducedOperation A epsilon n (mixed (Fin n → I))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (vnEntropy (krausApply A (mixed I)) - 3 * epsilon)) := by
  let S := krausApply A (mixed I)
  have hs : IsDensityMatrix S := output A hA
  obtain ⟨u,hu,hU⟩ := local9ae1 A hA hm ho epsilon he
  obtain ⟨v,hv,hV⟩ := local990f S hs epsilon he
  refine ⟨min u v, lt_min hu hv, fun n hn => ?_⟩
  let T := typicalOperation A epsilon n (mixed (Fin n → I))
  let P := weakTypicalProjector S epsilon n
  let b := (2:ℝ)^(-(n:ℝ)*(vnEntropy S - epsilon))
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨h,_⟩ := tensorState hs n
  obtain ⟨hp,h2,hw⟩ := window h ((2:ℝ)^(-(n:ℝ)*(vnEntropy S + epsilon))) b hb
  change Pᴴ = P at hp
  have ht : T.PosSemidef :=
    posSemidef_sum _ fun i _ => (mix _).mul_mul_conjTranspose_same _
  have hd : (tensorDensity S n - T).PosSemidef := by
    unfold S T typicalOperation
    rw [tensorOut,← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    exact posSemidef_sum _ fun i _ => (mix _).mul_mul_conjTranspose_same _
  obtain ⟨hl,hf⟩ := compress (P := P) (tensorTr S hs.2 n) ht hd hp h2 b hb hw
  have hM := (hU n hn).2
  change 1 - 2 * Real.exp (-(n:ℝ) * u) ≤ T.trace.re at hM
  have hN := hV n hn
  change 1 - 2 * Real.exp (-(n:ℝ) * v) < (P * tensorDensity S n).trace.re at hN
  refine ⟨?_,?_,hf.trans ?_⟩
  · obtain ⟨pp,ps,px⟩ := localbe03 A hA hm ho
    rw [← px]
    exact le_trans (Nat.cast_le.mpr (len A epsilon n P hp))
      (local70d7 _ pp ps epsilon he n hn).le
  · have hm' (x : ℝ) (hx : min u v ≤ x) :
        Real.exp (-(n:ℝ) * x) ≤ Real.exp (-(n:ℝ) * min u v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by simp))
    apply le_trans _ hl
    linarith [hm' u (min_le_left u v),hm' v (min_le_right u v)]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    apply mul_le_mul_of_nonpos_left _ (by simp)
    unfold S
    linarith


end Block
namespace Recover
open Matrix SpectralWords Finset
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

namespace RecoveryChain
open FidelitySum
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

end RecoveryChain
end Recover
open Matrix Block.Reduced Block.SpectralWords Recover.RecoveryChain


theorem aux7210 [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ (R : ℝ), 0 ≤ R → ∀ n : ℕ, 0 < n →
      ∀ C : CodeProjection (Fin n → I), C.dimension = ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ →
      Integrable (fun U => recoveredEntanglementFidelity (piSuperop (fun _ : Fin n => krausApply A))
        (rotatedDensity C U)) (Schur.unitaryHaar (Fintype.card (Fin n → I))) ∧
      ((reducedOperation A epsilon n (mixed (Fin n → I))).trace.re -
        Real.sqrt ((C.dimension : ℝ) * operationLength (reducedOperation A epsilon n)) *
          Real.sqrt (frobeniusSq (reducedOperation A epsilon n (mixed (Fin n → I)))) ≤
        codeAverage C (recoveredEntanglementFidelity (piSuperop (fun _ : Fin n => krausApply A)))) ∧
      1 - 4 * Real.exp (-(n : ℝ) * psi) -
        (2 : ℝ) ^ ((n : ℝ) / 2 *
          (R - coherentInformation (krausApply A) (mixed I) + 4 * epsilon)) ≤
        (reducedOperation A epsilon n (mixed (Fin n → I))).trace.re -
          Real.sqrt ((C.dimension : ℝ) * operationLength (reducedOperation A epsilon n)) *
            Real.sqrt (frobeniusSq (reducedOperation A epsilon n (mixed (Fin n → I)))) := by
  obtain ⟨psi,hp0,hb⟩ := Block.aux71d1 A hA hm ho epsilon he
  refine ⟨psi,hp0,fun R _ n hn C hd => ?_⟩
  obtain ⟨hlen,hmass,hf⟩ := hb n hn
  let S := krausApply A (mixed I)
  let P := weakTypicalProjector S epsilon n
  obtain ⟨hs,_⟩ := tensorState (output A hA) n
  obtain ⟨hp,h2,_⟩ := window hs ((2:ℝ)^(-(n:ℝ)*(vnEntropy S + epsilon)))
    ((2:ℝ)^(-(n:ℝ)*(vnEntropy S - epsilon))) (by positivity)
  change Pᴴ = P at hp
  change P * P = P at h2
  let T := weakTypicalWords (krausWeight A) epsilon n
  let W := fun w : Fin n → L => tensorKraus A w
  let N := reducedOperation A epsilon n
  have ht : typicalOperation A epsilon n = krausApply (fun i : T => W i) := by
    funext X
    exact (Finset.sum_coe_sort T (fun i => W i * X * (W i)ᴴ)).symm
  have heq : N = krausApply (fun i : T => P * W i) := by
    funext X
    change P * typicalOperation A epsilon n X * P = _
    rw [ht]
    simp only [krausApply,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,hp,Matrix.mul_assoc]
  have hex : ∃ B : Fin (operationLength N) → Matrix (Fin n → J) (Fin n → I) ℂ, ∀ X, N X = krausApply B X := by
    apply Nat.sInf_mem (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
        ∀ X, N X = krausApply B X})
    refine ⟨T.card,fun i => P * W (T.equivFin.symm i).val,fun X => ?_⟩
    rw [heq]
    exact (T.equivFin.symm.sum_comp (fun i : T => P * W i * X * (P * W i)ᴴ)).symm
  obtain ⟨B,hB⟩ := hex
  have hh := Average.random C B
  rw [Fintype.card_fin,← show N = krausApply B from funext hB] at hh
  rw [allWords]
  have hi := Average.recoveryInt C W
  refine ⟨hi,hh.2.trans ?_,sub_le_sub hmass ?_⟩
  · apply integral_mono hh.1 hi
    intro U
    let rho := rotatedDensity C U
    change recoveredEntanglementFidelity (fun X => P * typicalOperation A epsilon n X * P) rho ≤
      recoveredEntanglementFidelity (krausApply W) rho
    rw [ht]
    exact (pinch rho _ P hp h2).trans (Recover.RecoveryChain.restrict rho W T)
  · have hd' : (C.dimension:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
      rw [hd]
      exact Nat.floor_le (by positivity)
    refine le_trans (mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul hd' hlen (by positivity) (by positivity)))
      (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
    rw [← Real.sqrt_mul (by positivity),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold coherentInformation exchangeEntropy
    apply le_of_eq
    congr 1
    ring


namespace Ambient
open Matrix Block.Exchange
lemma gram (A : L → Matrix J I ℂ) :
    (krausApply A (mixed I)).trace.re ≤
    Real.sqrt ((Fintype.card I:ℝ) * Fintype.card L) * Real.sqrt (frobeniusSq (krausApply A (mixed I))) := by
  let M : Matrix J (L × I) ℂ := Matrix.of fun i a => A a.1 i a.2 * factor I
  have e : krausApply A (mixed I) = M * Mᴴ := by
    ext i j
    simp only [krausApply,mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,conjTranspose_apply,M,Matrix.of_apply,
      Fintype.sum_prod_type,star_mul,Finset.mul_sum]
    rw [← scale]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e,trace_mul_comm]
  have hf : frobeniusSq (M * Mᴴ) = frobeniusSq (Mᴴ * M) := by
    apply Complex.ofReal_injective
    rw [Recover.Direct.frob,Recover.Direct.frob,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hf]
  apply Average.optimize _ _ _ (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  intro t _
  let X := Mᴴ * M
  have h := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
    (X - (t:ℂ) • (1 : Matrix (L × I) (L × I) ℂ))).trace_nonneg).1
  have hx : Xᴴ = X := (posSemidef_conjTranspose_mul_self M).isHermitian.eq
  have he : X * X = Xᴴ * X := by rw [hx]
  rw [conjTranspose_sub,conjTranspose_smul,hx,conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,he,trace_sub,trace_sub,← Recover.Direct.frob] at h
  simp only [trace_sub,trace_smul,smul_eq_mul,trace_one,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.natCast_re,Complex.natCast_im,Fintype.card_prod,
    Nat.cast_mul] at h
  change 2*t*X.trace.re ≤ _ + frobeniusSq X
  linarith

lemma decay {c psi : ℝ} (hp : 0 < psi) (hc : c < 0) :
    Tendsto (fun n : ℕ => 1 - 4 * Real.exp (-(n : ℝ) * psi) -
      (2:ℝ)^((n:ℝ) / 2 * c)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := Real.tendsto_exp_atBot.comp (h.atTop_mul_const_of_neg (neg_lt_zero.mpr hp))
  have b := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
    (h.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hc (by norm_num : (0:ℝ)<2)))
  simpa only [Function.comp_def,neg_mul,mul_neg,show ∀ n : ℕ, (n:ℝ) / 2 * c = n * (c/2) by
    intro n; ring,mul_zero,sub_zero] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub (a.const_mul 4)).sub b

lemma full (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ C : CodeProjection I, C.dimension = Fintype.card I :=
  ⟨⟨Fintype.card I,Fintype.card_pos,le_rfl,1,Matrix.isHermitian_one,Matrix.one_mul _,trace_one⟩,rfl⟩

lemma ambient_bound [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0) :
    coherentInformation (krausApply A) (mixed I) ≤ Real.logb 2 (Fintype.card I : ℝ) := by
  let R := Real.logb 2 (Fintype.card I : ℝ)
  let H := coherentInformation (krausApply A) (mixed I)
  by_contra! h
  change R < H at h
  let ε := (H - R) / 8
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨psi,hp,hb⟩ := aux7210 A hA hm ho ε he
  have hr : 0 ≤ R := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := I))
  have ht := decay hp (by unfold ε; linarith : R - H + 4*ε < 0)
  obtain ⟨n,hn,hpos⟩ := ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds zero_lt_one))).exists
  obtain ⟨C,hc⟩ := full (Fin n → I)
  have hd : C.dimension = ⌊(2:ℝ)^((n:ℝ)*R)⌋₊ := by
    rw [hc,Fintype.card_fun,Fintype.card_fin,mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    unfold R
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),← Nat.cast_pow,Nat.floor_natCast]
  have hu := (hb R hr n hn C hd).2.2
  rw [hc] at hu
  have hv := sub_pos.mp (lt_of_lt_of_le hpos hu)
  let N := reducedOperation A ε n
  let S := krausApply A (mixed I)
  let P := weakTypicalProjector S ε n
  obtain ⟨hs,_⟩ := Block.SpectralWords.tensorState (Block.Reduced.output A hA) n
  obtain ⟨hP,_,_⟩ := Block.Reduced.window hs ((2:ℝ)^(-(n:ℝ)*(vnEntropy S + ε)))
    ((2:ℝ)^(-(n:ℝ)*(vnEntropy S - ε))) (by positivity)
  change Pᴴ = P at hP
  let T := weakTypicalWords (krausWeight A) ε n
  have hex : ∃ B : Fin (operationLength N) → Matrix (Fin n → J) (Fin n → I) ℂ, ∀ X, N X = krausApply B X := by
    apply Nat.sInf_mem (s := {r : ℕ | ∃ B : Fin r → Matrix (Fin n → J) (Fin n → I) ℂ,
        ∀ X, N X = krausApply B X})
    let e := T.equivFin
    refine ⟨T.card,fun i => P * tensorKraus A (e.symm i).val,fun X => ?_⟩
    change P * typicalOperation A ε n X * P = _
    unfold typicalOperation krausApply
    rw [e.symm.sum_comp (fun i : T =>
      P * tensorKraus A i.val * X * (P * tensorKraus A i.val)ᴴ)]
    simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,hP,Matrix.mul_assoc]
    exact (Finset.sum_attach T (fun w => P * (tensorKraus A w * (X * ((tensorKraus A w)ᴴ * P))))).symm
  obtain ⟨B,hB⟩ := hex
  have hg := gram B
  rw [Fintype.card_fin,← show N = krausApply B from funext hB] at hg
  exact (not_lt_of_ge hg) hv

end Ambient
namespace Ach
open Matrix Recover.RecoveryChain
local instance probability (m : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar m) := ⟨Measure.haarMeasure_self⟩

lemma isTp (A : L → Matrix J I ℂ) (h : ∀ X, (krausApply A X).trace = X.trace) : IsKrausFamily A := by
  unfold IsKrausFamily
  ext i j
  have e := h (Matrix.single j i 1)
  rw [krausApply,trace_sum] at e
  simp only [trace_mul_cycle (A _) (Matrix.single j i 1),Matrix.trace_mul_single] at e
  rw [← Matrix.one_mul (Matrix.single j i (1:ℂ)),Matrix.trace_mul_single] at e
  simpa [Matrix.sum_apply] using e

lemma tensorTp (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (n : ℕ) :
    IsKrausFamily (fun w : Fin n → L => tensorKraus A w) := by
  unfold IsKrausFamily
  ext x y
  have h (i j : I) : ∑ l, ∑ k, star (A l k i) * A l k j = (1 : Matrix I I ℂ) i j := by
    simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply] using
      congrArg (fun X : Matrix I I ℂ => X i j) (show ∑ l, (A l)ᴴ * A l = 1 from hA)
  have e (w : Fin n → L) :
      ((tensorKraus A w)ᴴ * tensorKraus A w) x y =
      ∏ i, ∑ k, star (A (w i) k (x i)) * A (w i) k (y i) := by
    rw [Fintype.prod_sum (κ := fun _ : Fin n => J)
      (fun i k => star (A (w i) k (x i)) * A (w i) k (y i))]
    simp only [Matrix.mul_apply,conjTranspose_apply,tensorKraus,star_prod,Finset.prod_mul_distrib]
  rw [Matrix.sum_apply]
  simp_rw [e]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun i l => ∑ k, star (A l k (x i)) * A l k (y i))]
  simp_rw [h]
  by_cases hxy : x = y
  · subst y; simp
  rw [Matrix.one_apply_ne hxy]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

lemma upper [Nonempty I] (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (C : CodeProjection I) :
    recoveredEntanglementFidelity (krausApply A) (codeDensity C) ≤ 1 := by
  have ec : codeDensity C = rotatedDensity C 1 := by
    have e : unitaryOn (I := I) (1 : Moment.DecMom.UG I) = 1 := by
      ext a b
      change (1 : Matrix (Fin (Fintype.card I)) _ ℂ) _ _ = _
      simp [Matrix.one_apply]
    simp [rotatedDensity,e]
  rw [ec]
  obtain ⟨D,hD⟩ := hasDec (I := I) J
  refine csSup_le (show (vals (krausApply A) (rotatedDensity C 1)).Nonempty from ⟨_,D,hD,rfl⟩) ?_
  rintro _ ⟨F,⟨n,E,hE,he⟩,rfl⟩
  rw [show F = krausApply E from funext he]
  apply (Average.scoreBound C A E hE 1).trans
  rw [Average.success,traceDec A hA,(Moment.DecMom.props C 1).2.1,Complex.one_re]

lemma proj (I : Type) [Fintype I] [DecidableEq I] {k : ℕ}
    (hk : 0 < k) (hl : k ≤ Fintype.card I) :
    ∃ C : CodeProjection I, C.dimension = k := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := I)) hl
  let d := fun i => if i ∈ s then (1:ℂ) else 0
  refine ⟨⟨k,hk,hl,Matrix.diagonal d,?_,?_,?_⟩,rfl⟩
  · unfold Matrix.IsHermitian
    ext i j
    by_cases h : i = j
    · subst j; simp [d,apply_ite]
    simp [conjTranspose_apply,diagonal_apply,h,Ne.symm h]
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    unfold d
    split <;> simp
  · simp [trace_diagonal,d,Finset.sum_ite_mem,hs]

def singleton (i : I) : CodeProjection I where
  dimension := 1
  positive := Nat.one_pos
  le_ambient := Fintype.card_pos_iff.mpr ⟨i⟩
  projector := Matrix.single i i 1
  hermitian := by simp [Matrix.IsHermitian]
  idempotent := by simp
  trace_eq := by rw [← Matrix.one_mul (Matrix.single i i (1:ℂ)),Matrix.trace_mul_single]; simp

lemma singleton_good [Nonempty I] (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (i : I) :
    recoveredEntanglementFidelity (krausApply A) (codeDensity (singleton i)) = 1 := by
  apply le_antisymm (upper A hA _)
  let D : J → Matrix I J ℂ := fun j => Matrix.single i j 1
  have hD : IsKrausFamily D := by
    unfold IsKrausFamily
    ext x y
    simp [D,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and]
  let X := codeDensity (singleton i)
  have hx : codeDensity (singleton i) = Matrix.single i i 1 := by simp [X,codeDensity,singleton]
  have hd := chan D hD
  refine le_trans ?_ (le_csSup (bounded A X) ⟨krausApply D,hd,rfl⟩)
  rw [Recover.RecoveryChain.eval]
  have hsum : ∑ a, ∑ j, Complex.normSq (A a j i) = 1 := by
    apply Complex.ofReal_injective
    have e := congrArg (fun Z : Matrix I I ℂ => Z i i) (show ∑ l, (A l)ᴴ * A l = 1 from hA)
    simpa [Matrix.sum_apply,Matrix.mul_apply,Complex.normSq_eq_conj_mul_self] using e
  refine le_of_eq (hsum.symm.trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  rw [Recover.Direct.sc _ (Recover.Direct.props _).1,hx,Matrix.trace_mul_single]
  simp [D,Matrix.mul_apply,Matrix.single_apply]

lemma rate_upper (C : (t : ℕ) → CodeProjection (Fin (t+1) → I)) (t : ℕ) :
    Real.logb 2 ((C t).dimension:ℝ) / (t+1:ℝ) ≤ Real.logb 2 (Fintype.card I:ℝ) := by
  have h := (C t).le_ambient
  rw [Fintype.card_fun,Fintype.card_fin] at h
  have p := (C t).positive
  have e := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by exact_mod_cast p : (0:ℝ) < (C t).dimension) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Real.logb_pow,Nat.cast_add,Nat.cast_one,mul_comm] at e
  exact (div_le_iff₀ (by positivity)).mpr e

lemma boundedRates (N : Superop I J) : BddAbove {R | AchievableCodeRate N R} := by
  refine ⟨Real.logb 2 (Fintype.card I:ℝ),?_⟩
  rintro R ⟨C,h,_⟩
  refine h.trans (limsup_le_of_le ?_ (Eventually.of_forall (rate_upper C)))
  refine isCoboundedUnder_le_of_eventually_le _ (x := (0:ℝ)) ?_
  exact Eventually.of_forall fun n => div_nonneg
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (C n).positive)) (by positivity)

lemma rates [Nonempty I] (R : ℝ)
    (C : (t : ℕ) → CodeProjection (Fin (t+1) → I))
    (hd : ∀ t, (C t).dimension = ⌊(2:ℝ)^(((t+1 : ℕ):ℝ)*R)⌋₊) :
    R ≤ limsup (fun t => Real.logb 2 ((C t).dimension:ℝ) / (t+1:ℝ)) atTop := by
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall (rate_upper C)))
  intro b hb
  have ht : Tendsto (fun t : ℕ => R - 1 / (t+1:ℝ)) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x := R)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply le_of_tendsto ht
  filter_upwards [hb] with t h
  refine le_trans ?_ h
  have hp : 1 ≤ ((C t).dimension:ℝ) := by exact_mod_cast (C t).positive
  have he := Nat.lt_floor_add_one ((2:ℝ)^(((t+1 : ℕ):ℝ)*R))
  rw [← hd,Nat.cast_add,Nat.cast_one] at he
  have e := Real.logb_le_logb_of_le (b := 2) (x := (2:ℝ)^(((t:ℝ)+1)*R) / 2)
    (y := ((C t).dimension:ℝ)) (by norm_num) (by positivity) (by linarith)
  rw [Real.logb_div (by positivity) (by norm_num),Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)] at e
  rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm R]
  exact e

lemma achievable [Nonempty I] [Nonempty J] [Nonempty L]
    (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) (hm : MinimalKraus A)
    (ho : ∀ i j, i ≠ j → ((A i)ᴴ * A j).trace = 0)
    (R : ℝ) (hr : 0 ≤ R) (h : R < coherentInformation (krausApply A) (mixed I)) :
    AchievableCodeRate (krausApply A) R := by
  let H := coherentInformation (krausApply A) (mixed I)
  let ε := (H - R)/8
  change R < H at h
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨psi,hp,hb⟩ := aux7210 A hA hm ho ε he
  let b := fun n : ℕ => 1 - 4 * Real.exp (-(n:ℝ)*psi) - (2:ℝ)^((n:ℝ)/2*(R-H+4*ε))
  have ht : Tendsto b atTop (𝓝 1) := Ambient.decay hp (by unfold ε; linarith)
  have hu := h.le.trans (Ambient.ambient_bound A hA hm ho)
  have pick (t : ℕ) : ∃ C : CodeProjection (Fin (t+1) → I),
      C.dimension = ⌊(2:ℝ)^(((t+1 : ℕ):ℝ)*R)⌋₊ ∧
      b (t+1) - 1 / (t+1:ℝ) ≤
        recoveredEntanglementFidelity (piSuperop (fun _ : Fin (t+1) => krausApply A)) (codeDensity C) := by
    let n := t+1
    have hpos : 0 < ⌊(2:ℝ)^((n:ℝ)*R)⌋₊ :=
      Nat.floor_pos.mpr (Real.one_le_rpow (by norm_num) (by positivity))
    have hdim : ⌊(2:ℝ)^((n:ℝ)*R)⌋₊ ≤ Fintype.card (Fin n → I) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
      rw [mul_comm _ (Real.logb _ _),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
      rw [Fintype.card_fun,Fintype.card_fin]
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)*R))).trans hpow
    obtain ⟨D,hd⟩ := proj _ hpos hdim
    obtain ⟨hi,h1,h2⟩ := hb R hr n (Nat.succ_pos _) D hd
    let f := recoveredEntanglementFidelity (piSuperop (fun _ : Fin n => krausApply A))
    have hmean : b n ≤ codeAverage D f := h2.trans h1
    by_contra! he
    have hle (U : Moment.DecMom.UG (Fin n → I)) :
        f (rotatedDensity D U) ≤ b n - 1 / (t+1:ℝ) := by
      rw [← Average.code]
      exact (he (Average.rotated D U) hd).le
    have hi' := integral_mono hi (integrable_const _) hle
    rw [integral_const,probReal_univ,one_smul] at hi'
    exact (not_lt_of_ge (hmean.trans hi')) (sub_lt_self _ (by positivity))
  choose C hdim hlow using pick
  refine ⟨C,rates R C hdim,?_⟩
  have hlim := (ht.comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
  intro t
  dsimp only
  rw [allWords]
  exact upper _ (tensorTp A hA _) _

lemma zeroRate [Nonempty I] (A : L → Matrix J I ℂ) (hA : IsKrausFamily A) :
    AchievableCodeRate (krausApply A) 0 := by
  let i := Classical.choice (inferInstance : Nonempty I)
  let C := fun t : ℕ => singleton (fun _ : Fin (t+1) => i)
  refine ⟨C,rates 0 C (fun t => by simp [C,singleton]),?_⟩
  simp_rw [allWords]
  simp_rw [C,fun t => singleton_good _ (tensorTp A hA (t+1)) (fun _ => i)]
  exact
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))

end Ach
namespace KrausBasis
open Matrix
def vec (A : L → Matrix J I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun p l => A l p.2 p.1

lemma equalMap (A B : L → Matrix J I ℂ)
    (h : vec A * (vec A)ᴴ = vec B * (vec B)ᴴ) (X : Matrix I I ℂ) :
    krausApply A X = krausApply B X := by
  have he (F : L → Matrix J I ℂ) (i j : J) : krausApply F X i j =
      ∑ y, ∑ x, (vec F * (vec F)ᴴ) (x,i) (y,j) * X x y := by
    simp only [krausApply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      vec,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  rw [he,he,h]

lemma pair (A : L → Matrix J I ℂ) (i j : L) :
    ((A i)ᴴ * A j).trace = ((vec A)ᴴ * vec A) i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    vec,Matrix.of_apply,Fintype.sum_prod_type]
end KrausBasis

theorem auxa281 [Nonempty I] [Nonempty J]
    (B : L → Matrix J I ℂ) (hB : IsKrausFamily B) (hm : MinimalKraus B) :
    ∃ U : Matrix.unitaryGroup L ℂ,
      let A : L → Matrix J I ℂ := fun m => ∑ j, ((U : Matrix L L ℂ)ᴴ j m) • B j
      (∀ X, krausApply A X = krausApply B X) ∧ MinimalKraus A ∧
        ∀ l m, l ≠ m → ((A l)ᴴ * A m).trace = 0 := by
  let M := KrausBasis.vec B
  let h := Matrix.isHermitian_conjTranspose_mul_self M
  let V := h.eigenvectorUnitary
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have hv' : V.val * V.valᴴ = 1 := V.property.2
  refine ⟨V⁻¹,?_⟩
  let A := fun m => ∑ j, (V.val j m) • B j
  have ha : KrausBasis.vec A = M * V.val := by
    ext ⟨i,j⟩ l
    simp [M,KrausBasis.vec,A,Matrix.mul_apply,Matrix.sum_apply,mul_comm]
  have e : ∀ X, krausApply A X = krausApply B X := by
    apply KrausBasis.equalMap
    rw [ha,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M,hv',Matrix.mul_one]
  rw [show (V⁻¹ : Matrix.unitaryGroup L ℂ).valᴴ = V.val from Matrix.conjTranspose_conjTranspose _]
  refine ⟨e,fun r C hc => hm r C (fun X => (e X).symm.trans (hc X)),?_⟩
  intro l m hlm
  change ((A l)ᴴ * A m).trace = 0
  rw [KrausBasis.pair,ha,Matrix.conjTranspose_mul,Matrix.mul_assoc V.valᴴ,
    ← Matrix.mul_assoc Mᴴ]
  have hd : Mᴴ * M = V.val * Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) * V.valᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [hd,Matrix.mul_assoc _ V.valᴴ,hv,Matrix.mul_one,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.diagonal_apply_ne _ hlm]


theorem aux233b [Nonempty I] [Nonempty J] (N : Superop I J)
    (hN : IsChannel N) :
    coherentInformation N (mixed I) ≤ limsupCodeCapacity N ∧
    ∀ R : ℝ, 0 ≤ R → R < coherentInformation N (mixed I) → AchievableCodeRate N R := by
  obtain ⟨m,E,hE,he⟩ := hN
  have ht (X) : (N X).trace = X.trace := by rw [he,Recover.RecoveryChain.traceDec _ hE]
  have hex : ∃ B : Fin (operationLength N) → Matrix J I ℂ, ∀ X, N X = krausApply B X :=
    Nat.sInf_mem (s := {r : ℕ | ∃ B : Fin r → Matrix J I ℂ, ∀ X, N X = krausApply B X}) ⟨m,E,he⟩
  obtain ⟨B,hB⟩ := hex
  have htp : IsKrausFamily B := Ach.isTp _ (fun X => by rw [← hB,ht])
  have hm : MinimalKraus B := by
    intro r V hV
    rw [Fintype.card_fin]
    exact Nat.sInf_le (s := {r : ℕ | ∃ V : Fin r → Matrix J I ℂ, ∀ X, N X = krausApply V X})
      ⟨V,fun X => (hB X).trans (hV X)⟩
  haveI : Nonempty (Fin (operationLength N)) := by
    by_contra! h
    have hz : (0:Matrix I I ℂ) = 1 := by
      simpa [IsKrausFamily] using htp
    exact zero_ne_one hz
  obtain ⟨U,hU⟩ := auxa281 B htp hm
  let A := fun m => ∑ j, (U.valᴴ j m) • B j
  obtain ⟨ha,hmin,ho⟩ := hU
  have e : N = krausApply A := funext (fun X => (hB X).trans (ha X).symm)
  have hA : IsKrausFamily A := Ach.isTp A (fun X => by rw [← e,ht])
  have achieve : ∀ R : ℝ, 0 ≤ R → R < coherentInformation N (mixed I) → AchievableCodeRate N R := by
    rw [e]
    exact Ach.achievable A hA hmin ho
  refine ⟨?_,achieve⟩
  have hz : 0 ≤ limsupCodeCapacity N :=
    le_csSup (Ach.boundedRates N) (show AchievableCodeRate N 0 by rw [e]; exact Ach.zeroRate A hA)
  by_contra! h
  obtain ⟨r,h1,h2⟩ := exists_between h
  exact (not_lt_of_ge (le_csSup (Ach.boundedRates N) (achieve r (hz.trans h1.le) h2))) h1

namespace Embed
open Matrix
variable {K : Type} [Fintype K] [DecidableEq K]
lemma factor_code (C : CodeProjection I) :
    ∃ S : Finset I, ∃ V : Matrix I S ℂ, Vᴴ * V = 1 ∧
      V * Vᴴ = C.projector ∧ Fintype.card S = C.dimension := by
  let U : Matrix I I ℂ := C.hermitian.eigenvectorUnitary
  let d := fun i => (C.hermitian.eigenvalues i : ℂ)
  have hu : Uᴴ * U = 1 := C.hermitian.eigenvectorUnitary.property.1
  have hd : C.projector = U * diagonal d * Uᴴ := by
    refine C.hermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have he : diagonal (fun i => d i * d i) = diagonal d := by
    have h := C.idempotent
    rw [hd,Recover.Direct.diagProd U hu] at h
    have a := congrArg (fun M => Uᴴ * M * U) h
    simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc (diagonal _) Uᴴ U,
      Matrix.mul_one] using a
  let S := Finset.univ.filter (fun i => d i = 1)
  let V : Matrix I S ℂ := Matrix.of fun x i => U x i
  have hv : Vᴴ * V = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix I I ℂ => M i j) hu
    simpa [Matrix.mul_apply,conjTranspose_apply,V,Matrix.one_apply] using h
  have hp : V * Vᴴ = C.projector := by
    rw [hd]
    ext i j
    simp only [Matrix.mul_apply,conjTranspose_apply,V,Matrix.of_apply]
    rw [Finset.sum_coe_sort S (fun k => U i k * star (U j k))]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    have a := congrArg (fun M : Matrix I I ℂ => M k k) he
    simp at a
    have hh : d k = 0 ∨ d k = 1 := by
      apply or_iff_not_imp_left.mpr
      intro hn
      exact mul_left_cancel₀ hn (a.trans (mul_one _).symm)
    rcases hh with h|h <;> simp [Matrix.diagonal_apply,h]
  refine ⟨S,V,hv,hp,?_⟩
  have h := C.trace_eq
  rw [← hp,trace_mul_comm,hv,trace_one] at h
  exact_mod_cast h

def col (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) : Matrix (I × J) L ℂ :=
  Matrix.of fun i a => (A a * cfc Real.sqrt ρ) i.2 i.1

lemma env (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) :
    exchangeEntropy (krausApply A) ρ = vnEntropy ((col A ρ)ᴴ * col A ρ) := by
  rw [← Block.Exchange.gram]
  unfold exchangeEntropy
  congr 1
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,pureDensity,densityPurification,col,star_sum,star_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intros
  simp only [← starRingEnd_apply]
  ring

lemma pair (A : L → Matrix J I ℂ) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (a b : L) :
    ((col A ρ)ᴴ * col A ρ) a b = ((A a)ᴴ * A b * ρ).trace := by
  let S := cfc Real.sqrt ρ
  obtain ⟨hs,h2⟩ := Recover.Direct.root ρ hρ
  have e : ((col A ρ)ᴴ * col A ρ) a b = ((A a * S)ᴴ * (A b * S)).trace := by
    simp only [col,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,
      trace,Matrix.diag_apply,S]
  rw [e,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    show Sᴴ = S from hs.isHermitian.eq,show S * S = ρ from h2,Matrix.mul_assoc,trace_mul_comm]

lemma coherent (A : L → Matrix J I ℂ) (V : Matrix I K ℂ) (ρ : Matrix K K ℂ) (hρ : ρ.PosSemidef) :
    coherentInformation (krausApply A) (V * ρ * Vᴴ) =
      coherentInformation (krausApply (fun i => A i * V)) ρ := by
  have he : (col A (V * ρ * Vᴴ))ᴴ * col A (V * ρ * Vᴴ) =
      (col (fun i => A i * V) ρ)ᴴ * col (fun i => A i * V) ρ := by
    ext a b
    rw [pair _ _ (hρ.mul_mul_conjTranspose_same V),pair _ _ hρ,conjTranspose_mul,
      Matrix.mul_assoc Vᴴ,Matrix.mul_assoc Vᴴ,trace_mul_comm Vᴴ]
    simp only [Matrix.mul_assoc]
  change vnEntropy _ - exchangeEntropy _ _ = vnEntropy _ - exchangeEntropy _ _
  rw [env,env,he]
  simp only [krausApply,conjTranspose_mul,Matrix.mul_assoc]

def push (V : Matrix I K ℂ) (hV : Vᴴ * V = 1) (C : CodeProjection K) : CodeProjection I where
  dimension := C.dimension
  positive := C.positive
  le_ambient := C.le_ambient.trans (by
    have e := Matrix.rank_mul_le_right Vᴴ V
    rw [hV,Matrix.rank_one] at e
    exact e.trans (Matrix.rank_le_card_height V))
  projector := V * C.projector * Vᴴ
  hermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,C.hermitian.eq,Matrix.mul_assoc]
  idempotent := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,hV,Matrix.mul_one,
      Matrix.mul_assoc _ C.projector C.projector,C.idempotent]
  trace_eq := by rw [trace_mul_cycle,hV,Matrix.one_mul,C.trace_eq]

lemma transport [Nonempty I] [Nonempty K] (A : L → Matrix J I ℂ) (V : Matrix I K ℂ)
    (hV : Vᴴ * V = 1) (C : CodeProjection K) :
    recoveredEntanglementFidelity (krausApply (fun i => A i * V)) (codeDensity C) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity (push V hV C)) := by
  obtain ⟨D,hD⟩ := Recover.RecoveryChain.hasDec (I := K) J
  apply csSup_le (show (Recover.RecoveryChain.vals _ _).Nonempty from ⟨_,D,hD,rfl⟩)
  rintro _ ⟨F,⟨n,E,hE,hf⟩,rfl⟩
  let G := fun j => V * E j
  have hG : IsKrausFamily G := by
    unfold IsKrausFamily G
    simp only [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (E _)ᴴ Vᴴ V,hV,Matrix.mul_one]
    exact hE
  refine le_trans ?_ (le_csSup (Recover.RecoveryChain.bounded A (codeDensity (push V hV C)))
    ⟨_,Recover.RecoveryChain.chan G hG,rfl⟩)
  rw [show F = krausApply E from funext hf,Recover.RecoveryChain.eval,Recover.RecoveryChain.eval]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Recover.Direct.sc _ (Recover.Direct.props _).1,Recover.Direct.sc _ (Recover.Direct.props _).1]
  have he : codeDensity (push V hV C) = V * codeDensity C * Vᴴ := by
    simp only [push,codeDensity,Matrix.smul_mul,Matrix.mul_smul]
  rw [he,← Matrix.mul_assoc _ _ Vᴴ,trace_mul_cycle _ _ Vᴴ]
  simp only [G,← Matrix.mul_assoc,hV,Matrix.one_mul,le_refl]

def tensor (V : Matrix I K ℂ) (n : ℕ) : Matrix (Fin n → I) (Fin n → K) ℂ :=
  Matrix.of fun x y => ∏ i, V (x i) (y i)

lemma iso (V : Matrix I K ℂ) (hV : Vᴴ * V = 1) (n : ℕ) :
    (tensor V n)ᴴ * tensor V n = 1 := by
  have e := Ach.tensorTp (fun _ : Unit => V) (by simpa [IsKrausFamily] using hV) n
  simp [IsKrausFamily] at e
  exact e

lemma tensor_comp (A : L → Matrix J I ℂ) (V : Matrix I K ℂ) (n : ℕ) (w : Fin n → L) :
    tensorKraus (fun i => A i * V) w = tensorKraus A w * tensor V n := by
  ext x y
  simp only [tensorKraus,tensor,Matrix.mul_apply,Matrix.of_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => I)
    (fun i z => A (w i) (x i) z * V z (y i))]
  simp only [Finset.prod_mul_distrib]

lemma lift_rate [Nonempty I] [Nonempty K] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (V : Matrix I K ℂ) (hv : Vᴴ * V = 1) (R : ℝ)
    (h : AchievableCodeRate (krausApply (fun i => A i * V)) R) :
    AchievableCodeRate (krausApply A) R := by
  obtain ⟨C,hc,ht⟩ := h
  let D := fun t : ℕ => push (tensor V (t+1)) (iso V hv (t+1)) (C t)
  refine ⟨D,hc,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
  · intro t
    dsimp only
    rw [Recover.RecoveryChain.allWords,Recover.RecoveryChain.allWords]
    have he : (fun w : Fin (t+1) → L => tensorKraus (fun i => A i * V) w) =
        fun w => tensorKraus A w * tensor V (t+1) := funext (tensor_comp A V _)
    rw [he]
    exact transport _ _ (iso V hv _) _
  · intro t
    dsimp only
    rw [Recover.RecoveryChain.allWords]
    exact Ach.upper _ (Ach.tensorTp A ha _) _
end Embed

theorem aux85c8 [Nonempty I] [Nonempty J]
    (N : Superop I J) (hN : IsChannel N) (C : CodeProjection I) :
    coherentInformation N (codeDensity C) ≤ limsupCodeCapacity N := by
  obtain ⟨n,A,ha,h⟩ := hN
  rw [show N = krausApply A from funext h]
  obtain ⟨S,V,hv,hp,hd⟩ := Embed.factor_code C
  haveI : Nonempty S := Fintype.card_pos_iff.mp (hd.symm ▸ C.positive)
  have e : codeDensity C = V * mixed S * Vᴴ := by
    rw [mixed,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hp,hd,codeDensity]
  let B := fun i => A i * V
  have hb : IsKrausFamily B := by
    unfold IsKrausFamily B
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc (A _)ᴴ,← Matrix.sum_mul]
    rw [show ∑ i, (A i)ᴴ * A i = 1 from ha,Matrix.one_mul,hv]
  rw [e,Embed.coherent _ _ _ (Block.Reduced.mix _)]
  have hz : 0 ≤ limsupCodeCapacity (krausApply A) :=
    le_csSup (Ach.boundedRates _) (Ach.zeroRate A ha)
  by_contra! hn
  obtain ⟨R,h1,h2⟩ := exists_between hn
  have hh := (aux233b _ (Recover.RecoveryChain.chan B hb)).2 R (hz.trans h1.le) h2
  exact (not_lt_of_ge (le_csSup (Ach.boundedRates _) (Embed.lift_rate A ha V hv R hh))) h1

namespace Flatten
open Matrix Recover.RecoveryChain
variable {K H : Type} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
set_option maxHeartbeats 1500000

def perm (e : K ≃ I) : Matrix I K ℂ := Matrix.of fun i x => if e x = i then 1 else 0
lemma isom (e : K ≃ I) : (perm e)ᴴ * perm e = 1 := by
  ext x y
  simp [perm,Matrix.mul_apply,conjTranspose_apply,apply_ite,ite_mul,Matrix.one_apply,eq_comm]
lemma onto (e : K ≃ I) : perm e * (perm e)ᴴ = 1 := by
  have hh : (perm e)ᴴ = perm e.symm := by
    ext i j
    by_cases h : e i = j
    · subst j; simp [perm,conjTranspose_apply]
    have a : e.symm j ≠ i := fun he => h (by rw [← he,Equiv.apply_symm_apply])
    simp [perm,conjTranspose_apply,h,a]
  simpa only [← hh,conjTranspose_conjTranspose] using isom e.symm

lemma conjugate [Nonempty I] [Nonempty K] (A : L → Matrix J I ℂ) (B : L → Matrix H K ℂ)
    (U : Matrix I K ℂ) (V : Matrix J H ℂ) (hu : Uᴴ * U = 1)
    (hv : V * Vᴴ = 1) (he : ∀ i, Vᴴ * A i * U = B i) (C : CodeProjection K) :
    recoveredEntanglementFidelity (krausApply B) (codeDensity C) ≤
      recoveredEntanglementFidelity (krausApply A) (codeDensity (Embed.push U hu C)) := by
  obtain ⟨D,hD⟩ := hasDec (I := K) H
  apply csSup_le (show (vals _ _).Nonempty from ⟨_,D,hD,rfl⟩)
  rintro _ ⟨F,⟨n,E,hE,hf⟩,rfl⟩
  let G := fun j => U * E j * Vᴴ
  have hG : IsKrausFamily G := by
    have a (j : Fin n) : (G j)ᴴ * G j = V * ((E j)ᴴ * E j) * Vᴴ := by
      simp only [G,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
    unfold IsKrausFamily
    simp_rw [a]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ j, (E j)ᴴ * E j = 1 from hE,Matrix.mul_one,hv]
  refine le_trans ?_ (le_csSup (bounded A (codeDensity (Embed.push U hu C))) ⟨_,chan G hG,rfl⟩)
  rw [show F = krausApply E from funext hf,Recover.RecoveryChain.eval,Recover.RecoveryChain.eval]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [Recover.Direct.sc _ (Recover.Direct.props _).1,Recover.Direct.sc _ (Recover.Direct.props _).1]
  have hd : codeDensity (Embed.push U hu C) = U * codeDensity C * Uᴴ := by
    simp only [Embed.push,codeDensity,Matrix.smul_mul,Matrix.mul_smul]
  rw [hd,← Matrix.mul_assoc _ _ Uᴴ,trace_mul_cycle _ _ Uᴴ,← he]
  simp only [G,← Matrix.mul_assoc,hu,Matrix.one_mul,le_refl]

def regroup {n m d : ℕ} (e : Fin n × Fin m ≃ Fin d) (I : Type) :
    (Fin n → Fin m → I) ≃ (Fin d → I) :=
  (Equiv.curry _ _ _).symm.trans (e.arrowCongr (Equiv.refl I))

lemma once [Nonempty I] (A : L → Matrix J I ℂ)
    {n m d : ℕ} (e : Fin n × Fin m ≃ Fin d) (C : CodeProjection (Fin n → Fin m → I)) :
    ∃ D : CodeProjection (Fin d → I), D.dimension = C.dimension ∧
    recoveredEntanglementFidelity
      (piSuperop (fun _ : Fin n => piSuperop (fun _ : Fin m => krausApply A))) (codeDensity C) ≤
    recoveredEntanglementFidelity (piSuperop (fun _ : Fin d => krausApply A)) (codeDensity D) := by
  let U := perm (regroup e I)
  let V := perm (regroup e J)
  let T := fun w : Fin m → L => tensorKraus A w
  let B := fun w : Fin n → Fin m → L => tensorKraus T w
  let F := fun w : Fin n → Fin m → L => tensorKraus A (regroup e L w)
  have ha : piSuperop (fun _ : Fin d => krausApply A) = krausApply F := by
    rw [allWords]
    funext X
    exact ((regroup e L).sum_comp (fun w => tensorKraus A w * X * (tensorKraus A w)ᴴ)).symm
  have hb : piSuperop (fun _ : Fin n => piSuperop (fun _ : Fin m => krausApply A)) = krausApply B := by
    rw [allWords A m,allWords]
  rw [ha,hb]
  refine ⟨_,rfl,conjugate F B U V (isom _) (onto _) ?_ C⟩
  intro w
  ext x y
  have h : (Vᴴ * F w * U) x y = F w (regroup e J x) (regroup e I y) := by
    simp [V,U,perm,Matrix.mul_apply,conjTranspose_apply,apply_ite,ite_mul,mul_ite]
  rw [h]
  unfold F B T tensorKraus
  rw [← e.prod_comp (fun a => A (regroup e L w a) (regroup e J x a) (regroup e I y a)),Fintype.prod_prod_type]
  simp [regroup]
end Flatten
namespace Flatten
open Recover.RecoveryChain
lemma block_rate [Nonempty I] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (m : ℕ) (hm : 0 < m) (R : ℝ)
    (h : AchievableCodeRate (piSuperop (fun _ : Fin m => krausApply A)) R) :
    AchievableCodeRate (krausApply A) (R / m) := by
  obtain ⟨C,hc,ht⟩ := h
  let g := fun t : ℕ => (t+1) * m - 1
  have eq (t : ℕ) : g t + 1 = (t+1) * m := Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos t) hm)
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro t
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (t+1)) hm
    rw [← eq,← eq] at h
    omega
  let equiv (t : ℕ) : Fin (t+1) × Fin m ≃ Fin (g t + 1) :=
    finProdFinEquiv.trans (finCongr (eq t).symm)
  choose D hd hf using fun t => once A (equiv t) (C t)
  let i : I := Classical.choice inferInstance
  let F : (n : ℕ) → CodeProjection (Fin (n+1) → I) :=
    fun n => if h : ∃ t, g t = n then h.choose_spec ▸ D h.choose
      else Ach.singleton (fun _ => i)
  have hF (t : ℕ) : F (g t) = D t := by
    unfold F
    rw [dif_pos (show ∃ u, g u = g t from ⟨t,rfl⟩)]
    have aux (u : ℕ) (h : g u = g t) : (h ▸ D u : CodeProjection (Fin (g t + 1) → I)) = D t := by
      have ht := hg.injective h
      subst u
      rfl
    exact aux _ _
  refine ⟨F,?_,?_⟩
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall (Ach.rate_upper F)))
    intro b hb
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ hp).mpr
    refine hc.trans (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (x := (0:ℝ)) ?_) ?_)
    · exact Eventually.of_forall fun n => div_nonneg
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (C n).positive)) (by positivity)
    filter_upwards [hg.tendsto_atTop.eventually hb] with t h
    have he : (g t:ℝ) + 1 = (t+1:ℝ) * m := by exact_mod_cast eq t
    rw [hF,hd,he,← div_div] at h
    exact (div_le_iff₀ hp).mp h
  · rw [tendsto_order]
    constructor
    · intro a ha'
      obtain ⟨t,ht⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds ha'))
      filter_upwards [eventually_ge_atTop (g t)] with n hn
      by_cases h : ∃ s, g s = n
      · obtain ⟨s,rfl⟩ := h
        rw [hF]
        exact (ht s (hg.le_iff_le.mp hn)).trans_le (hf s)
      · unfold F
        rw [dif_neg h,allWords,Ach.singleton_good _ (Ach.tensorTp A ha _)]
        exact ha'
    · intro b hb
      filter_upwards with t
      rw [allWords]
      exact lt_of_le_of_lt (Ach.upper _ (Ach.tensorTp A ha _) _) hb

lemma capacity [Nonempty I] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (m : ℕ) (hm : 0 < m) :
    limsupCodeCapacity (piSuperop (fun _ : Fin m => krausApply A)) ≤
      limsupCodeCapacity (krausApply A) * (m:ℝ) := by
  have hn : AchievableCodeRate (piSuperop (fun _ : Fin m => krausApply A)) 0 := by
    rw [allWords]
    exact Ach.zeroRate _ (Ach.tensorTp A ha _)
  apply csSup_le (show {r | AchievableCodeRate (piSuperop (fun _ : Fin m => krausApply A)) r}.Nonempty from ⟨0,hn⟩)
  intro r hr
  exact (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mp
    (le_csSup (Ach.boundedRates _) (block_rate A ha m hm r hr))
end Flatten

namespace Mix
open Matrix Block.SpectralWords
set_option maxHeartbeats 1400000
def val (p : ℝ) := -(p * Real.logb 2 p)
lemma S (p : I → ℝ) : shannon p = ∑ i, val (p i) := by
  simp only [shannon,val,Finset.sum_neg_distrib]
lemma splitVal (p q : ℝ) : val (p*q) = p * val q + q * val p := by
  by_cases h : p = 0
  · simp [h,val]
  by_cases g : q = 0
  · simp [g,val]
  unfold val
  rw [Real.logb_mul h g]; ring
lemma jensen (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) :
    ∑ i, p i * val (x i) ≤ val (∑ i, p i * x i) := by
  have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p) (p := x)
    (fun i _ => hp i) hs (fun i _ => hx i)
  have e (z : ℝ) : val z = Real.negMulLog z / Real.log 2 := by
    unfold val Real.negMulLog Real.logb
    ring
  simp_rw [e,← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num))

lemma wt (Z : Mat I) (hZ : Z.IsHermitian) :
    ((∑ k, (hZ.eigenvalues k : ℂ))) = Z.trace := hZ.trace_eq_sum_eigenvalues.symm

lemma entries (Z : Mat I) (hZ : Z.IsHermitian) (i j : I) :
    Z i j = ∑ k, hZ.eigenvectorUnitary.val i k * (hZ.eigenvalues k:ℂ) *
      star (hZ.eigenvectorUnitary.val j k) := by
  have e := hZ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  conv_lhs => rw [e,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,RCLike.ofReal_eq_complex_ofReal]
  rfl

lemma spectralS (Z : Mat I) (hZ : Z.IsHermitian) :
    vnEntropy Z = shannon hZ.eigenvalues := by
  rw [vnEntropy, (spectral hZ _).1]
  rfl

def diagR (Z : Mat I) := fun i => (Z i i).re
lemma sumNorm (U : Mat I) (hU : Uᴴ * U = 1) (j : I) : ∑ i, Complex.normSq (U i j) = 1 := by
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply,Complex.normSq_eq_conj_mul_self] using
    congrArg (fun X : Mat I => X j j) hU

lemma diagUpper (Z : Mat I) (hZ : Z.PosSemidef) : vnEntropy Z ≤ shannon (diagR Z) := by
  let U : Mat I := hZ.isHermitian.eigenvectorUnitary
  let d := hZ.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := hZ.isHermitian.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hZ.isHermitian.eigenvectorUnitary.property.2
  have row (i : I) : ∑ j, Complex.normSq (U i j) = 1 := by
    have hh := sumNorm Uᴴ (by rw [conjTranspose_conjTranspose,hv]) i
    simpa [conjTranspose_apply] using hh
  have eq (i : I) : diagR Z i = ∑ j, Complex.normSq (U i j) * d j := by
    unfold diagR
    rw [entries Z hZ.isHermitian,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.ofReal_re (Complex.normSq _ * _),Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    congr 1
    change U i j * (d j:ℂ) * star (U i j) = star (U i j) * U i j * (d j:ℂ)
    ring
  rw [spectralS Z hZ.isHermitian,S,S]
  have e : (∑ i, ∑ j, Complex.normSq (U i j) * val (d j)) = ∑ j, val (d j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,sumNorm U hu,one_mul]
  refine le_trans (le_of_eq e.symm) (Finset.sum_le_sum fun i _ => ?_)
  rw [eq]
  exact jensen _ _ (fun j => Complex.normSq_nonneg _) (row i) hZ.eigenvalues_nonneg

lemma weighted (p : L → ℝ) (q : L → I → ℝ) (hq : ∀ i, ∑ k, q i k = 1) :
    shannon (fun a : L × I => p a.1 * q a.1 a.2) =
    shannon p + ∑ i, p i * shannon (q i) := by
  simp only [S,Fintype.sum_prod_type,splitVal,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hq,one_mul]
  exact add_comm _ _

variable (p : L → ℝ) (Z : L → Mat I)
def mixture := ∑ i, (p i:ℂ) • Z i

lemma upper (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, IsDensityMatrix (Z i)) :
    vnEntropy (mixture p Z) ≤ shannon p + ∑ i, p i * vnEntropy (Z i) := by
  let d := fun i => (hz i).1.isHermitian.eigenvalues
  let U := fun i => (hz i).1.isHermitian.eigenvectorUnitary.val
  let a := fun i k => (Real.sqrt (p i * d i k):ℂ)
  let W : Matrix I (L × I) ℂ := Matrix.of fun j b => U b.1 j b.2 * a b.1 b.2
  have ha (i : L) (k : I) : star (a i k) * a i k = (p i:ℂ) * (d i k:ℂ) := by
    simp only [a,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ p i * d i k from mul_nonneg (hp i) ((hz i).1.eigenvalues_nonneg k))]
  have e : mixture p Z = W * Wᴴ := by
    ext x y
    simp only [mixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Fintype.sum_prod_type,conjTranspose_apply,W,Matrix.of_apply,star_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [entries _ (hz i).1.isHermitian,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (p i:ℂ) * (U i x k * (d i k:ℂ) * star (U i y k)) = _
    linear_combination -(U i x k * star (U i y k)) * ha i k
  have hdiag : diagR (Wᴴ * W) = fun b : L × I => p b.1 * d b.1 b.2 := by
    funext ⟨i,k⟩
    have h : (Wᴴ*W) (i,k) (i,k) = (p i:ℂ) * (d i k:ℂ) := by
      have hu : (U i)ᴴ * U i = 1 := (hz i).1.isHermitian.eigenvectorUnitary.property.1
      calc
        _ = (star (a i k) * a i k) * ((U i)ᴴ * U i) k k := by
          simp only [Matrix.mul_apply,W,Matrix.of_apply,conjTranspose_apply,star_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hu,Matrix.one_apply_eq,mul_one,ha]
    simp [diagR,h]
  rw [e,Block.Exchange.gram]
  apply (diagUpper _ (posSemidef_conjTranspose_mul_self W)).trans
  rw [hdiag,weighted p d (fun i => trOne (hz i))]
  simp_rw [fun i => entropy (hz i)]
  exact le_rfl

lemma rotate (X U : Mat I) (hX : X.PosSemidef) (hu : U * Uᴴ = 1) :
    vnEntropy (Uᴴ * X * U) = vnEntropy X := by
  let S := cfc Real.sqrt X
  obtain ⟨hs,he⟩ := Recover.Direct.root X hX
  have h : Sᴴ = S := hs.isHermitian.eq
  have e := Block.Exchange.gram (S * U)
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc S U Uᴴ,hu,
    Matrix.mul_one,h,show S * S = X from he,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ S S,
    show S * S = X from he] at e
  exact e.symm

lemma lower (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hz : ∀ i, IsDensityMatrix (Z i)) :
    ∑ i, p i * vnEntropy (Z i) ≤ vnEntropy (mixture p Z) := by
  let M := mixture p Z
  have hM : M.PosSemidef := posSemidef_sum _ fun i _ =>
    (hz i).1.smul (Complex.zero_le_real.mpr (hp i))
  let U := hM.isHermitian.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hM.isHermitian.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hM.isHermitian.eigenvectorUnitary.property.2
  let D := fun i => Uᴴ * Z i * U
  have hd (i : L) : (D i).PosSemidef := (hz i).1.conjTranspose_mul_mul_same U
  have e : mixture p D = diagonal (fun j => (hM.isHermitian.eigenvalues j:ℂ)) := by
    have he : M = U * diagonal (fun j => (hM.isHermitian.eigenvalues j:ℂ)) * Uᴴ := by
      refine hM.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have g : mixture p D = Uᴴ * M * U := by
      simp only [M,mixture,D,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [g,congrArg (fun A => Uᴴ * A * U) he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
  have eig (j : I) : hM.isHermitian.eigenvalues j = ∑ i, p i * diagR (D i) j := by
    have t := congrArg (fun X : Mat I => (X j j).re) e.symm
    simpa [mixture,Matrix.sum_apply,Complex.re_sum,diagR] using t
  have a (i : L) : vnEntropy (Z i) ≤ shannon (diagR (D i)) := by
    rw [← rotate _ U (hz i).1 hv]
    exact diagUpper _ (hd i)
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i) (hp i)).trans ?_
  rw [spectralS _ hM.isHermitian]
  simp only [S,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eig]
  exact jensen _ _ hp hs fun i => (Complex.nonneg_iff.mp ((hd i).diag_nonneg : 0 ≤ D i j j)).1
end Mix

namespace Types
open Matrix Block.SpectralWords Mix
set_option maxHeartbeats 1600000

lemma wordSum (p : I → ℝ) (hs : ∑ i, p i = 1) (n : ℕ) :
    ∑ w : Fin n → I, wordProbability p w = 1 := by
  unfold wordProbability
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ i => p i)]
  simp [hs]

lemma wordS (p : I → ℝ) (hs : ∑ i, p i = 1) (n : ℕ) :
    shannon (fun w : Fin n → I => wordProbability p w) = n * shannon p := by
  induction n with
  | zero => simp [shannon,wordProbability]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have a (w : I × (Fin n → I)) :
        wordProbability p (e w) = p w.1 * wordProbability p w.2 := by
      simp [wordProbability,e,Fin.consEquiv,Fin.prod_univ_succ]
    have b : shannon (fun w : Fin (n+1) → I => wordProbability p w) =
        shannon (fun w : I × (Fin n → I) => p w.1 * wordProbability p w.2) := by
      rw [S,S,← e.sum_comp (fun w => val (wordProbability p w))]
      simp_rw [a]
    rw [b,weighted p (fun _ w => wordProbability p w) (fun _ => wordSum p hs n),
      ← Finset.sum_mul,hs,ih,Nat.cast_succ]
    ring

lemma tEntropy {X : Mat I} (hx : IsDensityMatrix X) (n : ℕ) :
    vnEntropy (tensorDensity X n) = n * vnEntropy X := by
  obtain ⟨ht,hh⟩ := tensorState hx n
  change vnEntropy (tensorPower n X) = _
  rw [spectralS _ ht,entropy hx,← wordS _ (trOne hx),S,S]
  exact hh val

def hist {n : ℕ} (w : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun j => w j = i).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (fun j => w j = i))⟩

lemma whist (p : I → ℝ) {n : ℕ} (w : Fin n → I) :
    wordProbability p w = ∏ i, p i ^ (hist w i).val := by
  unfold wordProbability
  rw [← Finset.prod_fiberwise Finset.univ w (fun a => p (w a))]
  apply Finset.prod_congr rfl
  intro i _
  refine Eq.trans (Finset.prod_congr rfl (g := fun _ => p i) fun j hj => ?_) ?_
  · rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.prod_const]
  rfl

lemma traceCode (C : CodeProjection I) : (codeDensity C).trace = 1 := by
  have h := C.positive
  rw [codeDensity,trace_smul,C.trace_eq,smul_eq_mul,inv_mul_cancel₀ (by positivity : (C.dimension:ℂ) ≠ 0)]

def space (U : Mat I) (hu : Uᴴ * U = 1) (s : Finset I) (h : 0 < s.card) : CodeProjection I where
  dimension := s.card
  positive := h
  le_ambient := Finset.card_le_univ _
  projector := U * diagonal (fun i => if i ∈ s then (1:ℂ) else 0) * Uᴴ
  hermitian := by
    have hd : (diagonal (fun i => if i ∈ s then (1:ℂ) else 0))ᴴ =
        diagonal (fun i => if i ∈ s then (1:ℂ) else 0) := by
      ext i j
      by_cases e : i = j
      · subst j; simp [apply_ite]
      simp [conjTranspose_apply,e,Ne.symm e]
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hd,Matrix.mul_assoc]
  idempotent := by
    rw [Recover.Direct.diagProd U hu]
    congr 3
    funext i
    split <;> simp_all
  trace_eq := by
    rw [trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal]
    simp [Finset.sum_ite_mem]

lemma decompose [Nonempty I] {X : Mat I} (hx : IsDensityMatrix X) (n : ℕ) :
    ∃ (p : (I → Fin (n+1)) → ℝ) (C : (I → Fin (n+1)) → CodeProjection (Fin n → I)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      tensorDensity X n = mixture p (fun i => codeDensity (C i)) := by
  let d := hx.1.isHermitian.eigenvalues
  let V : Mat I := hx.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  have hv : Vᴴ * V = 1 := hx.1.isHermitian.eigenvectorUnitary.property.1
  have hu : Uᴴ * U = 1 := by unfold U; rw [← tensorStar,← tensorMul,hv,tensorOne]
  have he : X = V * diagonal (fun i => (d i:ℂ)) * Vᴴ := by
    refine hx.1.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hd : tensorDensity X n = U * diagonal (fun w => (wordProbability d w:ℂ)) * Uᴴ := by
    refine (congrArg (tensorPower n) he).trans ?_
    rw [tensorMul,tensorMul,tensorDiag,tensorStar]
  let B := fun i : I → Fin (n+1) => Finset.univ.filter (fun w : Fin n → I => hist w = i)
  let q := fun i : I → Fin (n+1) => ∏ k, d k ^ (i k).val
  let p := fun i => q i * (B i).card
  let C := fun i => if h : 0 < (B i).card then space U hu (B i) h
    else Ach.singleton (Classical.choice (inferInstance : Nonempty (Fin n → I)))
  let D := fun i => diagonal (fun w => if w ∈ B i then (q i:ℂ) else 0)
  have a (i) : (p i:ℂ) • codeDensity (C i) = U * D i * Uᴴ := by
    unfold C
    split
    · rename_i h
      have g : D i = (q i:ℂ) • diagonal (fun w => if w ∈ B i then (1:ℂ) else 0) := by
        ext w v
        simp [D,diagonal_apply,mul_ite]
      simp only [p,Complex.ofReal_mul,Complex.ofReal_natCast,codeDensity,space,smul_smul,
        mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne' : ((B i).card:ℂ) ≠ 0),mul_one,
        g,Matrix.mul_smul,Matrix.smul_mul]
    · rename_i h
      have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      simp [p,hz,D]
  have hsum : (∑ i, D i) = diagonal (fun w => (wordProbability d w:ℂ)) := by
    ext w v
    by_cases h : w = v
    · subst v
      simp [Matrix.sum_apply,D,B,q,whist]
    simp [Matrix.sum_apply,D,diagonal_apply,h]
  have eq : tensorDensity X n = mixture p (fun i => codeDensity (C i)) := by
    unfold mixture
    simp_rw [a]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hsum,hd]
  refine ⟨p,C,fun i => mul_nonneg (Finset.prod_nonneg (fun j _ =>
    pow_nonneg (hx.1.eigenvalues_nonneg j) _)) (Nat.cast_nonneg _),?_,eq⟩
  have t := Block.Reduced.tensorTr X hx.2 n
  rw [eq,mixture,trace_sum] at t
  apply Complex.ofReal_injective
  simpa only [trace_smul,traceCode,smul_eq_mul,mul_one,Complex.ofReal_sum,Complex.ofReal_one] using t
end Types

namespace Ops
lemma weight_max [Nonempty L] (p : L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    shannon p ≤ Real.logb 2 (Fintype.card L:ℝ) := by
  let k := (Fintype.card L:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have h (i : L) : -(p i * Real.log (p i)) ≤ p i * Real.log k + (k⁻¹ - p i) := by
    rcases (hp i).eq_or_lt with hi|hi
    · rw [← hi]; simp; positivity
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < k⁻¹ / p i by positivity)) hi.le
    rw [Real.log_div (by positivity) hi.ne',Real.log_inv,mul_sub, mul_sub,
      mul_div_cancel₀ _ hi.ne'] at he
    linarith
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show (Fintype.card L:ℝ) * k⁻¹ = 1 from
      mul_inv_cancel₀ hk.ne',sub_self,add_zero,one_mul] at e
  simp only [shannon,Real.logb,← mul_div_assoc,← Finset.sum_div,← neg_div]
  exact div_le_div_of_nonneg_right e (Real.log_nonneg (by norm_num))
open Matrix Block.SpectralWords Mix
variable {K : Type} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1500000
def bath (A : L → Matrix J I ℂ) (X : Mat I) : Mat L :=
  Matrix.of fun a b => ((A a)ᴴ * A b * X).trace

lemma bath_g (A : L → Matrix J I ℂ) (X : Mat I) (hx : X.PosSemidef) :
    bath A X = (Embed.col A X)ᴴ * Embed.col A X := by
  ext i j
  exact (Embed.pair A X hx i j).symm

lemma coherent (A : L → Matrix J I ℂ) (X : Mat I) (hx : X.PosSemidef) :
    coherentInformation (krausApply A) X = vnEntropy (krausApply A X) - vnEntropy (bath A X) := by
  rw [bath_g _ _ hx,← Embed.env]
  rfl

lemma outD (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (X : Mat I) (hx : IsDensityMatrix X) :
    IsDensityMatrix (krausApply A X) := by
  refine ⟨posSemidef_sum _ (fun i _ => hx.1.mul_mul_conjTranspose_same _),?_⟩
  rw [Recover.RecoveryChain.traceDec _ ha,hx.2]

lemma bathD (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (X : Mat I) (hx : IsDensityMatrix X) :
    IsDensityMatrix (bath A X) := by
  constructor
  · rw [bath_g _ _ hx.1]
    exact posSemidef_conjTranspose_mul_self _
  · change (∑ i, ((A i)ᴴ * A i * X).trace) = 1
    rw [← trace_sum,← Matrix.sum_mul,show ∑ i, (A i)ᴴ * A i = 1 from ha,Matrix.one_mul,hx.2]

lemma bathMix (A : L → Matrix J I ℂ) (p : K → ℝ) (Z : K → Mat I) :
    bath A (mixture p Z) = mixture p (fun i => bath A (Z i)) := by
  ext x y
  simp only [bath,mixture,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_sum,
    Matrix.mul_smul,trace_sum,trace_smul]

lemma outMix (A : L → Matrix J I ℂ) (p : K → ℝ) (Z : K → Mat I) :
    krausApply A (mixture p Z) = mixture p (fun i => krausApply A (Z i)) := by
  simp only [mixture,krausApply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.smul_sum]
  rw [Finset.sum_comm]

lemma mixBound (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (p : K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (Z : K → Mat I) (hz : ∀ i, IsDensityMatrix (Z i))
    (b : ℝ) (hb : ∀ i, coherentInformation (krausApply A) (Z i) ≤ b) :
    coherentInformation (krausApply A) (mixture p Z) ≤ shannon p + b := by
  have hm : (mixture p Z).PosSemidef := posSemidef_sum _ (fun i _ =>
    (hz i).1.smul (Complex.zero_le_real.mpr (hp i)))
  rw [coherent _ _ hm,outMix,bathMix]
  have u := upper p _ hp (fun i => outD A ha _ (hz i))
  have l := lower p _ hp hs (fun i => bathD A ha _ (hz i))
  refine (sub_le_sub u l).trans ?_
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  apply add_le_add_right
  calc
    _ ≤ ∑ i, p i * b := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub,← coherent _ _ (hz i).1]
      exact mul_le_mul_of_nonneg_left (hb i) (hp i)
    _ = b := by rw [← Finset.sum_mul,hs,one_mul]

def tens {n : ℕ} (B : Fin n → Matrix J I ℂ) : Matrix (Fin n → J) (Fin n → I) ℂ :=
  Matrix.of fun x y => ∏ i, B i (x i) (y i)
lemma product {n : ℕ} (B : Fin n → Matrix J I ℂ) (C : Fin n → Matrix I K ℂ) :
    tens B * tens C = tens (fun i => B i * C i) := by
  ext x y
  simp only [tens,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => I) (fun i k => B i (x i) k * C i k (y i))]
  simp only [Finset.prod_mul_distrib]
lemma adj {n : ℕ} (B : Fin n → Matrix J I ℂ) : (tens B)ᴴ = tens (fun i => (B i)ᴴ) := by
  ext x y
  simp [tens,conjTranspose_apply]
lemma tr {n : ℕ} (B : Fin n → Mat I) : (tens B).trace = ∏ i, (B i).trace := by
  simp only [trace,Matrix.diag_apply,tens,Matrix.of_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => I) (fun i k => B i k k)).symm

lemma bathPow (A : L → Matrix J I ℂ) (X : Mat I) (n : ℕ) :
    bath (fun w : Fin n → L => tensorKraus A w) (tensorDensity X n) = tensorDensity (bath A X) n := by
  ext w v
  change ((tens (fun i => A (w i)))ᴴ * tens (fun i => A (v i)) * tens (fun _ : Fin n => X)).trace = _
  rw [adj,product,product,tr]
  rfl

lemma outPow (A : L → Matrix J I ℂ) (X : Mat I) (n : ℕ) :
    krausApply (fun w : Fin n → L => tensorKraus A w) (tensorDensity X n) =
      tensorDensity (krausApply A X) n := by
  ext x y
  change (∑ w : Fin n → L, tens (fun i => A (w i)) * tens (fun _ : Fin n => X) *
    (tens (fun i => A (w i)))ᴴ) x y = _
  simp only [Matrix.sum_apply,adj,product]
  change (∑ w : Fin n → L, ∏ i, (A (w i) * X * (A (w i))ᴴ) (x i) (y i)) = _
  simp only [tensorDensity,krausApply,Matrix.sum_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun i k => (A k * X * (A k)ᴴ) (x i) (y i))).symm

lemma tensorBound [Nonempty I] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (X : Mat I) (hx : IsDensityMatrix X) (n : ℕ) (b : ℝ)
    (hb : ∀ C : CodeProjection (Fin n → I),
      coherentInformation (krausApply (fun w : Fin n → L => tensorKraus A w)) (codeDensity C) ≤ b) :
    (n:ℝ) * coherentInformation (krausApply A) X ≤
      Real.logb 2 ((n:ℝ) + 1) * Fintype.card I + b := by
  obtain ⟨p,C,hp,hs,e⟩ := Types.decompose hx n
  have h := mixBound _ (Ach.tensorTp A ha n) p hp hs (fun i => codeDensity (C i))
    (fun i => ⟨(Recover.Direct.props _).1,Types.traceCode _⟩) b (fun i => hb (C i))
  have hpos : (tensorDensity X n).PosSemidef := by
    rw [e]
    exact posSemidef_sum _ (fun i _ => (Recover.Direct.props _).1.smul (Complex.zero_le_real.mpr (hp i)))
  rw [← e,coherent _ _ hpos,outPow,bathPow,Types.tEntropy (outD _ ha _ hx),
    Types.tEntropy (bathD _ ha _ hx),← mul_sub,← coherent _ _ hx.1] at h
  refine h.trans (add_le_add_left ?_ _)
  have hh := weight_max p hp hs
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.logb_pow,mul_comm] at hh
  exact hh
end Ops


namespace Coding
lemma limitBound (a b d : ℝ) (h : ∀ n : ℕ, 0 < n →
    (n:ℝ)*a ≤ Real.logb 2 ((n:ℝ)+1)*d + b*(n:ℝ)) : a ≤ b := by
  by_contra! ha
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).mul_const (2*d/Real.log 2)
  rw [zero_mul] at he
  refine (not_le_of_gt (sub_pos.mpr ha)) (ge_of_tendsto he ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  change a-b ≤ Real.log ((n:ℝ)+1) / ((n:ℝ)+1) * (2*d/Real.log 2)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have g : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm := h n hn
  unfold Real.logb at hm
  simp only [div_eq_mul_inv] at hm ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr ha.le)]

lemma arbitrary [Nonempty I] [Nonempty J] (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (X : Matrix I I ℂ) (hx : IsDensityMatrix X) :
    coherentInformation (krausApply A) X ≤ limsupCodeCapacity (krausApply A) := by
  apply limitBound _ _ (Fintype.card I)
  intro n hn
  refine Ops.tensorBound A ha X hx n _ ?_
  intro C
  have hb := Flatten.capacity A ha n hn
  rw [Recover.RecoveryChain.allWords] at hb
  exact (aux85c8 _ (Recover.RecoveryChain.chan _ (Ach.tensorTp A ha n)) C).trans hb
end Coding

theorem aux3795 [Nonempty I] [Nonempty J]
    (N : Superop I J) (hN : IsChannel N) (m : ℕ) (hm : 0 < m)
    (rho : Matrix (Fin m → I) (Fin m → I) ℂ) (hrho : IsDensityMatrix rho) :
    coherentInformation (piSuperop (fun _ : Fin m => N)) rho / (m : ℝ) ≤ limsupCodeCapacity N := by
  obtain ⟨l,A,ha,h⟩ := hN
  rw [show N = krausApply A from funext h]
  have hb := Flatten.capacity A ha m hm
  rw [Recover.RecoveryChain.allWords] at hb ⊢
  exact (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr
    ((Coding.arbitrary _ (Ach.tensorTp A ha m) rho hrho).trans hb)

namespace Pair
open Matrix Block.SpectralWords Mix Ops
variable {K H G : Type} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
set_option maxHeartbeats 1600000
lemma density (X : Mat I) (Y : Mat K) (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) :
    IsDensityMatrix (kronecker X Y) := by
  refine ⟨hx.1.kronecker hy.1,?_⟩
  unfold kronecker
  rw [trace_kronecker,hx.2,hy.2,one_mul]

lemma entropyPair (X : Mat I) (Y : Mat K) (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) :
    vnEntropy (kronecker X Y) = vnEntropy X + vnEntropy Y := by
  let U : Mat I := hx.1.isHermitian.eigenvectorUnitary
  let V : Mat K := hy.1.isHermitian.eigenvectorUnitary
  let d := hx.1.isHermitian.eigenvalues
  let e := hy.1.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := hx.1.isHermitian.eigenvectorUnitary.property.1
  have hv : Vᴴ * V = 1 := hy.1.isHermitian.eigenvectorUnitary.property.1
  let W := kronecker U V
  have hw : Wᴴ * W = 1 := by
    unfold W kronecker
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]
  let p := fun b : I × K => d b.1 * e b.2
  let D := diagonal (fun b => (p b:ℂ))
  have hd : D.PosSemidef := PosSemidef.diagonal (fun b => Complex.zero_le_real.mpr
    (mul_nonneg (hx.1.eigenvalues_nonneg _) (hy.1.eigenvalues_nonneg _)))
  have eq : kronecker X Y = W * D * Wᴴ := by
    have h : X = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
      refine hx.1.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have g : Y = V * diagonal (fun i => (e i:ℂ)) * Vᴴ := by
      refine hy.1.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    refine (congrArg₂ Matrix.kronecker h g).trans ?_
    unfold W kronecker D p
    rw [mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,conjTranspose_kronecker]
    simp only [Complex.ofReal_mul]
  have h := rotate D Wᴴ hd (by rw [conjTranspose_conjTranspose,hw])
  rw [conjTranspose_conjTranspose] at h
  rw [eq,h,Block.Exchange.diagEnt,weighted d (fun _ => e) (fun _ => trOne hy),← Finset.sum_mul,
    show ∑ i, d i = 1 from trOne hx,one_mul,entropy hx,entropy hy]

def parallel (A : L → Matrix J I ℂ) (B : G → Matrix H K ℂ) :=
  fun i : L × G => kronecker (A i.1) (B i.2)

lemma outputPair (A : L → Matrix J I ℂ) (B : G → Matrix H K ℂ) (X : Mat I) (Y : Mat K) :
    krausApply (parallel A B) (kronecker X Y) = kronecker (krausApply A X) (krausApply B Y) := by
  simp only [parallel,krausApply,Fintype.sum_prod_type,kronecker,conjTranspose_kronecker,
    ← mul_kronecker_mul]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma envPair (A : L → Matrix J I ℂ) (B : G → Matrix H K ℂ) (X : Mat I) (Y : Mat K) :
    bath (parallel A B) (kronecker X Y) = kronecker (bath A X) (bath B Y) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [parallel,bath,Matrix.of_apply,kronecker,kroneckerMap_apply,conjTranspose_kronecker,
    ← mul_kronecker_mul,trace_kronecker]

lemma sumInfo (A : L → Matrix J I ℂ) (B : G → Matrix H K ℂ) (X : Mat I) (Y : Mat K)
    (ha : IsKrausFamily A) (hb : IsKrausFamily B) (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) :
    coherentInformation (krausApply (parallel A B)) (kronecker X Y) =
      coherentInformation (krausApply A) X + coherentInformation (krausApply B) Y := by
  rw [coherent _ _ (density _ _ hx hy).1,outputPair,envPair,
    entropyPair _ _ (outD _ ha _ hx) (outD _ hb _ hy),
    entropyPair _ _ (bathD _ ha _ hx) (bathD _ hb _ hy),coherent _ _ hx.1,coherent _ _ hy.1]
  ring

lemma isoentropy (X : Mat I) (U : Matrix I H ℂ) (hX : X.PosSemidef) (hu : U * Uᴴ = 1) :
    vnEntropy (Uᴴ * X * U) = vnEntropy X := by
  let S := cfc Real.sqrt X
  obtain ⟨hs,he⟩ := Recover.Direct.root X hX
  have h : Sᴴ = S := hs.isHermitian.eq
  have e := Block.Exchange.gram (S * U)
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc S U Uᴴ,hu,
    Matrix.mul_one,h,show S * S = X from he,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ S S,
    show S * S = X from he] at e
  exact e.symm

lemma post (A : L → Matrix J I ℂ) (X : Mat I) (hx : X.PosSemidef)
    (V : Matrix H J ℂ) (hv : Vᴴ * V = 1) :
    coherentInformation (krausApply (fun i => V * A i)) X = coherentInformation (krausApply A) X := by
  have e : bath (fun i => V * A i) X = bath A X := by
    ext a b
    simp only [bath,Matrix.of_apply,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,
      hv,Matrix.mul_one]
  have g : krausApply (fun i => V * A i) X = V * krausApply A X * Vᴴ := by
    simp only [krausApply,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  have hp : (krausApply A X).PosSemidef := posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same _
  have hr := isoentropy _ Vᴴ hp (by rw [conjTranspose_conjTranspose,hv])
  rw [conjTranspose_conjTranspose] at hr
  rw [coherent _ _ hx,coherent _ _ hx,g,e,hr]
end Pair
namespace Pair
open Matrix Block.SpectralWords Flatten Recover.RecoveryChain
def cat (n m : ℕ) (I : Type) :
    ((Fin n → I) × (Fin m → I)) ≃ (Fin (n+m) → I) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl I))

abbrev channel (A : L → Matrix J I ℂ) (n : ℕ) := piSuperop (fun _ : Fin n => krausApply A)

lemma combine (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (n m : ℕ)
    (X : Mat (Fin n → I)) (Y : Mat (Fin m → I)) (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) :
    ∃ Z : Mat (Fin (n+m) → I), IsDensityMatrix Z ∧
      coherentInformation (channel A (n+m)) Z =
      coherentInformation (channel A n) X + coherentInformation (channel A m) Y := by
  let U := perm (cat n m I)
  let V := perm (cat n m J)
  let W := kronecker X Y
  let T := parallel (fun w : Fin n → L => tensorKraus A w) (fun w : Fin m → L => tensorKraus A w)
  let F := fun w => tensorKraus A (cat n m L w)
  have hu : Uᴴ * U = 1 := isom _
  have hv : Vᴴ * V = 1 := isom _
  have hw := density X Y hx hy
  have he : channel A (n+m) = krausApply F := by
    unfold channel
    rw [allWords]
    funext Z
    exact ((cat n m L).sum_comp (fun w => tensorKraus A w * Z * (tensorKraus A w)ᴴ)).symm
  have hf : (fun i => F i * U) = fun i => V * T i := by
    funext w
    have h : Vᴴ * F w * U = T w := by
      ext x y
      have k : (Vᴴ * F w * U) x y = F w (cat n m J x) (cat n m I y) := by
        simp [V,U,perm,Matrix.mul_apply,conjTranspose_apply,apply_ite,ite_mul]
      rw [k]
      unfold F T parallel tensorKraus
      rw [← (finSumFinEquiv (m:=n) (n:=m)).prod_comp (fun a =>
        A (cat n m L w a) (cat n m J x a) (cat n m I y a)),Fintype.prod_sum_type]
      simp [cat]
      rfl
    rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc,show V * Vᴴ = 1 from onto _,Matrix.one_mul]
  refine ⟨U * W * Uᴴ,⟨hw.1.mul_mul_conjTranspose_same _,?_⟩,?_⟩
  · rw [trace_mul_cycle,hu,Matrix.one_mul,show W.trace = 1 from hw.2]
  rw [he,Embed.coherent _ _ _ hw.1,hf,post T W hw.1 V hv]
  unfold channel
  rw [allWords A n,allWords A m]
  exact sumInfo _ _ X Y (Ach.tensorTp A ha n) (Ach.tensorTp A ha m) hx hy
end Pair

namespace Pair
open Matrix Block.SpectralWords Recover.RecoveryChain
variable [Nonempty I] [Nonempty J]
def valsI (A : L → Matrix J I ℂ) (n : ℕ) :=
  {r : ℝ | ∃ X : Mat (Fin n → I), IsDensityMatrix X ∧ r = coherentInformation (channel A n) X}

lemma nonemptyI (A : L → Matrix J I ℂ) (n : ℕ) : (valsI A n).Nonempty := by
  refine ⟨_,mixed _,⟨Block.Reduced.mix _,?_⟩,rfl⟩
  rw [mixed,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by positivity : (Fintype.card (Fin n → I):ℂ) ≠ 0)]

lemma boundI (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r ∈ valsI A n) :
    r ≤ limsupCodeCapacity (krausApply A) * n := by
  obtain ⟨X,hx,rfl⟩ := hr
  exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp
    (aux3795 _ (chan A ha) n hn X hx)

lemma maxBound (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) (n : ℕ) (hn : 0 < n) :
    singleUseInformation (channel A n) ≤ limsupCodeCapacity (krausApply A) * n :=
  csSup_le (nonemptyI A n) (boundI A ha n hn)

lemma super (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    singleUseInformation (channel A n) + singleUseInformation (channel A m) ≤
      singleUseInformation (channel A (n+m)) := by
  apply add_le_of_le_sub_right
  refine csSup_le (nonemptyI A n) ?_
  rintro r ⟨X,hx,rfl⟩
  apply le_sub_iff_add_le.mpr
  apply add_le_of_le_sub_left
  refine csSup_le (nonemptyI A m) ?_
  rintro s ⟨Y,hy,rfl⟩
  obtain ⟨Z,hz,h⟩ := combine A ha n m X Y hx hy
  apply le_sub_iff_add_le'.mpr
  rw [← h]
  exact le_csSup (show BddAbove (valsI A (n+m)) from ⟨_,boundI A ha _ (by omega)⟩) ⟨Z,hz,rfl⟩

lemma limit (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) :
    Tendsto (blockCoherentMaximumRate (krausApply A)) atTop (nhds (regularizedInformation (krausApply A))) ∧
    regularizedInformation (krausApply A) ≤ limsupCodeCapacity (krausApply A) := by
  let u := fun n : ℕ => if n = 0 then (0:ℝ) else - singleUseInformation (channel A n)
  have hs : Subadditive u := by
    intro n m
    by_cases hn : n = 0
    · subst n; simp [u]
    by_cases hm : m = 0
    · subst m; simp [u]
    simp only [u,if_neg hn,if_neg hm,if_neg (show n+m ≠ 0 by omega)]
    linarith [super A ha (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)]
  have hb : BddBelow (Set.range (fun n : ℕ => u n / n)) := by
    refine ⟨-limsupCodeCapacity (krausApply A),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,div_zero,neg_nonpos]
      exact le_csSup (Ach.boundedRates _) (Ach.zeroRate A ha)
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),neg_mul]
    simp only [u,if_neg hn,neg_le_neg_iff]
    exact maxBound A ha n (Nat.pos_of_ne_zero hn)
  have ht : Tendsto (blockCoherentMaximumRate (krausApply A)) atTop (nhds (-hs.lim)) := by
    have g := ((hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)).neg
    change Tendsto (fun t : ℕ => blockCoherentMaximumRate (krausApply A) t) atTop _
    simpa [Function.comp_def,u,neg_div,blockCoherentMaximumRate,channel] using g
  have hl : regularizedInformation (krausApply A) = -hs.lim := ht.limsup_eq
  rw [hl]
  refine ⟨ht,le_of_tendsto ht (Eventually.of_forall fun n => ?_)⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n + 1)).mpr
  simpa only [Nat.cast_add,Nat.cast_one] using maxBound A ha (n+1) (Nat.succ_pos n)
end Pair

namespace Mix
open Matrix Block.SpectralWords
set_option maxHeartbeats 1400000
variable (Z : L → Mat I)
lemma rawUpper (hz : ∀ i, (Z i).PosSemidef) :
    vnEntropy (∑ i, Z i) ≤ ∑ i, vnEntropy (Z i) := by
  let d := fun i => (hz i).isHermitian.eigenvalues
  let U := fun i => (hz i).isHermitian.eigenvectorUnitary.val
  let a := fun i k => (Real.sqrt (d i k):ℂ)
  let W : Matrix I (L × I) ℂ := Matrix.of fun j b => U b.1 j b.2 * a b.1 b.2
  have ha (i : L) (k : I) : star (a i k) * a i k = (d i k:ℂ) := by
    simp only [a,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ d i k from (hz i).eigenvalues_nonneg k)]
  have e : (∑ i, Z i) = W * Wᴴ := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Fintype.sum_prod_type,conjTranspose_apply,W,Matrix.of_apply,star_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [entries _ (hz i).isHermitian]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (U i x k * (d i k:ℂ) * star (U i y k)) = _
    linear_combination -(U i x k * star (U i y k)) * ha i k
  have hdiag : diagR (Wᴴ * W) = fun b : L × I => d b.1 b.2 := by
    funext ⟨i,k⟩
    have h : (Wᴴ*W) (i,k) (i,k) = (d i k:ℂ) := by
      have hu : (U i)ᴴ * U i = 1 := (hz i).isHermitian.eigenvectorUnitary.property.1
      calc
        _ = (star (a i k) * a i k) * ((U i)ᴴ * U i) k k := by
          simp only [Matrix.mul_apply,W,Matrix.of_apply,conjTranspose_apply,star_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hu,Matrix.one_apply_eq,mul_one,ha]
    simp [diagR,h]
  rw [e,Block.Exchange.gram]
  apply (diagUpper _ (posSemidef_conjTranspose_mul_self W)).trans
  rw [hdiag,S,Fintype.sum_prod_type]
  simp_rw [fun i => spectralS _ (hz i).isHermitian, S]
  exact le_rfl

variable (p : L → ℝ)
lemma rawLower (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hz : ∀ i, (Z i).PosSemidef) :
    ∑ i, p i * vnEntropy (Z i) ≤ vnEntropy (mixture p Z) := by
  let M := mixture p Z
  have hM : M.PosSemidef := posSemidef_sum _ fun i _ =>
    (hz i).smul (Complex.zero_le_real.mpr (hp i))
  let U := hM.isHermitian.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hM.isHermitian.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hM.isHermitian.eigenvectorUnitary.property.2
  let D := fun i => Uᴴ * Z i * U
  have hd (i : L) : (D i).PosSemidef := (hz i).conjTranspose_mul_mul_same U
  have e : mixture p D = diagonal (fun j => (hM.isHermitian.eigenvalues j:ℂ)) := by
    have he : M = U * diagonal (fun j => (hM.isHermitian.eigenvalues j:ℂ)) * Uᴴ := by
      refine hM.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have g : mixture p D = Uᴴ * M * U := by
      simp only [M,mixture,D,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [g,congrArg (fun A => Uᴴ * A * U) he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
  have eig (j : I) : hM.isHermitian.eigenvalues j = ∑ i, p i * diagR (D i) j := by
    have t := congrArg (fun X : Mat I => (X j j).re) e.symm
    simpa [mixture,Matrix.sum_apply,Complex.re_sum,diagR] using t
  have a (i : L) : vnEntropy (Z i) ≤ shannon (diagR (D i)) := by
    rw [← rotate _ U (hz i) hv]
    exact diagUpper _ (hd i)
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i) (hp i)).trans ?_
  rw [spectralS _ hM.isHermitian]
  simp only [S,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eig]
  exact jensen _ _ hp hs fun i => (Complex.nonneg_iff.mp ((hd i).diag_nonneg : 0 ≤ D i j j)).1
variable {K : Type} [Fintype K] [DecidableEq K]
lemma rawPair (X : Mat I) (Y : Mat K) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    vnEntropy (kronecker X Y) = vnEntropy X * Y.trace.re + X.trace.re * vnEntropy Y := by
  let U : Mat I := hx.isHermitian.eigenvectorUnitary
  let V : Mat K := hy.isHermitian.eigenvectorUnitary
  let d := hx.isHermitian.eigenvalues
  let e := hy.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := hx.isHermitian.eigenvectorUnitary.property.1
  have hv : Vᴴ * V = 1 := hy.isHermitian.eigenvectorUnitary.property.1
  let W := kronecker U V
  have hw : Wᴴ * W = 1 := by
    unfold W kronecker
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]
  let p := fun b : I × K => d b.1 * e b.2
  let D := diagonal (fun b => (p b:ℂ))
  have hd : D.PosSemidef := PosSemidef.diagonal (fun b => Complex.zero_le_real.mpr
    (mul_nonneg (hx.eigenvalues_nonneg _) (hy.eigenvalues_nonneg _)))
  have eq : kronecker X Y = W * D * Wᴴ := by
    have h : X = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
      refine hx.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have g : Y = V * diagonal (fun i => (e i:ℂ)) * Vᴴ := by
      refine hy.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    refine (congrArg₂ Matrix.kronecker h g).trans ?_
    unfold W kronecker D p
    rw [mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,conjTranspose_kronecker]
    simp only [Complex.ofReal_mul]
  have h := rotate D Wᴴ hd (by rw [conjTranspose_conjTranspose,hw])
  rw [conjTranspose_conjTranspose] at h
  have hd' : ∑ i, d i = X.trace.re := by
    simpa [d,Complex.re_sum] using congrArg Complex.re (wt X hx.isHermitian)
  have he' : ∑ i, e i = Y.trace.re := by
    simpa [e,Complex.re_sum] using congrArg Complex.re (wt Y hy.isHermitian)
  rw [eq,h,Block.Exchange.diagEnt,spectralS _ hx.isHermitian,spectralS _ hy.isHermitian]
  simp only [S,p,Fintype.sum_prod_type,splitVal,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hd',he']
  change X.trace.re * (∑ i, val (e i)) + Y.trace.re * (∑ i, val (d i)) = _
  ring

lemma weight_raw [Nonempty L] (p : L → ℝ) (hp : ∀ i, 0 ≤ p i) :
    shannon p ≤ (∑ i, p i) * Real.logb 2 (Fintype.card L:ℝ) + 1 / Real.log 2 := by
  let k := (Fintype.card L:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have h (i : L) : -(p i * Real.log (p i)) ≤ p i * Real.log k + (k⁻¹ - p i) := by
    rcases (hp i).eq_or_lt with hi|hi
    · rw [← hi]; simp; positivity
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < k⁻¹ / p i by positivity)) hi.le
    rw [Real.log_div (by positivity) hi.ne',Real.log_inv,mul_sub, mul_sub,
      mul_div_cancel₀ _ hi.ne'] at he
    linarith
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show (Fintype.card L:ℝ) * k⁻¹ = 1 from
      mul_inv_cancel₀ hk.ne'] at e
  simp only [shannon,Real.logb,← mul_div_assoc,← Finset.sum_div,← neg_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact e.trans (add_le_add_right (sub_le_self _ (Finset.sum_nonneg fun i _ => hp i)) _)

end Mix

namespace Mix
open Matrix Block.SpectralWords
lemma scaleS (X : Mat I) (hx : X.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    vnEntropy ((t:ℂ) • X) = t*vnEntropy X + val t * X.trace.re := by
  let U : Mat I := hx.isHermitian.eigenvectorUnitary
  let d := hx.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := hx.isHermitian.eigenvectorUnitary.property.1
  let D := diagonal (fun i => ((t*d i:ℝ):ℂ))
  have hd : D.PosSemidef := PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr
    (mul_nonneg ht (hx.eigenvalues_nonneg _)))
  have e : (t:ℂ) • X = U * D * Uᴴ := by
    have h : X = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
      refine hx.isHermitian.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have g : D = (t:ℂ) • diagonal (fun i => (d i:ℂ)) := by
      ext i j; by_cases he : i=j <;> simp [D,Matrix.diagonal_apply,he]
    rw [h,g,Matrix.mul_smul,Matrix.smul_mul]
  have h := rotate D Uᴴ hd (by rw [conjTranspose_conjTranspose,hu])
  rw [conjTranspose_conjTranspose] at h
  have hd' : ∑ i, d i = X.trace.re := by
    simpa [d,Complex.re_sum] using congrArg Complex.re (wt X hx.isHermitian)
  rw [e,h,Block.Exchange.diagEnt,spectralS _ hx.isHermitian]
  simp only [S,splitVal,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hd']
  rw [mul_comm _ (val t)]
lemma subadd (X Y : Mat I) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    vnEntropy (X+Y) ≤ vnEntropy X + vnEntropy Y := by
  let Z := fun b : Bool => if b then X else Y
  have hz : ∀ i, (Z i).PosSemidef := by intro i; cases i <;> simp [Z,hx,hy]
  simpa [Z,Fintype.sum_bool] using rawUpper Z hz
lemma lowerSum (X Y : Mat I) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    vnEntropy X + vnEntropy Y - (X+Y).trace.re ≤ vnEntropy (X+Y) := by
  let Z := fun b : Bool => if b then X else Y
  have hz : ∀ i, (Z i).PosSemidef := by intro i; cases i <;> simp [Z,hx,hy]
  have h := rawLower Z (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fintype.sum_bool]) hz
  simp only [mixture,Fintype.sum_bool,Z,if_true,Bool.false_eq_true,if_false,← smul_add] at h
  have he : val (1/2) = 1/2 := by
    rw [val,one_div,Real.logb_inv,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    ring
  rw [scaleS _ (hx.add hy) _ (by norm_num),he] at h
  linarith
lemma entLo (X : Mat I) (hx : X.PosSemidef) (ht : X.trace.re ≤ 1) : 0 ≤ vnEntropy X := by
  rw [spectralS _ hx.isHermitian,S]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : ∑ i, hx.isHermitian.eigenvalues i = X.trace.re := by
    simpa [Complex.re_sum] using congrArg Complex.re (wt X hx.isHermitian)
  have a := hx.eigenvalues_nonneg i
  have b : hx.isHermitian.eigenvalues i ≤ 1 := (Finset.single_le_sum
    (fun j _ => hx.eigenvalues_nonneg j) (Finset.mem_univ i)).trans (h.le.trans ht)
  unfold val Real.logb
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos a
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos a b) (Real.log_nonneg (by norm_num))))
lemma entHi [Nonempty I] (X : Mat I) (hx : X.PosSemidef) :
    vnEntropy X ≤ X.trace.re * Real.logb 2 (Fintype.card I:ℝ) + 1/Real.log 2 := by
  have h : ∑ i, hx.isHermitian.eigenvalues i = X.trace.re := by
    simpa [Complex.re_sum] using congrArg Complex.re (wt X hx.isHermitian)
  rw [spectralS _ hx.isHermitian,← h]
  exact weight_raw _ hx.eigenvalues_nonneg
lemma codeEnt (C : CodeProjection I) : vnEntropy (codeDensity C) = Real.logb 2 (C.dimension:ℝ) := by
  obtain ⟨S,V,hv,hp,hd⟩ := Embed.factor_code C
  haveI : Nonempty S := Fintype.card_pos_iff.mp (by rw [hd]; exact C.positive)
  have he : V * mixed S * Vᴴ = codeDensity C := by
    rw [mixed,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hp,hd,codeDensity]
  have h := Pair.isoentropy _ Vᴴ (Block.Reduced.mix S) (by rw [conjTranspose_conjTranspose,hv])
  have hj : mixed S = Matrix.diagonal (fun _ : S => (↑((Fintype.card S:ℝ)⁻¹):ℂ)) := by
    ext a b
    by_cases g : a=b <;> simp [mixed,Matrix.one_apply,Matrix.diagonal_apply,g]
  rw [conjTranspose_conjTranspose,he] at h
  rw [h,hj,Block.Exchange.diagEnt,← hd]
  simp only [shannon,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (Fintype.card S : ℝ) ≠ 0),one_mul,Real.logb_inv,neg_neg]
end Mix

namespace Frames
open Matrix Block.SpectralWords Recover Recover.Direct
set_option maxHeartbeats 1000000
variable (C : CodeProjection I) (A : L → Matrix J I ℂ) (D : E → Matrix I J ℂ)
def F (r : E) (a : L) := D r * A a * codeDensity C
def T : Matrix E L ℂ := Matrix.of fun r a => (F C A D r a).trace
def Q := (T C A D)ᴴ * T C A D
def G (r : E) (a : L) := T C A D r a • codeDensity C
def pack (M : E → L → Mat I) : Matrix (I × E) (I × L) ℂ :=
  Matrix.of fun x y => M x.2 y.2 x.1 y.1
def g (X : Matrix E L ℂ) := (C.dimension:ℂ) • (Xᴴ * X)
lemma gp (X : Matrix E L ℂ) : (g C X).PosSemidef :=
  (posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast (Nat.zero_le C.dimension) : 0 ≤ (C.dimension:ℂ))
lemma block (M N : E → L → Mat I) (a b : L) :
    part ((C.dimension:ℂ) • ((pack M)ᴴ * pack N)) a b =
      ∑ r, (C.dimension:ℂ) • ((M r a)ᴴ * N r b) := by
  ext x y
  simp only [part,Matrix.of_apply,Matrix.smul_apply,Matrix.mul_apply,Fintype.sum_prod_type,pack,conjTranspose_apply,
    Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
lemma stack (hd : IsKrausFamily D) : g C (pack (F C A D)) = g C (W C A) := by
  let V : Matrix (I × E) J ℂ := Matrix.of fun x y => D x.2 x.1 y
  have hv : Vᴴ * V = 1 := by
    rw [← show (∑ i, (D i)ᴴ * D i) = 1 from hd]
    ext x y
    simp only [V,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have h : pack (F C A D) = V * W C A := by
    ext ⟨x,r⟩ ⟨y,a⟩
    change (D r * A a * codeDensity C) x y = (D r * (A a * codeDensity C)) x y
    rw [Matrix.mul_assoc]
  rw [g,h,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]; rfl
lemma input : (C.dimension:ℂ) • (W C A * (W C A)ᴴ) = krausApply A (codeDensity C) := by
  have e : W C A * (W C A)ᴴ = ∑ a, A a * codeDensity C * (A a * codeDensity C)ᴴ := by
    ext x y
    simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,W,Matrix.of_apply,Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [e,Finset.smul_sum,krausApply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul,(props C).1.isHermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc (A i),← Matrix.smul_mul,← Matrix.mul_smul,(props C).2.2]
lemma output : vnEntropy (g C (W C A)) = vnEntropy (krausApply A (codeDensity C)) := by
  rw [← input,g,← Complex.ofReal_natCast, Mix.scaleS _ (posSemidef_conjTranspose_mul_self _) _ (by positivity),
    Mix.scaleS _ (posSemidef_self_mul_conjTranspose _) _ (by positivity),
    Block.Exchange.gram (W C A),trace_mul_comm (W C A)]
lemma ideal : g C (pack (G C A D)) = kronecker (codeDensity C) (Q C A D) := by
  have he (a b : L) : part (g C (pack (G C A D))) a b = Q C A D a b • codeDensity C := by
    rw [g,block,Q,Matrix.mul_apply,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G,G,Matrix.conjTranspose_smul,(props C).1.isHermitian.eq,Matrix.smul_mul,Matrix.mul_smul,
      smul_comm (C.dimension:ℂ),smul_comm (C.dimension:ℂ),(props C).2.2,smul_smul,conjTranspose_apply]
  ext ⟨i,a⟩ ⟨j,b⟩
  have h := congrArg (fun X : Mat I => X i j) (he a b)
  change g C (pack (G C A D)) (i,a) (j,b) = codeDensity C i j * Q C A D a b
  simpa only [part,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,mul_comm] using h
lemma score : (Q C A D).trace.re =
    stateEntanglementFidelity (krausApply D ∘ krausApply A) (codeDensity C) := by
  rw [RecoveryChain.eval]
  simp only [Q,trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,T,Matrix.of_apply,F,
    sc _ (props C).1,Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  simp
end Frames

namespace Frames
open Matrix Block.SpectralWords Recover Recover.Direct
set_option maxHeartbeats 1200000
variable (C : CodeProjection I) (A : L → Matrix J I ℂ) (D : E → Matrix I J ℂ)
lemma turn (M : Mat I) :
    ((C.dimension:ℂ) • (codeDensity C * (M * codeDensity C))).trace = (M * codeDensity C).trace := by
  rw [trace_smul,trace_mul_comm,Matrix.mul_assoc,← trace_smul,← Matrix.mul_smul,(props C).2.2]
lemma marginal : traceLeft (g C (W C A)) = Ops.bath A (codeDensity C) := by
  ext i j
  change ((C.dimension:ℂ) • part ((W C A)ᴴ * W C A) i j).trace = ((A i)ᴴ * A j * codeDensity C).trace
  rw [Direct.gram,Matrix.mul_assoc (codeDensity C) _ (A j),Matrix.mul_assoc,turn]
lemma cross : traceLeft ((C.dimension:ℂ) • ((pack (G C A D))ᴴ * pack (F C A D))) = Q C A D := by
  ext i j
  change (part ((C.dimension:ℂ) • ((pack (G C A D))ᴴ * pack (F C A D))) i j).trace = _
  rw [block,trace_sum,Q,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [G,Matrix.conjTranspose_smul,(props C).1.isHermitian.eq,Matrix.smul_mul,
    smul_comm (C.dimension:ℂ),trace_smul,smul_eq_mul,F,turn,conjTranspose_apply]
  rfl
lemma mideal : traceLeft (g C (pack (G C A D))) = Q C A D := by
  rw [ideal]
  ext i j
  change (∑ x, codeDensity C x x * Q C A D i j) = _
  rw [← Finset.sum_mul,show (∑ x, codeDensity C x x) = 1 from Types.traceCode C,one_mul]
lemma adjLeft (M : Mat (I × L)) : traceLeft Mᴴ = (traceLeft M)ᴴ := by
  ext i j; simp [traceLeft]
lemma trLeft (M : Mat (I × L)) : (traceLeft M).trace = M.trace := by
  simp only [traceLeft,trace,diag_apply,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
lemma leftSub (M N : Mat (I × L)) : traceLeft (M-N) = traceLeft M - traceLeft N := by
  ext i j; simp [traceLeft,Finset.sum_sub_distrib]
lemma residual (hd : IsKrausFamily D) :
    traceLeft (g C (pack (F C A D) - pack (G C A D))) = Ops.bath A (codeDensity C) - Q C A D := by
  have h := congrArg Matrix.conjTranspose (cross C A D)
  rw [← adjLeft,Matrix.conjTranspose_smul,star_natCast,conjTranspose_mul,
    conjTranspose_conjTranspose,show (Q C A D)ᴴ = Q C A D by simp [Q]] at h
  simp only [g,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,smul_sub,leftSub]
  rw [h,cross,← g,← g,stack C A D hd,marginal,mideal,sub_self,sub_zero]
lemma leftPos (M : Mat (I × L)) (hp : M.PosSemidef) : (traceLeft M).PosSemidef := by
  have e : traceLeft M = ∑ k : I, M.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
    ext i j; simp [traceLeft,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun _ _ => hp.submatrix _
end Frames

namespace Frames
open Matrix Block.SpectralWords
set_option maxHeartbeats 1500000
variable (C : CodeProjection I)
lemma completion (Y R : Matrix E L ℂ) (t : ℝ) (ht : 0 < t) :
    g C (Y+R) + ((t⁻¹:ℝ):ℂ) • g C ((t:ℂ) • Y - R) =
    g C Y + ((t:ℂ) • g C Y + ((1+t⁻¹:ℝ):ℂ) • g C R) := by
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [g,conjTranspose_add,conjTranspose_sub,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_inv]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma continuity [Nonempty L] (X Y : Matrix E L ℂ) (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/4)
    (hx : (g C X).trace.re = 1) (hy : (g C Y).trace.re ≤ 1)
    (hr : (g C (X-Y)).trace.re ≤ t^2) :
    vnEntropy (g C Y) ≤ vnEntropy (g C X) + (2 + 1/Real.log 2) +
      3*t*Real.logb 2 (Fintype.card L:ℝ) := by
  let B := ((t⁻¹:ℝ):ℂ) • g C ((t:ℂ) • Y - (X-Y))
  let H := (t:ℂ) • g C Y + ((1+t⁻¹:ℝ):ℂ) • g C (X-Y)
  have hb : B.PosSemidef := (gp C _).smul (Complex.zero_le_real.mpr (by positivity))
  have hh : H.PosSemidef := ((gp C _).smul (Complex.zero_le_real.mpr ht.le)).add
    ((gp C _).smul (Complex.zero_le_real.mpr (by positivity)))
  have he : g C X + B = g C Y + H := by
    simpa only [add_sub_cancel] using completion C Y (X-Y) t ht
  have hm : H.trace.re ≤ 3*t := by
    simp only [H,trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    calc
      _ ≤ t*1 + (1+t⁻¹)*t^2 := add_le_add
        (mul_le_mul_of_nonneg_left hy ht.le) (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = 2*t+t^2 := by field_simp; ring
      _ ≤ 3*t := by nlinarith
  have hm' := congrArg (fun Z : Mat L => Z.trace.re) he
  simp only [trace_add,Complex.add_re,hx] at hm'
  have htB : B.trace.re ≤ 3*t := by linarith
  have hn := Mix.entLo _ hh (by linarith)
  have h1 := Mix.subadd _ _ (gp C X) hb
  rw [he] at h1
  have h2 := Mix.lowerSum _ _ (gp C Y) hh
  rw [trace_add,Complex.add_re] at h2
  have hd := Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast Fintype.card_pos (α := L) :
    1 ≤ (Fintype.card L:ℝ))
  have h3 := Mix.entHi _ hb
  linarith [mul_le_mul_of_nonneg_right htB hd]
end Frames

namespace Frames
open Matrix Block.SpectralWords Recover Recover.RecoveryChain
set_option maxHeartbeats 1600000
variable [Nonempty I] [Nonempty L]
lemma finite (C : CodeProjection I) (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/4)
    (hf : 1-t^2 < recoveredEntanglementFidelity (krausApply A) (codeDensity C)) :
    Real.logb 2 (C.dimension:ℝ) ≤ coherentInformation (krausApply A) (codeDensity C) +
      (2 + 2/Real.log 2) + 5*t*Real.logb 2 (Fintype.card (I × L):ℝ) := by
  have hn : (vals (krausApply A) (codeDensity C)).Nonempty := by
    obtain ⟨D,hD⟩ := hasDec (I := I) J
    exact ⟨_,D,hD,rfl⟩
  obtain ⟨_,⟨V,⟨n,D,hd,he⟩,rfl⟩,hdec⟩ := exists_lt_of_lt_csSup hn hf
  rw [show V = krausApply D from funext he,← score] at hdec
  let X := pack (F C A D)
  let Y := pack (G C A D)
  let B := Ops.bath A (codeDensity C)
  let P := Q C A D
  let q := P.trace.re
  have hp : P.PosSemidef := posSemidef_conjTranspose_mul_self _
  have hc : IsDensityMatrix (codeDensity C) := ⟨(Direct.props C).1,Types.traceCode C⟩
  have hb : B.trace = 1 := (Ops.bathD _ ha _ hc).2
  have hpos : (B-P).PosSemidef := by
    unfold B P; rw [← residual C A D hd]; exact leftPos _ (gp _ _)
  have heB : (B-P).trace.re = 1-q := by rw [trace_sub,hb,Complex.sub_re]; rfl
  have hq : q ≤ 1 := sub_nonneg.mp (heB ▸ (Complex.nonneg_iff.mp hpos.trace_nonneg).1 : 0 ≤ 1-q)
  have hsmall : 1-q ≤ t := by
    change 1-t^2 < q at hdec
    nlinarith
  have hx : (g C X).trace.re = 1 := by
    unfold X;rw [← trLeft,stack _ _ _ hd,marginal,hb,Complex.one_re]
  have hy : (g C Y).trace.re = q := by
    unfold Y;rw [← trLeft,mideal]
  have hr : (g C (X-Y)).trace.re ≤ t^2 := by
    unfold X Y;rw [← trLeft,residual _ _ _ hd,heB]
    change 1-t^2 < q at hdec
    linarith
  have h := continuity C X Y t ht hs hx (hy.le.trans hq) hr
  unfold X Y at h
  rw [stack _ _ _ hd,output,ideal,Mix.rawPair _ _ hc.1 hp,Mix.codeEnt,hc.2,Complex.one_re,one_mul] at h
  have he' := Mix.entHi _ hpos
  rw [heB] at he'
  have hb' := Mix.subadd _ _ hp hpos
  rw [add_sub_cancel] at hb'
  have hk : Real.logb 2 (C.dimension:ℝ) ≤ Real.logb 2 (Fintype.card (I × L):ℝ) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast C.positive)
    rw [Fintype.card_prod]
    exact Nat.cast_le.mpr (C.le_ambient.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos))
  have hl : Real.logb 2 (Fintype.card L:ℝ) ≤ Real.logb 2 (Fintype.card (I × L):ℝ) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    rw [Fintype.card_prod]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hn0 : 0 ≤ Real.logb 2 (Fintype.card (I × L):ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := I × L))
  have u := mul_le_mul hsmall hk (Real.logb_nonneg (by norm_num) (by exact_mod_cast C.positive)) ht.le
  have v := mul_le_mul hsmall hl (Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := L))) ht.le
  rw [Ops.coherent _ _ hc.1]
  change Real.logb 2 (C.dimension:ℝ)*q + vnEntropy P ≤ _ at h
  change _ ≤ vnEntropy _ - vnEntropy B + _ + _
  simp only [div_eq_mul_inv] at h he' ⊢
  linarith only [u,v,h,hb',he']
end Frames

namespace Frames
open Matrix Recover.RecoveryChain
variable [Nonempty I] [Nonempty J] [Nonempty L]
set_option maxHeartbeats 1200000
lemma normalized (A : L → Matrix J I ℂ) (ha : IsKrausFamily A)
    (n : ℕ) (C : CodeProjection (Fin (n+1) → I)) (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/4)
    (hf : 1-t^2 < recoveredEntanglementFidelity (Pair.channel A (n+1)) (codeDensity C)) :
    Real.logb 2 (C.dimension:ℝ)/((n:ℝ)+1) ≤ blockCoherentMaximumRate (krausApply A) n +
      (2 + 2/Real.log 2)/((n:ℝ)+1) + 5*t*Real.logb 2 (Fintype.card (I × L):ℝ) := by
  have he := allWords A (n+1)
  unfold Pair.channel at hf
  rw [he] at hf
  have h := finite C _ (Ach.tensorTp A ha _) t ht hs hf
  rw [← he,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    ← mul_pow,Nat.cast_pow,Real.logb_pow,Nat.cast_add,Nat.cast_one] at h
  have hx : coherentInformation (Pair.channel A (n+1)) (codeDensity C) ≤
      singleUseInformation (Pair.channel A (n+1)) :=
    le_csSup (show BddAbove (Pair.valsI A (n+1)) from ⟨_,Pair.boundI A ha _ (Nat.succ_pos n)⟩)
      ⟨codeDensity C,⟨(Recover.Direct.props C).1,Types.traceCode _⟩,rfl⟩
  unfold Pair.channel at hx
  rw [blockCoherentMaximumRate,Fintype.card_prod,← add_div,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [h,hx]

lemma converse (A : L → Matrix J I ℂ) (ha : IsKrausFamily A) :
    limsupCodeCapacity (krausApply A) ≤ regularizedInformation (krausApply A) := by
  refine csSup_le ⟨_,Ach.zeroRate A ha⟩ ?_
  rintro R ⟨C,hr,hf⟩
  let d := Real.logb 2 (Fintype.card (I × L):ℝ)
  have hbound (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/4) :
      R ≤ regularizedInformation (krausApply A) + 5*t*d := by
    have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hv := (((Pair.limit A ha).1.add (tendsto_const_nhds.div_atTop hu
      (a := (2 + 2/Real.log 2)))).add_const (5*t*d))
    rw [add_zero] at hv
    by_contra! h
    obtain ⟨s,hl,hu'⟩ := exists_between h
    refine (not_le_of_gt hu') (hr.trans (limsup_le_of_le ?_ ?_))
    · refine isCoboundedUnder_le_of_eventually_le _ (x := (0:ℝ)) ?_
      exact Eventually.of_forall fun n => div_nonneg
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (C n).positive)) (by positivity)
    · filter_upwards [hf.eventually (lt_mem_nhds (show 1-t^2 < 1 by nlinarith)),
        hv.eventually (gt_mem_nhds hl)] with n hn hm
      exact (normalized A ha n (C n) t ht hs hn).trans (le_of_lt hm)
  have h0 : Tendsto (fun t : ℝ => regularizedInformation (krausApply A) + 5*t*d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (regularizedInformation (krausApply A))) := by
    have h : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((h.const_mul (5:ℝ)).mul_const d).const_add (regularizedInformation (krausApply A)))
  refine ge_of_tendsto h0 ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with t ht hs
  exact hbound t ht (le_of_lt hs)
end Frames


theorem solution [Nonempty I] [Nonempty J] (N : Superop I J) (hN : IsChannel N) :
    Tendsto (blockCoherentMaximumRate N) atTop (nhds (regularizedInformation N)) ∧
    limsupCodeCapacity N = regularizedInformation N := by
  obtain ⟨l,A,ha,h⟩ := hN
  rw [show N = krausApply A from funext h]
  haveI : Nonempty (Fin l) := by
    by_contra! he
    have hz : (0:Matrix I I ℂ) = 1 := by
      simpa [IsKrausFamily] using ha
    exact zero_ne_one hz
  obtain ⟨hl,hd⟩ := Pair.limit A ha
  exact ⟨hl,le_antisymm (Frames.converse A ha) hd⟩

end
