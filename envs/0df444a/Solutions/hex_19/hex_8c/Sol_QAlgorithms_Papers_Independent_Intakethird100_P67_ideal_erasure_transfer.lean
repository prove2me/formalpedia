-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.ideal_erasure_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:08:24.167946+00:00
-- url     : https://prove2.me/submissions/22c2f37b-4485-4168-bc82-23852f330ad9

import Theorems.hex_d1.hex_09.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_lemmaB_1
import Theorems.hex_c8.hex_4d.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_lemmaB_3
import Theorems.hex_aa.hex_e8.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_lemmaB_4
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "op" => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I))
open scoped ComplexOrder
private lemma iso_norm (R : Matrix I I ℂ) (hr : Rᴴ * R = 1) (x : EuclideanSpace ℂ I) :
    ‖op R x‖ = ‖x‖ := by
  have h := ContinuousLinearMap.adjoint_inner_left (op R) x (op R x)
  change ⟪(star (op R) * op R) x, x⟫_ℂ = _ at h
  rw [← map_star, ← map_mul, star_eq_conjTranspose, hr, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h.symm)

omit [DecidableEq I] in
private lemma pure_sq (v : EuclideanSpace ℂ I) (hv : IsState v) :
    pureDensity v * pureDensity v = pureDensity v := by
  have h : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  change vecMulVec v.ofLp (star v.ofLp) * vecMulVec v.ofLp (star v.ofLp) = _
  rw [vecMulVec_mul_vecMulVec, h, one_smul]
  rfl

private lemma prob (a : K) (hk : 2 ≤ Fintype.card K) :
    (∀ k, 0 ≤ nonanchorProbability a k) ∧
    (∑ k, nonanchorProbability a k = 1) ∧
    (∀ k, k ≠ a → 0 < nonanchorProbability a k) := by
  have hn : 0 < Fintype.card K - 1 := by omega
  refine ⟨fun k => by unfold nonanchorProbability; split <;> positivity, ?_, ?_⟩
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [nonanchorProbability, if_true, add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => ((↑(Fintype.card K - 1) : ℝ)⁻¹))
      (fun i hi => if_neg (Finset.mem_erase.mp hi).1), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, mul_inv_cancel₀ (by positivity)]
  intro k h
  rw [nonanchorProbability, if_neg h]
  positivity

private lemma refl_info (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (sampleReflection v)ᴴ = sampleReflection v ∧ sampleReflection v * sampleReflection v = 1 := by
  have hh : (pureDensity v)ᴴ = pureDensity v := (pureDensity_posSemidef _).isHermitian
  unfold sampleReflection
  constructor
  · simp [hh,two_mul]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pure_sq v hv]
    abel
omit [DecidableEq I] in
private lemma pure_tr (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (pureDensity v).trace = 1 := by
  change v.ofLp ⬝ᵥ star v.ofLp = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp [show ‖v‖ = 1 from hv]


open QAlgorithms.Papers.Independent.Claimed50.P12
open scoped MatrixOrder
variable {J : Type*} [Fintype J] [DecidableEq J]


-- The identity unitary gives a lower bound in the purification overlap formula.
private lemma entry_le (U : Matrix.unitaryGroup J ℂ) (i j : J) :
    ‖(U : Matrix J J ℂ) i j‖ ≤ 1 := by
  let V := (U : Matrix J J ℂ)
  have h : Vᴴ * V = 1 := U.property.1
  have e := congrArg (fun M => M j j) h
  have ht : ∑ k, ‖V k j‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self] using e
  have hl := (Finset.single_le_sum (f := fun k => ‖V k j‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans ht.le
  change ‖V i j‖ ≤ 1
  nlinarith

private lemma overlap [Nonempty I] [Nonempty J] (X Y : Matrix I I ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (v w : I × J → ℂ)
    (hv : UnnormalizedPurifies v X) (hw : UnnormalizedPurifies w Y) :
    (∑ x, conj (v x) * w x).re ≤ rootFidelity X Y := by
  rw [lemmaB_3 X Y hx hy v w hv hw]
  apply le_trans (Complex.re_le_norm _)
  apply le_csSup
  · refine ⟨∑ x : I × J, ‖v x‖ * ∑ r, ‖w (x.1,r)‖, ?_⟩
    rintro _ ⟨U,rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, Complex.norm_conj]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_le U _ _)
  · refine ⟨1, ?_⟩
    simp [Matrix.one_apply]


-- The two row blocks of a positive square root give purifications with a common environment.
private lemma block_bound [Nonempty I] (X Y Z : Matrix I I ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hb : (fromBlocks X Z Zᴴ Y).PosSemidef) :
    Z.trace.re ≤ rootFidelity Y X := by
  let M := fromBlocks X Z Zᴴ Y
  let S := CFC.sqrt M
  have hs : S * Sᴴ = M := by
    have hh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    rw [hh]; exact CFC.sqrt_mul_sqrt_self M hb.nonneg
  let v := fun x : I × (I ⊕ I) => S (.inl x.1) x.2
  let w := fun x : I × (I ⊕ I) => S (.inr x.1) x.2
  have hv : UnnormalizedPurifies v X := by
    ext i j
    exact congrArg (fun N => N (.inl i) (.inl j)) hs
  have hw : UnnormalizedPurifies w Y := by
    ext i j
    exact congrArg (fun N => N (.inr i) (.inr j)) hs
  have he : Z.trace = ∑ x, conj (w x) * v x := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have e := congrArg (fun N => N (.inl i) (.inr i)) hs.symm
    simpa [M, Matrix.mul_apply, w, v, mul_comm] using e
  rw [he]
  exact overlap Y X hy hx w v hw hv

-- Unitarity of the elementary gates and the ordered history.
private lemma ctrU (R : Matrix I I ℂ) (h : Rᴴ * R = 1) :
    systemControlled R ∈ unitary (Matrix (I × Bool) (I × Bool) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨i,b⟩ ⟨j,c⟩
  have he := congrArg (fun M => M i j) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he
  cases b <;> cases c <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,
    systemControlled,controlled,Matrix.one_apply] <;> first | exact he | simp [eq_comm]

private lemma hadU : QAlgorithms.hadamard ∈ unitary (Matrix Bool Bool ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  cases i <;> cases j <;> simp [QAlgorithms.hadamard,Matrix.mul_apply,
    neg_mul,mul_neg,h]
  ring

omit [Fintype K] [DecidableEq K] in
private lemma gateU (phi : K → EuclideanSpace ℂ I) (hv : ∀ k, IsState (phi k)) (a k : K) :
    erasureGate phi a k ∈ unitary (Matrix (I × Bool) (I × Bool) ℂ) := by
  have hu (l : K) := ctrU (sampleReflection (phi l)) (by
    obtain ⟨h,h'⟩ := refl_info _ (hv l)
    rw [h,h'])
  exact (unitary _).mul_mem ((unitary _).mul_mem (hu k)
    (Matrix.kronecker_mem_unitary (one_mem (unitary (Matrix I I ℂ))) hadU)) (hu a)

private lemma wireU {T : ℕ} (V : Matrix (I × Bool) (I × Bool) ℂ)
    (hv : V ∈ unitary _) (j : Fin T) : onAncilla V j ∈ unitary _ := by
  let B := {l : Fin T // l ≠ j} → Bool
  let e : I × Qubits T ≃ (I × Bool) × B :=
    (Equiv.prodCongr (Equiv.refl I) (Equiv.piSplitAt j (fun _ => Bool))).trans
      (Equiv.prodAssoc I Bool B).symm
  have he : onAncilla V j = (V ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e := by
    ext ⟨i,x⟩ ⟨k,y⟩
    change (if ∀ l, l ≠ j → x l = y l then V (i,x j) (k,y j) else 0) =
      V (i,x j) (k,y j) * (1 : Matrix B B ℂ) (fun l => x l.val) (fun l => y l.val)
    simp [Matrix.one_apply, funext_iff, Subtype.forall]
  have hu := Matrix.kronecker_mem_unitary hv (one_mem (unitary (Matrix B B ℂ)))
  rw [he, Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_submatrix,
    submatrix_mul_equiv, show (V ⊗ₖ (1 : Matrix B B ℂ))ᴴ * _ = 1 from hu.1]
  exact submatrix_one_equiv e

omit [Fintype K] [DecidableEq K] in
private lemma histU {T : ℕ} (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (hw : ∀ k, W k ∈ unitary _) (h : Fin T → K) : historyUnitary W h ∈ unitary _ := by
  have aux (L : List (Matrix (I × Qubits T) (I × Qubits T) ℂ)) (hl : ∀ g ∈ L, g ∈ unitary _)
      (X : Matrix (I × Qubits T) (I × Qubits T) ℂ) (hx : X ∈ unitary _) :
      L.foldl (fun V G => G * V) X ∈ unitary _ := by
    induction L generalizing X with
    | nil => exact hx
    | cons g L ih => exact ih (fun v hv => hl v (by simp [hv])) _ ((unitary _).mul_mem (hl g (by simp)) hx)
  unfold historyUnitary
  apply aux _ _ _ (one_mem _)
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact wireU _ (hw _) _

omit [DecidableEq I] in
private lemma partialR {J : Type*} [Fintype J] (M : Matrix (I × J) (I × J) ℂ)
    (h : M.PosSemidef) :
    (traceRight M).PosSemidef ∧ (traceRight M).trace = M.trace := by
  have e : traceRight M = ∑ j : J, M.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext a b
    simp [traceRight,Matrix.sum_apply]
  constructor
  · rw [e]
    exact posSemidef_sum _ (fun j _ => h.submatrix _)
  simp [traceRight,Matrix.trace,Fintype.sum_prod_type]

omit [DecidableEq I] in
private lemma partialL {J : Type*} [Fintype J] (M : Matrix (I × J) (I × J) ℂ)
    (h : M.PosSemidef) :
    (traceLeft M).PosSemidef ∧ (traceLeft M).trace = M.trace := by
  have e : traceLeft M = ∑ i : I, M.submatrix (fun j => (i,j)) (fun j => (i,j)) := by
    ext a b
    simp [traceLeft,Matrix.sum_apply]
  constructor
  · rw [e]
    exact posSemidef_sum _ (fun i _ => h.submatrix _)
  simp [traceLeft,Matrix.trace,Fintype.sum_prod_type]; exact Finset.sum_comm

private lemma conj_trace (V X : Matrix I I ℂ) (hv : V ∈ unitary _) :
    (densityConjugation V X).trace = X.trace := by
  rw [densityConjugation,trace_mul_cycle, show Vᴴ * V = 1 from hv.1,one_mul]

private lemma minus_trace (T : ℕ) : (pureDensity (minusRegister T)).trace = 1 := by
  let f := fun b : Bool => if b then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : (∑ b, f b * conj (f b)) = 1 := by
    simp [f,h]
    ring
  change (∑ z : Fin T → Bool, (∏ j, f (z j)) * conj (∏ j, f (z j))) = 1
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin T) b => f b * conj (f b))]
  simp only [hu, Finset.prod_const_one]

omit [DecidableEq K] in
private lemma weights (p : K → ℝ) (hp : ∑ k, p k = 1) (T : ℕ) :
    ∑ h : Fin T → K, historyWeight p h = 1 := by
  unfold historyWeight
  rw [← Fintype.prod_sum (fun (_ : Fin T) k => p k)]
  simp [hp]



-- Summing the two complementary measurement outcomes preserves trace through reset.
private lemma reset_pair {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix (I × J) (I × J) ℂ) (hx : IsDensityMatrix X)
    (V : Matrix (I × J) (I × J) ℂ) (hv : V ∈ unitary _)
    (v w : EuclideanSpace ℂ I) (h : IsState v) (hw : IsState w) :
    let f := fun P : Matrix I I ℂ => densityConjugation V
      (pureDensity w ⊗ₖ traceLeft (densityConjugation (P ⊗ₖ (1 : Matrix J J ℂ)) X))
    IsDensityMatrix (f (pureDensity v) + f (1 - pureDensity v)) := by
  intro f
  have he (P : Matrix I I ℂ) (hp : Pᴴ = P) (hi : P * P = P) :
      (f P).PosSemidef ∧ (f P).trace = ((P ⊗ₖ (1 : Matrix J J ℂ)) * X).trace := by
    let B := P ⊗ₖ (1 : Matrix J J ℂ)
    have hb : Bᴴ * B = B := by
      unfold B
      rw [conjTranspose_kronecker,hp,conjTranspose_one,← mul_kronecker_mul,hi,one_mul]
    obtain ⟨h1,h2⟩ := partialL (densityConjugation B X) (hx.1.mul_mul_conjTranspose_same B)
    constructor
    · exact ((pureDensity_posSemidef w).kronecker h1).mul_mul_conjTranspose_same V
    unfold f
    rw [conj_trace V _ hv,trace_kronecker,pure_tr _ hw,one_mul,h2,densityConjugation,trace_mul_cycle,hb]
  have hh : (pureDensity v)ᴴ = pureDensity v := (pureDensity_posSemidef _).isHermitian
  have hi := pure_sq v h
  obtain ⟨h1,h2⟩ := he _ hh hi
  obtain ⟨h3,h4⟩ := he (1 - pureDensity v) (by rw [conjTranspose_sub,conjTranspose_one,hh])
    (by rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero])
  refine ⟨h1.add h3, ?_⟩
  rw [trace_add,h2,h4,← trace_add,← add_mul,← add_kronecker,add_sub_cancel,
    one_kronecker_one,one_mul,hx.2]

omit [DecidableEq K] in
private lemma out_density (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (hw : ∀ k, W k ∈ unitary _) (p : K → ℝ) (hp : Learning.IsDistribution p)
    (v : EuclideanSpace ℂ I) (hv : IsState v) (U : Matrix I I ℂ) (hu : U ∈ unitary _)
    (rho : Matrix I I ℂ) (hr : IsDensityMatrix rho) (T : ℕ) :
    IsDensityMatrix (jointEmulator p W (transportedGate U W) v (act U v) T rho) := by
  have ha : IsState (act U v) := (iso_norm U hu.1 v).trans hv
  have ht (k : K) : transportedGate U W k ∈ unitary _ := by
    have h := Matrix.kronecker_mem_unitary hu (one_mem (unitary (Matrix Bool Bool ℂ)))
    exact (unitary _).mul_mem ((unitary _).mul_mem h (hw k)) (Unitary.star_mem h)
  let Y := fun (h : Fin T → K) b => jointBranchHistory W (transportedGate U W) v (act U v) h b rho
  have hy (h : Fin T → K) : IsDensityMatrix (Y h false + Y h true) := by
    let V := historyUnitary W h
    let X := densityConjugation V (rho ⊗ₖ pureDensity (minusRegister T))
    have hx : IsDensityMatrix X := by
      refine ⟨(hr.1.kronecker (pureDensity_posSemidef _)).mul_mul_conjTranspose_same V, ?_⟩
      unfold X
      rw [conj_trace _ _ (histU W hw h),trace_kronecker,minus_trace,hr.2,one_mul]
    exact reset_pair X hx _ (Unitary.star_mem (histU _ ht h)) v (act U v) hv ha
  let Z := ∑ h : Fin T → K, (historyWeight p h : ℂ) • (Y h false + Y h true)
  have hz : Z.PosSemidef := by
    apply posSemidef_sum
    intro i _
    rw [Complex.coe_smul]
    exact (hy i).1.smul (Finset.prod_nonneg (fun j _ => hp.1 (i j)))
  have hz' : Z.trace = 1 := by
    unfold Z
    simp only [trace_sum,trace_smul,fun h => (hy h).2,smul_eq_mul,mul_one,← Complex.ofReal_sum,
      weights p hp.2,Complex.ofReal_one]
  have he : jointEmulator p W (transportedGate U W) v (act U v) T rho = Z := by
    unfold Z
    simp only [smul_add,Finset.sum_add_distrib]
    rfl
  rw [he]
  exact ⟨hz,hz'⟩


-- Transport the system unitary through every wire of a fixed history.
omit [DecidableEq I] in
private lemma wire_mul {T : ℕ} (V W : Matrix (I × Bool) (I × Bool) ℂ) (j : Fin T) :
    onAncilla (V * W) j = onAncilla V j * onAncilla W j := by
  let B := {l : Fin T // l ≠ j} → Bool
  let e : I × Qubits T ≃ (I × Bool) × B :=
    (Equiv.prodCongr (Equiv.refl I) (Equiv.piSplitAt j (fun _ => Bool))).trans
      (Equiv.prodAssoc I Bool B).symm
  have he (G : Matrix (I × Bool) (I × Bool) ℂ) :
      onAncilla G j = (G ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e := by
    ext ⟨i,x⟩ ⟨k,y⟩
    change (if ∀ l, l ≠ j → x l = y l then G (i,x j) (k,y j) else 0) =
      G (i,x j) (k,y j) * (1 : Matrix B B ℂ) (fun l => x l.val) (fun l => y l.val)
    simp [Matrix.one_apply, funext_iff, Subtype.forall]
  rw [he,he,he,submatrix_mul_equiv,← mul_kronecker_mul,one_mul]

omit [Fintype I] [DecidableEq I] in
private lemma wire_sys {T : ℕ} (U : Matrix I I ℂ) (j : Fin T) :
    onAncilla (U ⊗ₖ (1 : Matrix Bool Bool ℂ)) j =
      U ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ) := by
  ext ⟨i,x⟩ ⟨k,y⟩
  by_cases h : x = y
  · subst y; simp [onAncilla, kroneckerMap_apply]
  by_cases h' : ∀ l, l ≠ j → x l = y l
  · have hn : x j ≠ y j := fun e => h (funext fun l => by
      by_cases hl : l = j
      · rwa [hl]
      exact h' l hl)
    simp [onAncilla,kroneckerMap_apply,hn,h]
  simp [onAncilla,kroneckerMap_apply,h',h]

omit [Fintype K] [DecidableEq K] in
private lemma covar {T : ℕ} (U : Matrix I I ℂ) (hu : U ∈ unitary _)
    (W : K → Matrix (I × Bool) (I × Bool) ℂ) (h : Fin T → K) :
    let S := U ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)
    historyUnitary (transportedGate U W) h * S = S * historyUnitary W h := by
  intro S
  let f := fun j : Fin T => onAncilla (W (h j)) j
  let g := fun j : Fin T => onAncilla (transportedGate U W (h j)) j
  have he (j : Fin T) : g j * S = S * f j := by
    have hu' : Sᴴ * S = 1 := (Matrix.kronecker_mem_unitary hu (one_mem (unitary _))).1
    have hg : g j = S * f j * Sᴴ := by
      unfold g transportedGate densityConjugation f S
      rw [Matrix.kronecker, wire_mul,wire_mul,conjTranspose_kronecker,conjTranspose_one,
        wire_sys,wire_sys,conjTranspose_kronecker,conjTranspose_one]
    rw [hg, Matrix.mul_assoc _ Sᴴ,hu',mul_one]
  have aux (l : List (Fin T)) (X Y : Matrix (I × Qubits T) (I × Qubits T) ℂ)
      (heq : X * S = S * Y) :
      (l.map g).foldl (fun V G => G * V) X * S = S * (l.map f).foldl (fun V G => G * V) Y := by
    induction l generalizing X Y with
    | nil => exact heq
    | cons j l ih =>
      apply ih
      rw [Matrix.mul_assoc,heq,← Matrix.mul_assoc,he,Matrix.mul_assoc]
  have ht := aux (List.ofFn id) 1 1 (by rw [one_mul,mul_one])
  rw [List.map_ofFn,List.map_ofFn] at ht
  exact ht

variable {J : Type*} [Fintype J] [DecidableEq J]
private def ancCol (v : EuclideanSpace ℂ I) : Matrix (I × J) J ℂ :=
  Matrix.of fun x j => v x.1 * (1 : Matrix J J ℂ) x.2 j

omit [Fintype I] [DecidableEq I] in
private lemma ancCol_eq (v : EuclideanSpace ℂ I) (B : Matrix J J ℂ) :
    ancCol (J := J) v * B * (ancCol (J := J) v)ᴴ = pureDensity v ⊗ₖ B := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [ancCol, Matrix.mul_apply, pureDensity, kroneckerMap_apply, Matrix.one_apply,
    apply_ite (starRingEnd ℂ)]
  ring

omit [DecidableEq I] in
private lemma act_eq (v : EuclideanSpace ℂ I) (U : Matrix I I ℂ) :
    densityConjugation U (pureDensity v) = pureDensity (act U v) := by
  ext i j
  simp [densityConjugation,Matrix.mul_apply,pureDensity,act,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


-- After a rank-one measurement the system factors from the untouched register.
omit [DecidableEq I] in
private lemma reset_eq (v : EuclideanSpace ℂ I) (hv : IsState v) (U : Matrix I I ℂ)
    (X : Matrix (I × J) (I × J) ℂ) :
    let P := pureDensity v ⊗ₖ (1 : Matrix J J ℂ)
    let S := U ⊗ₖ (1 : Matrix J J ℂ)
    pureDensity (act U v) ⊗ₖ traceLeft (densityConjugation P X) =
      densityConjugation (S * P) X := by
  intro P S
  let L : Matrix (I × J) J ℂ := ancCol v
  let Z := Lᴴ * X * L
  have hp : P = L * Lᴴ := by simpa only [Matrix.mul_one] using (ancCol_eq v (1 : Matrix J J ℂ)).symm
  have he : densityConjugation P X = pureDensity v ⊗ₖ Z := by
    rw [densityConjugation,hp,conjTranspose_mul,conjTranspose_conjTranspose,← ancCol_eq]
    unfold Z L
    simp only [Matrix.mul_assoc]
  have ht : traceLeft (pureDensity v ⊗ₖ Z) = Z := by
    ext i j
    change (∑ k, pureDensity v k k * Z i j) = _
    rw [← Finset.sum_mul]
    change (pureDensity v).trace * Z i j = _
    rw [pure_tr _ hv, one_mul]
  have hc : densityConjugation (S * P) X = densityConjugation S (densityConjugation P X) := by
    simp only [densityConjugation,conjTranspose_mul,Matrix.mul_assoc]
  rw [hc,he,ht]
  unfold S densityConjugation
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one, ← act_eq]
  rfl


-- A positive block matrix certifies a lower bound through the trace of its off-diagonal block.
private def linked (X Y : Matrix I I ℂ) (r : ℂ) : Prop :=
  ∃ Z : Matrix I I ℂ, (fromBlocks X Z Zᴴ Y).PosSemidef ∧ Z.trace = r

private lemma pair_link (X F N P : Matrix I I ℂ) (hx : X.PosSemidef) (hf : F.PosSemidef)
    (hn : N ∈ unitary _) (hp : Pᴴ = P) :
    linked (densityConjugation N X) (densityConjugation (N * P) X + F) (P * X).trace := by
  let M := N * P
  refine ⟨N * X * Mᴴ, ?_, ?_⟩
  · have h := hx.mul_mul_conjTranspose_same (Matrix.fromRows N M)
    rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols] at h
    have h' := hf.mul_mul_conjTranspose_same (Matrix.fromRows (0 : Matrix I I ℂ) (1 : Matrix I I ℂ))
    rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols] at h'
    have hh := h.add h'
    simp only [fromBlocks_add,zero_mul,mul_zero,conjTranspose_zero,conjTranspose_one,one_mul,mul_one,
      add_zero] at hh
    rw [conjTranspose_mul (N * X) Mᴴ,conjTranspose_mul N X,conjTranspose_conjTranspose,hx.isHermitian.eq,
      ← Matrix.mul_assoc M]
    exact hh
  unfold M
  rw [trace_mul_cycle,conjTranspose_mul,hp,Matrix.mul_assoc P,show Nᴴ * N = 1 from hn.1,mul_one]

omit [DecidableEq I] in
private lemma average_link {L : Type*} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hs : ∑ l, w l = 1) (X : Matrix I I ℂ) (Y : L → Matrix I I ℂ) (r : L → ℂ)
    (h : ∀ i, linked X (Y i) (r i)) :
    linked X (∑ i, (w i : ℂ) • Y i) (∑ i, (w i : ℂ) * r i) := by
  unfold linked at h
  choose Z hz ht using h
  refine ⟨∑ i, (w i : ℂ) • Z i, ?_, by simp only [trace_sum,trace_smul,smul_eq_mul,ht]⟩
  have hpos := Matrix.posSemidef_sum (x := fun i => w i • fromBlocks X (Z i) (Z i)ᴴ (Y i))
    Finset.univ (fun i _ => (hz i).smul (hw i))
  convert hpos using 1
  ext a b
  cases a <;> cases b <;> simp [Matrix.sum_apply,Complex.coe_smul,← Finset.sum_mul,← Complex.ofReal_sum,hs,
    conjTranspose_sum,conjTranspose_smul]


-- Separate the last ancilla to identify the exact reduced channel by induction.
private def forward {T : ℕ} (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (rho : Matrix I I ℂ) (h : Fin T → K) :=
  densityConjugation (historyUnitary W h) (rho ⊗ₖ pureDensity (minusRegister T))
private def appendBit (T : ℕ) : Qubits T × Bool ≃ Qubits (T+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))
private def joinBit (T : ℕ) : (I × Qubits T) × Bool ≃ I × Qubits (T+1) :=
  (Equiv.prodAssoc I (Qubits T) Bool).trans (Equiv.prodCongr (Equiv.refl I) (appendBit T))

private def extendM {T : ℕ} (M : Matrix (I × Qubits T) (I × Qubits T) ℂ) :=
  (M ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix (joinBit T).symm (joinBit T).symm

omit [DecidableEq I] in
private lemma extend_mul {T : ℕ} (M N : Matrix (I × Qubits T) (I × Qubits T) ℂ) :
    extendM (M*N) = extendM M * extendM N := by
  unfold extendM
  rw [submatrix_mul_equiv, ← mul_kronecker_mul,one_mul]

omit [Fintype I] [DecidableEq I] in
private lemma wire_extend {T : ℕ} (M : Matrix (I × Bool) (I × Bool) ℂ) (j : Fin T) :
    onAncilla M j.castSucc = extendM (onAncilla M j) := by
  ext ⟨i,x⟩ ⟨k,y⟩
  have he : (∀ l, l ≠ j.castSucc → x l = y l) ↔
      (∀ l, l ≠ j → x (Fin.castSucc l) = y (Fin.castSucc l)) ∧ x (Fin.last T) = y (Fin.last T) := by
    constructor
    · intro h
      exact ⟨fun l hl => h _ (by simpa), h _ ((Fin.castSucc_ne_last j).symm)⟩
    rintro ⟨h,e⟩ l hl
    cases l using Fin.lastCases with
    | last => exact e
    | cast l => exact h l (by simpa using hl)
  change (if ∀ l, l ≠ j.castSucc → x l = y l then M (i,x j.castSucc) (k,y j.castSucc) else 0) =
    (if ∀ l, l ≠ j → x l.castSucc = y l.castSucc then M (i,x j.castSucc) (k,y j.castSucc) else 0) *
      (1 : Matrix Bool Bool ℂ) (x (Fin.last T)) (y (Fin.last T))
  simp only [he,Matrix.one_apply]
  split_ifs <;> simp_all

omit [Fintype K] [DecidableEq K] in
private lemma history_snoc {T : ℕ} (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (h : Fin T → K) (k : K) :
    historyUnitary W (Fin.snoc h k) =
      onAncilla (W k) (Fin.last T) * extendM (historyUnitary W h) := by
  let f := fun j : Fin T => onAncilla (W (h j)) j
  have aux (l : List (Matrix (I × Qubits T) (I × Qubits T) ℂ)) (X : Matrix (I × Qubits T) (I × Qubits T) ℂ) :
      (l.map extendM).foldl (fun V G => G * V) (extendM X) =
        extendM (l.foldl (fun V G => G * V) X) := by
    induction l generalizing X with
    | nil => rfl
    | cons g l ih => simp only [List.map_cons,List.foldl_cons,← extend_mul]; exact ih _
  have h1 : extendM (1 : Matrix (I × Qubits T) (I × Qubits T) ℂ) = 1 := by
    unfold extendM
    rw [one_kronecker_one, submatrix_one_equiv]
  have ht := aux (List.ofFn f) 1
  rw [List.map_ofFn,h1] at ht
  unfold historyUnitary
  rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,wire_extend]
  exact congrArg (onAncilla (W k) (Fin.last T) * ·) ht

private lemma minus_snoc {T : ℕ} (x : Qubits T) (b : Bool) :
    minusRegister (T+1) (Fin.snoc x b) = minusRegister T x * minusVector b := by
  simp [minusRegister,minusVector,Fin.prod_univ_castSucc]

omit [Fintype I] [DecidableEq I] in
private lemma initial_snoc (rho : Matrix I I ℂ) (T : ℕ) :
    ((rho ⊗ₖ pureDensity (minusRegister (T+1))).submatrix (joinBit T) (joinBit T)) =
      (rho ⊗ₖ pureDensity (minusRegister T)) ⊗ₖ pureDensity minusVector := by
  ext ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩
  change rho i j * (minusRegister (T+1) (Fin.snoc x b) * conj (minusRegister (T+1) (Fin.snoc y c))) =
    rho i j * (minusRegister T x * conj (minusRegister T y)) * (minusVector b * conj (minusVector c))
  rw [minus_snoc,minus_snoc,map_mul]
  ring

omit [DecidableEq I] in
private lemma before_snoc {T : ℕ} (rho : Matrix I I ℂ) (G : Matrix (I × Qubits T) (I × Qubits T) ℂ) :
    (densityConjugation (extendM G) (rho ⊗ₖ pureDensity (minusRegister (T+1)))).submatrix
      (joinBit T) (joinBit T) =
      densityConjugation G (rho ⊗ₖ pureDensity (minusRegister T)) ⊗ₖ pureDensity minusVector := by
  have he : (extendM G).submatrix (joinBit T) (joinBit T) = G ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
    ext i j
    simp [extendM]
  rw [densityConjugation,← submatrix_mul_equiv _ _ _ (joinBit T),
    ← submatrix_mul_equiv _ _ _ (joinBit T), ← conjTranspose_submatrix, he,initial_snoc,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
  rfl

private def lastBit (T : ℕ) : (I × Bool) × Qubits T ≃ I × Qubits (T+1) :=
  (Equiv.prodAssoc I Bool (Qubits T)).trans
    (Equiv.prodCongr (Equiv.refl I) (Fin.snocEquiv (fun _ => Bool)))

omit [Fintype I] [DecidableEq I] in
private lemma last_wire {T : ℕ} (G : Matrix (I × Bool) (I × Bool) ℂ) :
    (onAncilla G (Fin.last T)).submatrix (lastBit T) (lastBit T) =
      G ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ) := by
  ext ⟨⟨i,b⟩,x⟩ ⟨⟨k,c⟩,y⟩
  have he : (∀ l, l ≠ Fin.last T → Fin.snoc (α := fun _ : Fin (T+1) => Bool) x b l = Fin.snoc (α := fun _ : Fin (T+1) => Bool) y c l) ↔ x = y := by
    constructor
    · intro h; funext l; simpa using h l.castSucc (Fin.castSucc_ne_last l)
    rintro rfl l hl
    cases l using Fin.lastCases <;> simp_all
  change (if ∀ l, l ≠ Fin.last T → Fin.snoc (α := fun _ : Fin (T+1) => Bool) x b l = Fin.snoc (α := fun _ : Fin (T+1) => Bool) y c l then
    G (i,Fin.snoc (α := fun _ : Fin (T+1) => Bool) x b (Fin.last T)) (k,Fin.snoc (α := fun _ : Fin (T+1) => Bool) y c (Fin.last T)) else 0) =
    G (i,b) (k,c) * (1 : Matrix (Qubits T) (Qubits T) ℂ) x y
  simp [he,Matrix.one_apply]

omit [DecidableEq I] in
private lemma trace_move {J : Type*} [Fintype J] [DecidableEq J]
    (G : Matrix I I ℂ) (M : Matrix (I × J) (I × J) ℂ) :
    traceRight (densityConjugation (G ⊗ₖ (1 : Matrix J J ℂ)) M) =
      densityConjugation G (traceRight M) := by
  ext i k
  simp [traceRight,densityConjugation,conjTranspose_kronecker,Matrix.mul_apply,
    Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

omit [Fintype K] [DecidableEq K] in
private lemma marginal_snoc {T : ℕ} (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (rho : Matrix I I ℂ) (h : Fin T → K) (k : K) :
    traceRight (forward W rho (Fin.snoc h k)) =
      traceRight (densityConjugation (W k) (traceRight (forward W rho h) ⊗ₖ pureDensity minusVector)) := by
  let e := lastBit (I := I) T
  let G := historyUnitary W h
  let X := densityConjugation (extendM G) (rho ⊗ₖ pureDensity (minusRegister (T+1)))
  have hr : traceRight (X.submatrix e e) = traceRight (forward W rho h) ⊗ₖ pureDensity minusVector := by
    ext ⟨i,b⟩ ⟨j,c⟩
    change (∑ z, X (e ((i,b),z)) (e ((j,c),z))) = (∑ z, forward W rho h (i,z) (j,z)) * _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ =>
      congrArg (fun M => M ((i,z),b) ((j,z),c)) (before_snoc rho G)
  have red (M : Matrix (I × Qubits (T+1)) (I × Qubits (T+1)) ℂ) :
      traceRight M = traceRight (traceRight (M.submatrix e e)) := by
    ext i j
    exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (T+1) => Bool))
      (fun x => M (e ((i,x.1),x.2)) (e ((j,x.1),x.2))) (fun x => M (i,x) (j,x))
      (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)
  let V := onAncilla (W k) (Fin.last T)
  have h1 : forward W rho (Fin.snoc h k) = densityConjugation V X := by
    unfold forward
    rw [history_snoc]
    simp only [V,X,G,densityConjugation,conjTranspose_mul,Matrix.mul_assoc]
  rw [h1,red,densityConjugation,← submatrix_mul_equiv _ _ _ e,
    ← submatrix_mul_equiv _ _ _ e,← conjTranspose_submatrix,show V.submatrix e e = _ from last_wire (T:=T) (W k)]
  rw [← hr, ← trace_move]
  rfl

private lemma channel_sum {L : Type*} [Fintype L] (w : L → ℂ) (X : L → Matrix I I ℂ)
    (G : Matrix (I × Bool) (I × Bool) ℂ) :
    traceRight (densityConjugation G ((∑ i, w i • X i) ⊗ₖ pureDensity minusVector)) =
    ∑ i, w i • traceRight (densityConjugation G (X i ⊗ₖ pureDensity minusVector)) := by
  have e : (∑ i, w i • X i) ⊗ₖ pureDensity minusVector =
      ∑ i, w i • (X i ⊗ₖ pureDensity minusVector) := by
    ext a b
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, mul_assoc]
  rw [e,densityConjugation,Matrix.mul_sum,Matrix.sum_mul]
  ext i j
  simp only [traceRight,Matrix.of_apply, Matrix.sum_apply, mul_smul_comm,smul_mul_assoc,
    Matrix.smul_apply,Finset.smul_sum,densityConjugation]
  exact Finset.sum_comm


-- Group histories by their final label and use independence of the weights.
omit [DecidableEq K] in
private lemma iid (p : K → ℝ) (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (rho : Matrix I I ℂ) (T : ℕ) :
    (coherentErasureChannel p W)^[T] rho =
      ∑ h : Fin T → K, (historyWeight p h : ℂ) • traceRight (forward W rho h) := by
  induction T with
  | zero =>
    ext i j
    simp [historyWeight,forward,historyUnitary,densityConjugation,traceRight,
      pureDensity,minusRegister,kroneckerMap_apply, Qubits]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t+1) => K)),
      Fintype.sum_prod_type]
    unfold coherentErasureChannel
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.kronecker,channel_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro h _
    change _ = (historyWeight p (Fin.snoc h k) : ℂ) • traceRight (forward W rho (Fin.snoc h k))
    rw [marginal_snoc,smul_smul]
    congr 1
    simp [historyWeight,Fin.prod_univ_castSucc,mul_comm]

omit [DecidableEq K] in
private lemma pe_avg (p : K → ℝ) (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (v : EuclideanSpace ℂ I) (rho : Matrix I I ℂ) (T : ℕ) :
    eraseProbability p W v T rho =
      (∑ h : Fin T → K, (historyWeight p h : ℂ) *
        ((pureDensity v ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)) * forward W rho h).trace).re := by
  rw [eraseProbability,effectProb,iid,Matrix.mul_sum,trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_smul_comm,trace_smul,smul_eq_mul]
  congr 1
  simp [Matrix.trace,Matrix.mul_apply,traceRight,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm


-- Use the same forward state for the ideal path and the successful measurement path.
omit [Fintype K] [DecidableEq K] in
private lemma per_history {T : ℕ} (W : K → Matrix (I × Bool) (I × Bool) ℂ)
    (hw : ∀ k, W k ∈ unitary _) (v : EuclideanSpace ℂ I) (hv : IsState v)
    (U : Matrix I I ℂ) (hu : U ∈ unitary _) (rho : Matrix I I ℂ) (hr : IsDensityMatrix rho)
    (h : Fin T → K) :
    let Y := jointBranchHistory W (transportedGate U W) v (act U v) h
    linked (densityConjugation U rho ⊗ₖ pureDensity (minusRegister T))
      (Y false rho + Y true rho)
      (((pureDensity v ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)) * forward W rho h).trace) := by
  intro Y
  let G := historyUnitary W h
  let H := historyUnitary (transportedGate U W) h
  let S := U ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)
  let P := pureDensity v ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)
  let N := Hᴴ * S
  let X := forward W rho h
  have ht (k : K) : transportedGate U W k ∈ unitary _ := by
    have h0 := Matrix.kronecker_mem_unitary hu (one_mem (unitary (Matrix Bool Bool ℂ)))
    exact (unitary _).mul_mem ((unitary _).mul_mem h0 (hw k)) (Unitary.star_mem h0)
  have hH : H ∈ unitary _ := histU _ ht h
  have hN : N ∈ unitary _ := (unitary _).mul_mem (Unitary.star_mem hH)
    (Matrix.kronecker_mem_unitary hu (one_mem _))
  have hNG : N * G = S := by
    have hc : H * S = S * G := covar U hu W h
    unfold N
    rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,show Hᴴ * H = 1 from hH.1,one_mul]
  have hcomp (A B Z : Matrix (I × Qubits T) (I × Qubits T) ℂ) :
      densityConjugation A (densityConjugation B Z) = densityConjugation (A*B) Z := by
    simp only [densityConjugation,conjTranspose_mul,Matrix.mul_assoc]
  have hid : densityConjugation N X = densityConjugation U rho ⊗ₖ pureDensity (minusRegister T) := by
    unfold X forward
    rw [hcomp,hNG]
    unfold S densityConjugation
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  have hgood : Y false rho = densityConjugation (N * P) X := by
    change densityConjugation Hᴴ (pureDensity (act U v) ⊗ₖ traceLeft (densityConjugation P X)) = _
    rw [reset_eq v hv U X,hcomp,← Matrix.mul_assoc]
  have hx : X.PosSemidef :=
    (hr.1.kronecker (pureDensity_posSemidef _)).mul_mul_conjTranspose_same G
  have hbad : (Y true rho).PosSemidef := by
    let B := (1 - pureDensity v) ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)
    have hm := (partialL (densityConjugation B X) (hx.mul_mul_conjTranspose_same B)).1
    exact ((pureDensity_posSemidef (act U v)).kronecker hm).mul_mul_conjTranspose_same Hᴴ
  have hp : Pᴴ = P := by
    unfold P
    rw [conjTranspose_kronecker,conjTranspose_one,(pureDensity_posSemidef v).isHermitian.eq]
  rw [← hid,hgood]
  exact pair_link X _ N P hx hbad hN hp

open scoped MatrixOrder NNReal

-- Zero trace distance forces equality even without a normalization assumption.
private lemma sep (X Y : Matrix I I ℂ) (h : traceDistance X Y ≤ 0) : X = Y := by
  let A := (X-Y)ᴴ * (X-Y)
  have ha : 0 ≤ A := (posSemidef_conjTranspose_mul_self _).nonneg
  have eq : cfc Real.sqrt A = CFC.sqrt A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt A ha]
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  have hs := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  change (2:ℝ)⁻¹ * (cfc Real.sqrt A).trace.re ≤ 0 at h
  rw [eq] at h
  obtain ⟨hr,hi⟩ := RCLike.nonneg_iff.mp hs.trace_nonneg
  have hz : (CFC.sqrt A).trace = 0 := by
    apply Complex.ext
    · change 0 ≤ (CFC.sqrt A).trace.re at hr
      simp only [Complex.zero_re]; linarith
    · exact hi
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp
    ((CFC.sqrt_eq_zero_iff A ha).mp (hs.trace_eq_zero_iff.mp hz)))

private lemma accuracy (X Y : Matrix I I ℂ) (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y)
    (p : ℝ) (hf : p ≤ rootFidelity X Y) :
    traceDistance X Y ≤ Real.sqrt (2*(1-p)) ∧ (1 ≤ p → X = Y) := by
  have : Nonempty I := by
    by_contra! h
    have ht := hx.2
    simp [Matrix.trace] at ht
  have hb := QAlgorithms.Papers.Independent.Claimed50.P12.lemmaB_1 X Y hx.1 hy.1
    (by rw [hx.2,hy.2])
  unfold QAlgorithms.Papers.Independent.Claimed50.P12.generalizedTraceDistance at hb
  rw [hx.2,Complex.one_re] at hb
  have ht : traceDistance X Y ≤ Real.sqrt (2*(1-p)) := by
    refine le_trans (le_add_of_nonneg_right (by positivity)) (hb.trans (Real.sqrt_le_sqrt ?_))
    nlinarith [sq_nonneg (rootFidelity X Y - 1)]
  refine ⟨ht,fun hp => sep X Y (ht.trans ?_)⟩
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
theorem solution {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (phi : K → EuclideanSpace ℂ I) (a : K)
    (hK : 2 ≤ Fintype.card K) (hphi : ∀ k, IsState (phi k)) :
    ∀ (U : Matrix.unitaryGroup I ℂ) (rho : Matrix I I ℂ), IsDensityMatrix rho → ∀ T : ℕ,
      let pe := eraseProbability (nonanchorProbability a) (erasureGate phi a) (phi a) T rho
      let out := emulate phi a (U : Matrix I I ℂ) T rho
      let target := densityConjugation (U : Matrix I I ℂ) rho
      pe ≤ rootFidelity out target ∧
      traceDistance out target ≤ Real.sqrt (2 * (1 - pe)) ∧
      (1 ≤ pe → out = target) := by
  intro U rho hr T pe out target
  have : Nonempty I := by
    by_contra! h
    have ht := hr.2
    simp [Matrix.trace] at ht
  let W := erasureGate phi a
  let p := nonanchorProbability a
  let v := phi a
  let u := (U : Matrix I I ℂ)
  let V := transportedGate u W
  let joint := jointEmulator p W V v (act u v) T rho
  let ideal := target ⊗ₖ pureDensity (minusRegister T)
  let Y := fun (h : Fin T → K) b => jointBranchHistory W V v (act u v) h b rho
  have hw : ∀ k, W k ∈ unitary _ := gateU phi hphi a
  obtain ⟨hn,hs,_⟩ := prob a hK
  have hp : Learning.IsDistribution p := ⟨hn,hs⟩
  have hj : IsDensityMatrix joint := out_density _ hw _ hp _ (hphi a) _ U.property rho hr T
  have hx : IsDensityMatrix out := ⟨(partialR _ hj.1).1, (partialR _ hj.1).2.trans hj.2⟩
  have hy : IsDensityMatrix target := ⟨hr.1.mul_mul_conjTranspose_same _,
    (conj_trace _ _ U.property).trans hr.2⟩
  have hi : ideal.PosSemidef := hy.1.kronecker (pureDensity_posSemidef _)
  have hred : traceRight ideal = target := by
    ext i j
    change (∑ z, target i j * pureDensity (minusRegister T) z z) = _
    rw [← Finset.mul_sum]
    change target i j * (pureDensity (minusRegister T)).trace = _
    rw [minus_trace,mul_one]
  have hsum := average_link (L := Fin T → K) (historyWeight p)
    (fun h => Finset.prod_nonneg (fun i _ => hp.1 (h i))) (weights p hp.2 T)
    ideal (fun h => Y h false + Y h true) _ (per_history W hw v (hphi a) u U.property rho hr)
  have he : (∑ h : Fin T → K, (historyWeight p h : ℂ) • (Y h false + Y h true)) = joint := by
    simp only [smul_add, Finset.sum_add_distrib]
    rfl
  rw [he] at hsum
  obtain ⟨Z,hZ,ht⟩ := hsum
  have hb := block_bound ideal joint Z hi hj.1 hZ
  rw [ht,← pe_avg] at hb
  have hm := lemmaB_4 joint ideal hj.1 hi
  rw [hred] at hm
  have hf : pe ≤ rootFidelity out target := hb.trans hm
  exact ⟨hf,accuracy out target hx hy pe hf⟩
