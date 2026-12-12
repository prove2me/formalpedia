-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.unusual_probability
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:52:17.82449+00:00
-- url     : https://prove2.me/submissions/aa04654c-5852-425c-97b3-6265aea679af

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

noncomputable section
open scoped Matrix BigOperators
open QAlgorithms QAlgorithms.Schur QAlgorithms.Papers.Independent.Extend50.P34

namespace UnusualProof

private abbrev Word (r n : ℕ) := Fin n → Fin r
private abbrev Op (r n : ℕ) := Matrix (Word r n) (Word r n) ℂ

private def phase {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p : Equiv.Perm α) : ℂ :=
  if skew then (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ) else 1

private theorem phase_mul {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p q : Equiv.Perm α) : phase skew (p * q) = phase skew p * phase skew q := by
  cases skew <;> simp [phase, Equiv.Perm.sign_mul]

private theorem phase_square {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p : Equiv.Perm α) : phase skew p * phase skew p = 1 := by
  cases skew with
  | false => simp [phase]
  | true =>
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [phase, h]

private theorem phase_re_le_one {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p : Equiv.Perm α) : (phase skew p).re ≤ 1 := by
  cases skew with
  | false => simp [phase]
  | true =>
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> norm_num [phase, h]

private theorem phase_extend {n : ℕ} (s : Finset (Fin n))
    (skew : Bool) (p : Equiv.Perm s) :
    phase skew (Equiv.Perm.ofSubtype p : Equiv.Perm (Fin n)) = phase skew p := by
  cases skew <;> simp [phase, Equiv.Perm.sign_ofSubtype]

private theorem tp_mul {r n : ℕ} (p q : Equiv.Perm (Fin n)) :
    tensorPermutation r n (p * q) = tensorPermutation r n p * tensorPermutation r n q := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private def localSum {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) : Op r n :=
  ∑ p : Equiv.Perm s, phase skew p • tensorPermutation r n (Equiv.Perm.ofSubtype p)

private theorem localSum_mul {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) (p : Equiv.Perm s) :
    localSum (r := r) skew s * tensorPermutation r n (Equiv.Perm.ofSubtype p) =
      phase skew p • localSum skew s := by
  unfold localSum
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun q => ?_
  change phase skew q • tensorPermutation r n (Equiv.Perm.ofSubtype q) * _ =
    phase skew p • (phase skew (q * p) • tensorPermutation r n (Equiv.Perm.ofSubtype (q * p)))
  simp only [smul_mul_assoc, ← tp_mul, ← map_mul, phase_mul, smul_smul]
  congr 1
  linear_combination -(phase skew q) * phase_square skew p

private def localProjection {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) : Op r n :=
  ((s.card.factorial : ℂ)⁻¹) • localSum skew s

private theorem localProjection_idem {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) :
    localProjection (r := r) skew s * localProjection skew s = localProjection skew s := by
  have hf : (s.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : localSum (r := r) skew s * localSum skew s = (s.card.factorial : ℂ) • localSum skew s := by
    conv_lhs => arg 2; unfold localSum
    simp only [Finset.mul_sum, Matrix.mul_smul, localSum_mul, smul_smul, phase_square, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, Nat.cast_smul_eq_nsmul]
  simp only [localProjection, smul_mul_smul_comm, hq, smul_smul]
  congr 1
  field_simp

private theorem trace_idem {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A * A = A) : A.trace = (Module.finrank ℂ (LinearMap.range A.mulVecLin) : ℂ) := by
  have hP : LinearMap.IsProj (LinearMap.range A.mulVecLin) A.mulVecLin := by
    refine ⟨LinearMap.mem_range_self _, ?_⟩
    rintro x ⟨v, rfl⟩
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
      congrArg (fun M : Matrix ι ι ℂ => M *ᵥ v) hA
  have h := hP.trace
  rw [show A.mulVecLin = A.toLin (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) from
      (congrFun (congrArg DFunLike.coe (Matrix.toLin_eq_toLin' (R := ℂ) (m := ι) (n := ι))) A).symm,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), LinearMap.toMatrix_toLin] at h
  exact h

private theorem trace_phase_tp {r n : ℕ} (skew : Bool) (p : Equiv.Perm (Fin n)) :
    (phase skew p • tensorPermutation r n p).trace.re =
      ∑ x : Word r n, if x = x ∘ p.symm then (phase skew p).re else 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.smul_apply, tensorPermutation,
    Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite Complex.re, Complex.zero_re]

private theorem trace_localProjection_le {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) :
    (localProjection (r := r) skew s).trace.re ≤ (localProjection (r := r) false s).trace.re := by
  simp only [localProjection, Matrix.trace_smul, smul_eq_mul, localSum, Matrix.trace_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun p _ => ?_
  have h (sgn : Bool) :
      (phase sgn p * (tensorPermutation r n (Equiv.Perm.ofSubtype p)).trace).re =
        ∑ x : Word r n, if x = x ∘ (Equiv.Perm.ofSubtype p).symm then (phase sgn p).re else 0 := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← phase_extend]
    exact trace_phase_tp ..
  rw [h, h]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · simpa only [phase, Bool.false_eq_true, if_false, Complex.one_re] using phase_re_le_one skew p
  · rfl

/-- Sort the letters on `s`, retaining the letters off `s`. -/
private def restriction {r n : ℕ} (s : Finset (Fin n)) (x : Word r n) : Fin s.card → Fin r :=
  fun i => x (s.orderIsoOfFin rfl i).val

private def wordCode {r n : ℕ} (s : Finset (Fin n)) (x : Word r n) :
    Sym (Fin r) s.card × (↑(sᶜ : Finset (Fin n)) → Fin r) :=
  (⟨List.ofFn (restriction s x), by simp⟩, fun i => x i.val)

private theorem exists_perm_of_code_eq {r n : ℕ} (s : Finset (Fin n))
    {x y : Word r n} (h : wordCode s x = wordCode s y) :
    ∃ p : Equiv.Perm s, y = x ∘ Equiv.Perm.ofSubtype p := by
  let e : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  let f := restriction s x
  let g := restriction s y
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    exact Multiset.coe_eq_coe.mp (congrArg (fun c => c.1.val) h)
  have hsort : f ∘ Tuple.sort f = g ∘ Tuple.sort g := by
    apply List.ofFn_injective
    exact (((Tuple.sort f).ofFn_comp_perm f).trans
      (hperm.trans ((Tuple.sort g).ofFn_comp_perm g).symm)).eq_of_pairwise'
        (Tuple.monotone_sort f).sortedLE_ofFn.pairwise (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
  refine ⟨e.symm.trans (((Tuple.sort g).symm.trans (Tuple.sort f)).trans e), ?_⟩
  funext i
  by_cases hi : i ∈ s
  · rw [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
    have heq := congrFun hsort ((Tuple.sort g).symm (e.symm ⟨i, hi⟩))
    simpa [e, f, g, restriction, Function.comp_apply, Equiv.apply_symm_apply] using heq.symm
  · rw [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
    exact (congrFun (congrArg Prod.snd h) ⟨i, Finset.mem_compl.mpr hi⟩).symm

private theorem localProjection_col_eq {r n : ℕ} (s : Finset (Fin n))
    {x y : Word r n} (h : wordCode s x = wordCode s y) :
    (localProjection (r := r) false s).col x = (localProjection (r := r) false s).col y := by
  obtain ⟨p, hp⟩ := exists_perm_of_code_eq s h
  ext z
  have hp' : x = y ∘ (Equiv.Perm.ofSubtype p).symm := by
    rw [hp]
    funext i
    simp
  have htp : (tensorPermutation r n (Equiv.Perm.ofSubtype p)).col y = Pi.single x 1 := by
    funext k
    simp [tensorPermutation, Matrix.col, Pi.single_apply, ← hp']
  have hm : localProjection (r := r) false s * tensorPermutation r n (Equiv.Perm.ofSubtype p) =
      localProjection false s := by
    simp [localProjection, localSum_mul, phase]
  have he := congrArg (fun M : Op r n => M z y) hm
  change (localProjection (r := r) false s * tensorPermutation r n (Equiv.Perm.ofSubtype p)) z y =
    localProjection false s z y at he
  rw [Matrix.mul_apply] at he
  have hh (k : Word r n) := congrFun htp k
  change ∀ k : Word r n, tensorPermutation r n (Equiv.Perm.ofSubtype p) k y = (Pi.single x (1 : ℂ) : Word r n → ℂ) k at hh
  simp only [hh] at he
  simpa [Matrix.col, Pi.single_apply, mul_ite] using he

private theorem card_wordCode {r n : ℕ} (s : Finset (Fin n)) :
    Fintype.card (Sym (Fin r) s.card × (↑(sᶜ : Finset (Fin n)) → Fin r)) =
      (r + s.card - 1).choose s.card * r ^ (n - s.card) := by
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

private theorem trace_localProjection_bound {r n : ℕ} (skew : Bool) (s : Finset (Fin n)) :
    (localProjection (r := r) skew s).trace.re ≤
      (((r + s.card).choose s.card * r ^ (n - s.card) : ℕ) : ℝ) := by
  let P : Op r n := localProjection false s
  refine (trace_localProjection_le skew s).trans ?_
  change P.trace.re ≤ _
  rw [trace_idem P (localProjection_idem false s), Complex.natCast_re]
  have hrange : LinearMap.range P.mulVecLin ≤
      Submodule.span ℂ (Set.range fun c : Set.range (wordCode (r := r) s) => P.col c.property.choose) := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let c : Set.range (wordCode (r := r) s) := ⟨wordCode s x, x, rfl⟩
    exact Submodule.subset_span ⟨c, localProjection_col_eq s c.property.choose_spec⟩
  have hcard : Fintype.card (Set.range (wordCode (r := r) s)) ≤
      Fintype.card (Sym (Fin r) s.card × (↑(sᶜ : Finset (Fin n)) → Fin r)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hfin := (Submodule.finrank_mono hrange).trans
      (finrank_range_le_card _ |>.trans (hcard.trans_eq (card_wordCode s)))
  exact_mod_cast hfin.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.sub_le ..)))

section SpechtProjection

attribute [local instance] Classical.propDecidable
variable {d n : ℕ}

/- The regular representation identities below use the first-column argument of the
   verified proof of `KWSpectrum.Estimator.eq_17` (Prove2Me 8240b9d9-c75d-4222-b7e0-0db175936735). -/

/-- group-algebra image on tensor space. -/
private def Phi (d n : ℕ) (v : Equiv.Perm (Fin n) → ℂ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ g, v g • tensorPermutation d n g

private lemma Phi_R (Y : Partition d n) (x : Equiv.Perm (Fin n) → ℂ) :
    Phi d n (youngRightOperator Y *ᵥ x) = Phi d n x * tensorYoungOperator Y := by
  have hR : Phi d n x * tensorYoungOperator Y = ∑ h, ∑ a ∈ rowPermutations Y,
      ∑ b ∈ columnPermutations Y,
        (x h * (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) • tensorPermutation d n (h * (a * b)) := by
    rw [Phi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [tensorYoungOperator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, tp_mul (r := d) h (a*b)]
  rw [hR]
  simp only [Phi, Matrix.mulVec, dotProduct, youngRightOperator, Matrix.of_apply, Finset.sum_mul,
    Finset.sum_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_mul, zero_mul, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, mul_assoc, mul_comm]

/-- left translation isometry on the regular space. -/
private def Lt (h : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft h)

private lemma Lt_apply (h : Equiv.Perm (Fin n)) (v : EuclideanSpace ℂ (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) : Lt h v g = v (h⁻¹ * g) := by
  simp [Lt, Equiv.piCongrLeft'_apply]

private lemma tel_apply {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) (g : ι) :
    Matrix.toEuclideanLin M v g = ∑ k, M g k * v k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma lin_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) = Matrix.toEuclideanLin (M * N) v := by
  rw [Matrix.toLpLin_mul_same]; rfl

private lemma R_left (Y : Partition d n) (g k h : Equiv.Perm (Fin n)) :
    youngRightOperator Y g (h * k) = youngRightOperator Y (h⁻¹ * g) k := by
  simp only [youngRightOperator, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (g = h * k * a * b) ↔ (h⁻¹ * g = k * a * b) := by
    simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  by_cases hc : g = h * k * a * b
  · rw [if_pos hc, if_pos (e.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (e.mpr h'))]

private lemma R_Lt (Y : Partition d n) (h : Equiv.Perm (Fin n)) (v : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    Lt h (Matrix.toEuclideanLin (youngRightOperator Y) v) =
      Matrix.toEuclideanLin (youngRightOperator Y) (Lt h v) := by
  ext g
  rw [Lt_apply, tel_apply, tel_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_mulLeft, Lt_apply, inv_mul_cancel_left, R_left]

private lemma S_map (Y : Partition d n) (h : Equiv.Perm (Fin n)) :
    (spechtSpace Y).map ((Lt h).toLinearEquiv : _ →ₗ[ℂ] _) = spechtSpace Y := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨Lt h v, (R_Lt Y h v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨Matrix.toEuclideanLin (youngRightOperator Y) ((Lt h).symm v), ⟨_, rfl⟩, ?_⟩
    show Lt h (Matrix.toEuclideanLin (youngRightOperator Y) ((Lt h).symm v)) = _
    rw [R_Lt, LinearIsometryEquiv.apply_symm_apply]

private lemma P_Lt (Y : Partition d n) (h : Equiv.Perm (Fin n))
    (w : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    (spechtSpace Y).starProjection (Lt h w) = Lt h ((spechtSpace Y).starProjection w) := by
  have := Submodule.starProjection_map_apply (Lt h) (spechtSpace Y) (Lt h w)
  have key : ∀ (K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin n))))
      [K.HasOrthogonalProjection], K = spechtSpace Y →
      K.starProjection (Lt h w) = (spechtSpace Y).starProjection (Lt h w) := by
    intro K _ hK; subst hK; rfl
  rw [key _ (S_map Y h)] at this
  simpa using this

private lemma ket_Lt (h : Equiv.Perm (Fin n)) :
    (ket h : EuclideanSpace ℂ (Equiv.Perm (Fin n))) = Lt h (ket 1) := by
  ext g
  rw [Lt_apply]
  simp only [ket, PiLp.single_apply, inv_mul_eq_one]
  by_cases hg : g = h
  · subst hg; simp
  · rw [if_neg hg, if_neg (fun e => hg e.symm)]

/-- first column of the Specht projection. -/
private def qY (Y : Partition d n) : Equiv.Perm (Fin n) → ℂ :=
  fun g => (spechtSpace Y).starProjection (ket 1) g

private lemma Pket_apply (Y : Partition d n) (h g : Equiv.Perm (Fin n)) :
    (spechtSpace Y).starProjection (ket h) g = qY Y (h⁻¹ * g) := by
  rw [ket_Lt, P_Lt, Lt_apply]; rfl

private lemma Q_apply (Y : Partition d n) (g h : Equiv.Perm (Fin n)) :
    spechtProjection Y g h = qY Y (h⁻¹ * g) := by
  rw [← Pket_apply]
  simp [spechtProjection, ket, EuclideanSpace.inner_single_left]

private lemma char_inv (Y : Partition d n) (π : Equiv.Perm (Fin n)) :
    spechtCharacter Y π⁻¹ = ∑ g, qY Y (g⁻¹ * π * g) := by
  simp only [spechtCharacter, Matrix.trace, Matrix.diag, Matrix.mul_apply, leftRegular,
    Matrix.of_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (π * g)]
  · rw [if_pos (by group), Q_apply, mul_assoc]
  · intro b _ hb
    rw [if_neg]
    intro e; apply hb; rw [e]; group
  · intro h; exact absurd (Finset.mem_univ _) h


private lemma qY_range (Y : Partition d n) :
    ∃ x : Equiv.Perm (Fin n) → ℂ, qY Y = youngRightOperator Y *ᵥ x := by
  obtain ⟨xv, hx⟩ := Submodule.starProjection_apply_mem (spechtSpace Y)
    (ket 1 : EuclideanSpace ℂ (Equiv.Perm (Fin n)))
  refine ⟨fun k => xv k, ?_⟩
  funext g
  simp only [qY]
  rw [← hx, tel_apply]
  rfl

/-- The image of the isotypic projector is contained in the span of translates of the
    image of its Young operator. -/
private theorem isotypic_conjugate_sum (Y : Partition d n) :
    ∃ v : Equiv.Perm (Fin n) → ℂ, ∃ c : ℂ,
      isotypicProjector Y = c • ∑ g : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
        v p • (tensorPermutation d n (g * p) * tensorYoungOperator Y * tensorPermutation d n g⁻¹) := by
  obtain ⟨v, hv⟩ := qY_range Y
  refine ⟨v, (Module.finrank ℂ (spechtSpace Y) : ℂ) / (n.factorial : ℂ), ?_⟩
  have h : ∑ g : Equiv.Perm (Fin n), tensorPermutation d n g *
        (Phi d n v * tensorYoungOperator Y) * tensorPermutation d n g⁻¹ =
      ∑ g : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
        v p • (tensorPermutation d n (g * p) * tensorYoungOperator Y * tensorPermutation d n g⁻¹) := by
    simp only [Phi, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      tp_mul, Matrix.mul_assoc]
  rw [← h, ← Phi_R, ← hv, isotypicProjector]
  congr 1
  simp only [char_inv, Finset.sum_smul, Phi, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← tp_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Fintype.sum_equiv ((MulAut.conj g).toEquiv.symm) _ _ (fun p => ?_)
  congr 2
  all_goals simp [mul_assoc]

end SpechtProjection

section Support

variable {d n : ℕ}

private theorem tp_adjoint (p : Equiv.Perm (Fin n)) :
    (tensorPermutation d n p)ᴴ = tensorPermutation d n p⁻¹ := by
  ext y x
  have h : (x = y ∘ p.symm) ↔ (y = x ∘ (p⁻¹).symm) := by
    constructor
    · rintro rfl
      funext i
      simp [Equiv.Perm.inv_def]
    · rintro rfl
      funext i
      simp [Equiv.Perm.inv_def]
  simp only [Matrix.conjTranspose_apply, tensorPermutation, Matrix.of_apply, h,
    apply_ite star, star_one, star_zero]

private theorem phase_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (skew : Bool) (e : α ≃ β) (p : Equiv.Perm α) : phase skew (e.permCongr p) = phase skew p := by
  cases skew <;> simp [phase, Equiv.Perm.sign_permCongr]

private theorem phase_star {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p : Equiv.Perm α) : star (phase skew p) = phase skew p := by
  cases skew <;> simp [phase]

private theorem phase_inv {α : Type} [Fintype α] [DecidableEq α]
    (skew : Bool) (p : Equiv.Perm α) : phase skew p⁻¹ = phase skew p := by
  cases skew <;> simp [phase, Equiv.Perm.sign_inv]

private theorem localSum_adjoint (skew : Bool) (s : Finset (Fin n)) :
    (localSum (r := d) skew s)ᴴ = localSum skew s := by
  rw [localSum, Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun p => ?_
  simp only [Matrix.conjTranspose_smul, phase_star, tp_adjoint, Equiv.inv_apply,
    phase_inv, map_inv]

private theorem localProjection_adjoint (skew : Bool) (s : Finset (Fin n)) :
    (localProjection (r := d) skew s)ᴴ = localProjection skew s := by
  simp [localProjection, Matrix.conjTranspose_smul, localSum_adjoint]

private theorem conjugate_extension (g : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (p : Equiv.Perm s) :
    (Equiv.Perm.ofSubtype ((s.equivMap g.toEmbedding).permCongr p) : Equiv.Perm (Fin n)) * g =
      g * Equiv.Perm.ofSubtype p := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i ∈ s
  · have hg : g i ∈ s.map g.toEmbedding := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi, Equiv.Perm.ofSubtype_apply_of_mem _ hg]
    have he : (s.equivMap g.toEmbedding) (⟨i, hi⟩ : s) = ⟨g i, hg⟩ := rfl
    rw [Equiv.permCongr_apply, ← he, Equiv.symm_apply_apply]
    rfl
  · have hg : g i ∉ s.map g.toEmbedding := by simpa using hi
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, Equiv.Perm.ofSubtype_apply_of_not_mem _ hg]

private theorem localProjection_shift (skew : Bool) (s : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    localProjection (r := d) skew (s.map g.toEmbedding) * tensorPermutation d n g =
      tensorPermutation d n g * localProjection skew s := by
  simp only [localProjection, Finset.card_map, smul_mul_assoc, Matrix.mul_smul]
  congr 1
  simp only [localSum, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← tp_mul]
  refine Fintype.sum_equiv ((s.equivMap g.toEmbedding).permCongr).symm _ _ fun p => ?_
  obtain ⟨p, rfl⟩ := ((s.equivMap g.toEmbedding).permCongr).surjective p
  rw [Equiv.symm_apply_apply, phase_conj, conjugate_extension]

private def lineCoord (skew : Bool) (c : ℕ × ℕ) : ℕ := if skew then c.2 else c.1

private def lineCell (skew : Bool) (j : ℕ) : ℕ × ℕ := if skew then (j, 0) else (0, j)

private def extent (skew : Bool) (shape : YoungDiagram) : ℕ :=
  if skew then shape.colLen 0 else shape.rowLen 0

private theorem lineCell_mem (skew : Bool) (shape : YoungDiagram) {j : ℕ} (hj : j < extent skew shape) :
    lineCell skew j ∈ shape := by
  cases skew
  · exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  · exact YoungDiagram.mem_iff_lt_colLen.mpr hj

private theorem exists_line (skew : Bool) (Y : Partition d n) {B : ℕ} (h : B ≤ extent skew Y.val) :
    ∃ s : Finset (Fin n), s.card = B ∧
      ∀ i ∈ s, lineCoord skew ((cellNumbering Y).symm i).val = 0 := by
  classical
  let f : Fin B → Fin n := fun j => cellNumbering Y
    ⟨lineCell skew j, lineCell_mem skew Y.val (j.isLt.trans_le h)⟩
  have hf : Function.Injective f := by
    intro i j e
    have hc := congrArg Subtype.val ((cellNumbering Y).injective e)
    apply Fin.ext
    change lineCell skew i = lineCell skew j at hc
    cases skew
    · exact congrArg Prod.snd hc
    · exact congrArg Prod.fst hc
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ hf], ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  cases skew <;> simp [f, lineCoord, lineCell]

private theorem extension_preserves_line (skew : Bool) (Y : Partition d n) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, lineCoord skew ((cellNumbering Y).symm i).val = 0)
    (p : Equiv.Perm s) (i : Fin n) :
    lineCoord skew ((cellNumbering Y).symm (Equiv.Perm.ofSubtype p i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val := by
  by_cases hi : i ∈ s
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi, hs _ (p ⟨i, hi⟩).prop, hs _ hi]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]

end Support

section YoungInvariance

variable {d n : ℕ}
attribute [local instance] Classical.propDecidable

private def rowSum (Y : Partition d n) : Op d n :=
  ∑ a ∈ rowPermutations Y, tensorPermutation d n a

private def colSum (Y : Partition d n) : Op d n :=
  ∑ b ∈ columnPermutations Y, phase true b • tensorPermutation d n b

private theorem young_factorization (Y : Partition d n) :
    tensorYoungOperator Y = rowSum Y * colSum Y := by
  simp only [tensorYoungOperator, rowSum, colSum, Finset.sum_mul, Finset.mul_sum,
    Matrix.mul_smul, ← tp_mul, phase, if_true]
  exact Finset.sum_comm

private theorem perm_mul (skew : Bool) (Y : Partition d n) (a b : Equiv.Perm (Fin n))
    (ha : ∀ i, lineCoord skew ((cellNumbering Y).symm (a i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) :
    (∀ i, lineCoord skew ((cellNumbering Y).symm ((a * b) i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) ↔
    (∀ i, lineCoord skew ((cellNumbering Y).symm (b i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) := by
  simp only [Equiv.Perm.mul_apply, ha]

private theorem perm_mul_right (skew : Bool) (Y : Partition d n) (a b : Equiv.Perm (Fin n))
    (hb : ∀ i, lineCoord skew ((cellNumbering Y).symm (b i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) :
    (∀ i, lineCoord skew ((cellNumbering Y).symm ((a * b) i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) ↔
    (∀ i, lineCoord skew ((cellNumbering Y).symm (a i)).val =
      lineCoord skew ((cellNumbering Y).symm i).val) := by
  simp only [Equiv.Perm.mul_apply]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := b.surjective i
    exact (h j).trans (hb j).symm
  · intro h i
    exact (h (b i)).trans (hb i)

private theorem tp_mul_young_row (Y : Partition d n) (a : Equiv.Perm (Fin n))
    (ha : ∀ i, lineCoord false ((cellNumbering Y).symm (a i)).val =
      lineCoord false ((cellNumbering Y).symm i).val) :
    tensorPermutation d n a * tensorYoungOperator Y = tensorYoungOperator Y := by
  have hrow : ∀ b, a * b ∈ rowPermutations Y ↔ b ∈ rowPermutations Y := by
    intro b
    simpa [rowPermutations, lineCoord] using perm_mul false Y a b ha
  rw [young_factorization, ← Matrix.mul_assoc]
  congr 1
  unfold rowSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun b _ => a * b) (fun b _ => a⁻¹ * b)
    (fun b hb => (hrow b).2 hb) (fun b hb => (hrow _).1 (by simpa using hb))
    (by intro b _; simp) (by intro b _; simp) (by intro b _; rw [tp_mul])

private theorem young_mul_tp_col (Y : Partition d n) (b : Equiv.Perm (Fin n))
    (hb : ∀ i, lineCoord true ((cellNumbering Y).symm (b i)).val =
      lineCoord true ((cellNumbering Y).symm i).val) :
    tensorYoungOperator Y * tensorPermutation d n b = phase true b • tensorYoungOperator Y := by
  have hcol : ∀ a, a * b ∈ columnPermutations Y ↔ a ∈ columnPermutations Y := by
    intro a
    simpa [columnPermutations, lineCoord] using perm_mul_right true Y a b hb
  rw [young_factorization, Matrix.mul_assoc, ← Matrix.mul_smul]
  congr 1
  unfold colSum
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_bij' (fun a _ => a * b) (fun a _ => a * b⁻¹)
    (fun a ha => (hcol a).2 ha) (fun a ha => (hcol _).1 (by simpa using ha))
    (by intro a _; simp) (by intro a _; simp) ?_
  intro a _
  simp only [smul_mul_assoc, ← tp_mul, smul_smul, phase_mul]
  congr 1
  linear_combination -(phase true a) * phase_square true b

private theorem localProjection_fixes_young_row (Y : Partition d n) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, lineCoord false ((cellNumbering Y).symm i).val = 0) :
    localProjection false s * tensorYoungOperator Y = tensorYoungOperator Y := by
  have hf : (s.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [localProjection, localSum, smul_mul_assoc, Finset.sum_mul, phase, Bool.false_eq_true,
    if_false, one_smul, tp_mul_young_row Y _ (extension_preserves_line false Y s hs _),
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hf, one_smul]

private theorem young_fixed_by_localProjection_col (Y : Partition d n) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, lineCoord true ((cellNumbering Y).symm i).val = 0) :
    tensorYoungOperator Y * localProjection true s = tensorYoungOperator Y := by
  have hf : (s.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h (b : Equiv.Perm s) : tensorYoungOperator Y * tensorPermutation d n (Equiv.Perm.ofSubtype b) =
      phase true b • tensorYoungOperator Y := by
    rw [← phase_extend s, young_mul_tp_col Y _ (extension_preserves_line true Y s hs b), phase_extend]
  simp only [localProjection, localSum, Matrix.mul_smul, Finset.mul_sum, h,
    smul_smul, phase_square, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ, inv_mul_cancel₀ hf]

end YoungInvariance

section TailRange

variable {d n : ℕ}

/-- The span of the ranges of the local projectors over all `B`-element subsets. -/
private def tailSpace (d n : ℕ) (skew : Bool) (B : ℕ) : Submodule ℂ (Word d n → ℂ) :=
  ⨆ s : ↑((Finset.univ : Finset (Fin n)).powersetCard B),
    LinearMap.range (localProjection (r := d) skew s.val).mulVecLin

private theorem local_range_le (skew : Bool) {B : ℕ} {s : Finset (Fin n)} (hs : s.card = B) :
    LinearMap.range (localProjection (r := d) skew s).mulVecLin ≤ tailSpace d n skew B :=
  le_iSup (fun s : ↑((Finset.univ : Finset (Fin n)).powersetCard B) =>
    LinearMap.range (localProjection (r := d) skew s.val).mulVecLin)
    ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩

private theorem mem_range_of_left_fixed {A P : Op d n} (h : P * A = A) (x : Word d n → ℂ) :
    A *ᵥ x ∈ LinearMap.range P.mulVecLin := ⟨A *ᵥ x, by rw [Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h]⟩

/-- A sum of operators with images in one subspace again has image in that subspace. -/
private theorem sum_ranges_le {I : Type} {D : Submodule ℂ (Word d n → ℂ)}
    {t : Finset I} {A : I → Op d n}
    (h : ∀ i ∈ t, LinearMap.range (A i).mulVecLin ≤ D) :
    LinearMap.range (∑ i ∈ t, A i).mulVecLin ≤ D := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.sum_mulVec]
  exact D.sum_mem fun i hi => h i hi ⟨x, rfl⟩

private theorem smul_range_le {D : Submodule ℂ (Word d n → ℂ)} {A : Op d n} (c : ℂ)
    (h : LinearMap.range A.mulVecLin ≤ D) : LinearMap.range (c • A).mulVecLin ≤ D := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact D.smul_mem c (h ⟨x, rfl⟩)

private theorem shifted_range_le (skew : Bool) {B : ℕ} {s : Finset (Fin n)} (hs : s.card = B)
    (g : Equiv.Perm (Fin n)) (A C : Op d n) (hA : localProjection skew s * A = A) :
    LinearMap.range (tensorPermutation d n g * A * C).mulVecLin ≤ tailSpace d n skew B := by
  have hp : (s.map g.toEmbedding).card = B := by simpa using hs
  rintro _ ⟨x, rfl⟩
  apply local_range_le skew hp
  apply mem_range_of_left_fixed
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, localProjection_shift, Matrix.mul_assoc
    (tensorPermutation d n g), hA]

/-- A row or column of length `B` puts the corresponding isotypic component inside
    the span of local symmetric or alternating ranges on `B` sites. -/
private theorem isotypic_range_le (skew : Bool) (Y : Partition d n) {B : ℕ}
    (h : B ≤ extent skew Y.val) :
    LinearMap.range (isotypicProjector Y).mulVecLin ≤ tailSpace d n skew B := by
  classical
  obtain ⟨s, hs, hline⟩ := exists_line skew Y h
  obtain ⟨v, c, hc⟩ := isotypic_conjugate_sum Y
  cases skew with
  | false =>
    rw [hc]
    apply smul_range_le
    apply sum_ranges_le
    intro g _
    apply sum_ranges_le
    intro p _
    apply smul_range_le
    exact shifted_range_le false hs _ _ _ (localProjection_fixes_young_row Y s hline)
  | true =>
    have hY := (KWSpectrum.Estimator.eq_2_4_projections Y).2.1
    have hfixed : localProjection true s * (tensorYoungOperator Y)ᴴ = (tensorYoungOperator Y)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, localProjection_adjoint] using
        congrArg Matrix.conjTranspose (young_fixed_by_localProjection_col Y s hline)
    rw [← hY, hc]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      tp_adjoint, inv_inv, ← Matrix.mul_assoc]
    apply smul_range_le
    apply sum_ranges_le
    intro g _
    apply sum_ranges_le
    intro p _
    apply smul_range_le
    exact shifted_range_le true hs _ _ _ hfixed

end TailRange

section TailEvents

variable {d n : ℕ}

private theorem finrank_tailSpace (d n : ℕ) (skew : Bool) (B : ℕ) :
    Module.finrank ℂ (tailSpace d n skew B) ≤ n.choose B * ((d + B).choose B * d ^ (n - B)) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard B
  let V : S → Submodule ℂ (Word d n → ℂ) := fun s =>
    LinearMap.range (localProjection (r := d) skew s.val).mulVecLin
  let basis (s : S) := Module.finBasis ℂ (V s)
  let gen : (Σ s : S, Fin (Module.finrank ℂ (V s))) → Word d n → ℂ :=
    fun x => (basis x.1 x.2).val
  have hspan : (⨆ s : S, V s) ≤ Submodule.span ℂ (Set.range gen) := by
    apply iSup_le
    intro s x hx
    let y : V s := ⟨x, hx⟩
    have hy := (basis s).sum_repr y
    have hv := congrArg (fun z : V s => (z : Word d n → ℂ)) hy
    change (V s).subtype (∑ i, (basis s).repr y i • basis s i) = x at hv
    rw [map_sum] at hv
    simp only [map_smul] at hv
    rw [← hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨s, i⟩, rfl⟩)
  refine (Submodule.finrank_mono hspan).trans ((finrank_range_le_card gen).trans ?_)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : S, (d + B).choose B * d ^ (n - B) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hs := (Finset.mem_powersetCard.mp s.property).2
      have htr := trace_localProjection_bound (r := d) skew s.val
      rw [trace_idem _ (localProjection_idem skew s.val), Complex.natCast_re, hs] at htr
      rw [Fintype.card_fin]
      exact_mod_cast htr
    _ = _ := by simp [S, Finset.card_powersetCard]

private theorem youngProjectors_orth : OrthogonalIdempotents (isotypicProjector (d := d) (n := n)) :=
  ⟨fun Y => (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.1,
   fun Y Z h => (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.1 Z h.symm⟩

private theorem uniform_tensor (d n : ℕ) :
    piKron n (Matrix.diagonal fun _ : Fin d => (↑(1 / (d : ℝ)) : ℂ)) =
      ((d : ℂ)^n)⁻¹ • (1 : Op d n) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [piKron, one_div]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [piKron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

attribute [local instance] Classical.propDecidable

private theorem event_eq_trace (d n : ℕ) (E : YoungDiagram → Prop) :
    event (n := n) (unif d) E =
      ((d : ℝ)^n)⁻¹ * (∑ Y : Partition d n with E Y.val, isotypicProjector Y).trace.re := by
  unfold event expect
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, swSpectrum, sw, unif, effectProb,
    uniform_tensor, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ← Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem event_extent_le (d n : ℕ) (hd : 0 < d) (skew : Bool) (B : ℕ) :
    event (n := n) (unif d) (fun shape => B ≤ extent skew shape) ≤
      (n.choose B : ℝ) * ((d + B).choose B : ℝ) / (d : ℝ)^B := by
  let S := (Finset.univ : Finset (Partition d n)).filter fun Y => B ≤ extent skew Y.val
  have hcard : (∑ Y ∈ S, isotypicProjector Y).trace.re ≤
      ((n.choose B * ((d + B).choose B * d ^ (n - B)) : ℕ) : ℝ) := by
    rw [trace_idem _ (youngProjectors_orth.isIdempotentElem_sum (s := S)).eq, Complex.natCast_re]
    exact_mod_cast (Submodule.finrank_mono
      (sum_ranges_le (fun Y hY => isotypic_range_le skew Y (Finset.mem_filter.mp hY).2))).trans
      (finrank_tailSpace d n skew B)
  have hnon : 0 ≤ ((d : ℝ)^n)⁻¹ := by positivity
  have hprod := mul_le_mul_of_nonneg_left hcard hnon
  have hbound : event (n := n) (unif d) (fun shape => B ≤ extent skew shape) ≤
      ((d : ℝ)^n)⁻¹ * ((n.choose B * ((d + B).choose B * d ^ (n - B)) : ℕ) : ℝ) := by
    convert hprod using 1 <;> try rfl
    rw [event_eq_trace]
    congr 1
    congr 2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Y
    simp [S]
  refine hbound.trans ?_
  by_cases hBn : B ≤ n
  · apply le_of_eq
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    push_cast
    rw [pow_sub₀ _ hd0 hBn, div_eq_mul_inv]
    field_simp
  · have hc : n.choose B = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hBn)
    simp [hc]

end TailEvents

/-- The row and column bounds both fit inside half of the claimed probability. -/
private theorem binomial_bound (r n : ℕ) (ω : ℝ) (hregime : RankRegime r n ω) :
    let B := ⌈10 * (r : ℝ) / ω⌉₊
    2 * ((n.choose B : ℝ) * ((r + B).choose B : ℝ) / (r : ℝ)^B) ≤
      (2 : ℝ) ^ (-20 * (r : ℝ) / ω) := by
  dsimp only
  obtain ⟨hr, hn, hω, hs, hn_eq⟩ := hregime
  let x : ℝ := 10 * r / ω
  let B : ℕ := ⌈x⌉₊
  have hωp : 0 < ω := by linarith
  have hrp : 0 < (r : ℝ) := by positivity
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ (r : ℝ))
  have hωsq : ω ^ 2 ≤ (r : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ Real.sqrt r + ω by positivity)]
  have hx4 : 4 ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hωp).2
    nlinarith [mul_nonneg (show 0 ≤ ω - 200 by linarith) hωp.le]
  have hBx : x ≤ (B : ℝ) := Nat.le_ceil _
  have hB4 : 4 ≤ B := by exact_mod_cast hx4.trans hBx
  have hBp : 0 < (B : ℝ) := by positivity
  have hBr : B ≤ r := by
    apply Nat.ceil_le.mpr
    dsimp [x]
    apply (div_le_iff₀ hωp).2
    nlinarith [mul_nonneg (show 0 ≤ ω - 10 by linarith) hrp.le]
  have hBsq : 100 * (n : ℝ) ≤ (B : ℝ)^2 := by
    have hxsq : x^2 = 100 * (n : ℝ) := by simp [x, hn_eq, div_pow, mul_pow]; ring
    rw [← hxsq]
    gcongr
  have hfac : ((B : ℝ) / 3)^B ≤ (B.factorial : ℝ) := by
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hst := Stirling.le_factorial_stirling B
    have hsq : 1 ≤ Real.sqrt (2 * Real.pi * (B : ℝ)) := by
      rw [Real.le_sqrt (by norm_num)] <;> try positivity
      have hBn : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      calc
        (1 : ℝ)^2 ≤ 2 * Real.pi * 1 := by linarith [Real.pi_gt_three]
        _ ≤ 2 * Real.pi * (B : ℝ) := by gcongr
    calc
      _ ≤ ((B : ℝ) / Real.exp 1)^B := by gcongr
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hsq).trans hst
  have hchoose (m : ℕ) : (m.choose B : ℝ) ≤ (3 * (m : ℝ) / B)^B := by
    refine (Nat.choose_le_pow_div B m).trans ?_
    calc
      (m : ℝ)^B / (B.factorial : ℝ) ≤ (m : ℝ)^B / ((B : ℝ) / 3)^B := by gcongr
      _ = (3 * (m : ℝ) / B)^B := by rw [← div_pow]; congr 1; field_simp
  have hbase : (3 * (n : ℝ) / B) * (3 * ((r : ℝ) + B) / B) / r ≤ 1 / 5 := by
    have hBr' : (B : ℝ) ≤ r := by exact_mod_cast hBr
    rw [show (3 * (n : ℝ) / B) * (3 * ((r : ℝ) + B) / B) / r =
      (9 * (n : ℝ) / (B : ℝ)^2) * (((r : ℝ) + B) / r) by ring]
    have h1 : 9 * (n : ℝ) / (B : ℝ)^2 ≤ 9 / 100 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have h2 : ((r : ℝ) + B) / r ≤ 2 := (div_le_iff₀ hrp).2 (by linarith)
    calc
      _ ≤ (9 / 100 : ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num
  have hfactor : (2 : ℝ) ≤ (5 / 4 : ℝ)^B := by
    calc
      (2 : ℝ) ≤ (5 / 4 : ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hB4
  have hxexp : -2 * (B : ℝ) ≤ -20 * (r : ℝ) / ω := by
    rw [show -20 * (r : ℝ) / ω = -2 * x by dsimp [x]; ring]
    linarith
  change 2 * ((n.choose B : ℝ) * ((r + B).choose B : ℝ) / (r : ℝ)^B) ≤ _
  calc
    _ ≤ 2 * (((3 * (n : ℝ) / B) * (3 * ((r : ℝ) + B) / B) / r)^B) := by
      rw [div_pow, mul_pow, ← Nat.cast_add]
      gcongr <;> exact hchoose _
    _ ≤ 2 * (1 / 5 : ℝ)^B := by gcongr
    _ ≤ (1 / 4 : ℝ)^B := by
      calc
        _ ≤ (5 / 4 : ℝ)^B * (1 / 5 : ℝ)^B := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    _ = (2 : ℝ) ^ (-2 * (B : ℝ)) := by
      rw [mul_comm (-2 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_neg (by norm_num)]
      rw [Real.rpow_natCast, show (2 ^ B : ℝ) ^ (2 : ℝ) = (2 ^ B : ℝ) ^ (2 : ℕ) from
        Real.rpow_natCast (2 ^ B) 2]
      rw [← pow_mul, mul_comm B, pow_mul, ← inv_pow]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxexp


private theorem event_unusual_le (r n : ℕ) (ω : ℝ) :
    event (n := n) (unif r) (fun shape => ¬ Usual r ω shape) ≤
      event (n := n) (unif r) (fun shape => ⌈10 * (r : ℝ) / ω⌉₊ ≤ extent false shape) +
      event (n := n) (unif r) (fun shape => ⌈10 * (r : ℝ) / ω⌉₊ ≤ extent true shape) := by
  classical
  unfold event expect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  have hnon : 0 ≤ swSpectrum (unif r) Y := by
    have hY := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.1
    simp only [swSpectrum, sw, effectProb, unif, uniform_tensor, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, trace_idem _ hY, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hnon
  by_cases hu : Usual r ω Y.val
  · simp only [if_neg (not_not_intro hu)]
    positivity
  · have hfail : 10 * (r : ℝ) / ω < (Y.val.rowLen 0 : ℝ) ∨
        10 * (r : ℝ) / ω < (Y.val.colLen 0 : ℝ) := by
      simpa only [Usual, not_and_or, not_le] using hu
    rcases hfail with hw | hh
    · have hceil : ⌈10 * (r : ℝ) / ω⌉₊ ≤ extent false Y.val := Nat.ceil_le.mpr hw.le
      simp only [if_pos hu, if_pos hceil, le_add_iff_nonneg_right]
      positivity
    · have hceil : ⌈10 * (r : ℝ) / ω⌉₊ ≤ extent true Y.val := Nat.ceil_le.mpr hh.le
      simp only [if_pos hu, if_pos hceil, le_add_iff_nonneg_left]
      positivity

end UnusualProof

open UnusualProof in
theorem solution (r n : ℕ) (omega : ℝ) (hregime : RankRegime r n omega) :
    event (n := n) (unif r) (fun lambda => ¬ Usual r omega lambda) ≤
      Real.rpow 2 (-20*r/omega) := by
  let B : ℕ := ⌈10 * (r : ℝ) / omega⌉₊
  let b : ℝ := (n.choose B : ℝ) * ((r + B).choose B : ℝ) / (r : ℝ)^B
  have h₁ := event_extent_le r n hregime.1 false B
  have h₂ := event_extent_le r n hregime.1 true B
  exact (event_unusual_le r n omega).trans <|
    (add_le_add h₁ h₂).trans <| (two_mul b).symm.le.trans (binomial_bound r n omega hregime)
