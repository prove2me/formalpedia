-- Prove2me | solution 1 for NoisyStorageOT.sec_chain
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:01:26.824766+00:00
-- url     : https://prove2.me/submissions/174411fc-78d9-45d4-b52c-6fb33b391d31

import Theorems.hex_67.hex_a2.Thm_NoisyStorageOT_syndrome_basis_privacy

open Matrix NoisyStorageOT
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section

private theorem tr_sub {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (e : J ≃ I) :
    WildeQIT.traceNorm (A.submatrix e e) = WildeQIT.traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have pos : 0 ≤ B := CFC.sqrt_nonneg _
  have h : CFC.sqrt ((A.submatrix e e)ᴴ * A.submatrix e e) = B.submatrix e e := by
    apply CFC.sqrt_unique
    · rw [submatrix_mul_equiv,conjTranspose_submatrix,submatrix_mul_equiv]
      exact congrArg (fun M : Matrix I I ℂ => M.submatrix e e)
        (CFC.sqrt_mul_sqrt_self (Aᴴ*A) (posSemidef_conjTranspose_mul_self A).nonneg)
    · exact (pos.posSemidef.submatrix _).nonneg
  simp only [WildeQIT.traceNorm,h]
  exact congrArg Complex.re (e.sum_comp (fun i => B i i))

-- The positive square root of a block diagonal Gram matrix is computed block by block.
private theorem tr_blocks {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    (A : T → Matrix I I ℂ) :
    WildeQIT.traceNorm (blockDiagonal A) = ∑ t, WildeQIT.traceNorm (A t) := by
  let B t := CFC.sqrt ((A t)ᴴ*A t)
  let C t := CFC.sqrt (B t)
  have pos t : 0 ≤ B t := CFC.sqrt_nonneg _
  have cpos t : 0 ≤ C t := CFC.sqrt_nonneg _
  have gram : (blockDiagonal C)ᴴ * blockDiagonal C = blockDiagonal B := by
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    congr 1
    funext t
    rw [(cpos t).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (pos t)
  have h : CFC.sqrt ((blockDiagonal A)ᴴ * blockDiagonal A) = blockDiagonal B := by
    apply CFC.sqrt_unique
    · rw [blockDiagonal_conjTranspose,← blockDiagonal_mul,← blockDiagonal_mul]
      congr 1
      funext t
      exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg
    · rw [← gram]
      exact (posSemidef_conjTranspose_mul_self _).nonneg
  simp only [WildeQIT.traceNorm,h,trace_blockDiagonal, Complex.re_sum]
  rfl

private theorem tr_scale {I : Type} [Fintype I] [DecidableEq I]
    (p : ℝ) (hp : 0 ≤ p) (A : Matrix I I ℂ) :
    WildeQIT.traceNorm ((p:ℂ) • A) = p * WildeQIT.traceNorm A := by
  change (CFC.abs ((p:ℂ) • A)).trace.re = p * (CFC.abs A).trace.re
  rw [CFC.abs_smul, Matrix.trace_smul]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]

private def deviation {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ) :
    Matrix (X × I) (X × I) ℂ :=
  (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ)) ⊗ₖ marginalE σ - cqOperator σ

private theorem dev_entry {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ)
    (x y : X) (i j : I) :
    deviation σ (x,i) (y,j) = if x = y then
      (Fintype.card X : ℂ)⁻¹ * (∑ a, σ a i j) - σ x i j else 0 := by
  by_cases h : x = y <;>
    simp [deviation,marginalE,cqOperator, Matrix.kroneckerMap_apply,
      h, Matrix.sum_apply]

-- Reading a public flag gives a direct sum. Move the flag outside the joint secret and side register before taking the norm.
private theorem dist_blocks {X I J T : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    (e : I ≃ J × T) (p : ℝ) (hp : 0 ≤ p)
    (σ : X → Matrix I I ℂ) (τ : T → X → Matrix J J ℂ)
    (h : ∀ x i j, σ x i j = if (e i).2 = (e j).2 then
        (p:ℂ) * τ (e i).2 x (e i).1 (e j).1 else 0) :
    nonUniformity σ = p * ∑ t, nonUniformity (τ t) := by
  let f : X × I ≃ (X × J) × T :=
    (Equiv.prodCongr (Equiv.refl X) e).trans (Equiv.prodAssoc X J T).symm
  let B (t : T) := (p:ℂ) • deviation (τ t)
  have hd : deviation σ = (blockDiagonal B).submatrix f f := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change deviation σ (x,i) (y,j) = blockDiagonal B ((x,(e i).1),(e i).2) ((y,(e j).1),(e j).2)
    rw [blockDiagonal_apply',dev_entry]
    split_ifs with hxy ht ht
    · simp only [B,Matrix.smul_apply,smul_eq_mul,dev_entry,if_pos hxy,h,if_pos ht,← Finset.mul_sum]
      ring
    · simp [h,ht]
    · simp [B,dev_entry,hxy]
    · rfl
  change (1/2:ℝ)*WildeQIT.traceNorm (deviation σ) = _
  rw [hd,tr_sub,tr_blocks]
  simp only [B,tr_scale p hp,nonUniformity,deviation,← Finset.mul_sum]
  ring

private theorem dist_relabel {X I J : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (σ : X → Matrix I I ℂ) (τ : X → Matrix J J ℂ)
    (h : ∀ x i j, σ x i j = τ x (e i) (e j)) :
    nonUniformity σ = nonUniformity τ := by
  let f := Equiv.prodCongr (Equiv.refl X) e
  have hd : deviation σ = (deviation τ).submatrix f f := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change deviation σ (x,i) (y,j) = deviation τ (x,e i) (y,e j)
    simp only [dev_entry,h]
  change (1/2:ℝ)*WildeQIT.traceNorm (deviation σ) = (1/2:ℝ)*WildeQIT.traceNorm (deviation τ)
  rw [hd,tr_sub]

private theorem ensemble_entry {W X Y E : Type} [Fintype W] [DecidableEq X] [DecidableEq Y]
    (p : W → ℝ) (v : W → X) (u : W → Y) (ρ : W → Matrix E E ℂ) (x : X) (y z : Y) (i j : E) :
    cqOfEnsemble p v u ρ x (y,i) (z,j) =
      if y = z then ∑ w, if v w = x ∧ u w = y then (p w : ℂ) * ρ w i j else 0 else 0 := by
  classical
  simp only [cqOfEnsemble,Matrix.sum_apply]
  split_ifs with hy
  · subst z
    apply Finset.sum_congr rfl
    intro w _
    by_cases hv : v w = x <;> by_cases hu : u w = y <;>
      simp_all [cproj,Matrix.kroneckerMap_apply]; grind
  · apply Finset.sum_eq_zero
    intro w _
    by_cases hv : v w = x <;> by_cases hu : y = u w <;>
      simp_all [cproj,Matrix.kroneckerMap_apply]; grind

set_option synthInstance.maxSize 2048

-- Separate the public basis, retaining both hash seeds and the complementary hash value in each block.
private theorem split_security {n ℓ : ℕ} (F : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    deltaSec F S = (1/2^n : ℝ) * ∑ θ, deltaSecGiven F S θ := by
  classical
  let e : (((Fin ℓ → Bool) × (Fin n → Basis) × ↥F × ↥F) × ((i : Fin n) → Fin (d i))) ≃
      ((((Fin ℓ → Bool) × ↥F × ↥F) × ((i : Fin n) → Fin (d i))) × (Fin n → Basis)) :=
    { toFun := fun ⟨⟨a,t,f⟩,i⟩ => (((a,f),i),t)
      invFun := fun ⟨⟨⟨a,f⟩,i⟩,t⟩ => ((a,t,f),i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply dist_blocks e _ (by positivity) (secState F S) (secStateGiven F S)
  rintro x ⟨⟨a,t,f⟩,i⟩ ⟨⟨a',t',f'⟩,j⟩
  dsimp only [e,Equiv.coe_fn_mk]
  unfold secState secStateGiven
  rw [ensemble_entry,ensemble_entry]
  by_cases ht : t = t'
  · subst t'
    simp only [if_true,Prod.mk.injEq,true_and]
    by_cases hY : a = a' ∧ f = f'
    · rw [if_pos hY,if_pos hY]
      simp only [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single t]
      · apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro k _
        simp only [true_and]
        split_ifs <;> try simp_all
        ring
      · intro z _ hz
        simp [hz]
      · simp
    · simp [hY]
  · simp [ht]

private abbrev emptyString : Fin 0 → Bool := Fin.elim0

-- Both zero-length syndrome registers have exactly one value.
private theorem erase_syndromes {n ℓ : ℕ} (F : Finset (Hash n ℓ)) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    deltaSecSyn F S (fun _ _ => emptyString) (fun _ _ => emptyString) = deltaSec F S := by
  let e : (((Fin ℓ → Bool) × (Fin n → Basis) × ↥F × ↥F × (Fin 0 → Bool) × (Fin 0 → Bool)) ×
      ((i : Fin n) → Fin (d i))) ≃
      (((Fin ℓ → Bool) × (Fin n → Basis) × ↥F × ↥F) × ((i : Fin n) → Fin (d i))) :=
    { toFun := fun ⟨⟨a,t,f,g,_,_⟩,i⟩ => ((a,t,f,g),i)
      invFun := fun ⟨⟨a,t,f,g⟩,i⟩ => ((a,t,f,g,emptyString,emptyString),i)
      left_inv := fun ⟨⟨a,t,f,g,b,c⟩,i⟩ => by
        simp only; rw [Subsingleton.elim b emptyString,Subsingleton.elim c emptyString]
      right_inv := fun _ => rfl }
  apply dist_relabel e
  rintro x ⟨⟨a,t,f,g,b,c⟩,i⟩ ⟨⟨a',t',f',g',b',c'⟩,j⟩
  unfold secStateSyn secState
  rw [ensemble_entry]
  dsimp only [e,Equiv.coe_fn_mk]
  rw [ensemble_entry]
  have hz (u v : Fin 0 → Bool) : (u = v) ↔ True := iff_true_intro (Subsingleton.elim _ _)
  simp only [Prod.mk.injEq,hz,and_true]

private theorem bb_data (z : Bool) (b : Basis) :
    (bb84 z b)ᴴ = bb84 z b ∧ bb84 z b * bb84 z b = bb84 z b ∧ (bb84 z b).trace = 1 := by
  cases z <;> cases b <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [bb84, Matrix.mul_apply, Fin.sum_univ_two])
    | norm_num [bb84, Matrix.trace, Fin.sum_univ_two]

private theorem pg_range {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) (b : Basis) :
    1/2 ≤ PgBasis S.apply b ∧ PgBasis S.apply b ≤ 1 := by
  classical
  let ρ := fun z => S.apply (bb84 z b)
  have ht (z : Bool) : (ρ z).trace = 1 := by
    simp only [ρ, WildeQIT.QChannel.apply, Matrix.trace_sum, Matrix.trace_mul_cycle (S.K _) (bb84 z b)]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, S.complete, one_mul, (bb_data z b).2.2]
  have hn (z : Bool) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
      0 ≤ (M * ρ z).trace.re := by
    dsimp only [ρ]
    rw [WildeQIT.QChannel.apply, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_nonneg
    intro j _
    let A := S.K j * bb84 z b
    have he : S.K j * bb84 z b * (S.K j)ᴴ = A * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, (bb_data z b).1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bb84 z b), (bb_data z b).2.1]
    rw [he, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact (RCLike.nonneg_iff.mp (hM.conjTranspose_mul_mul_same A).trace_nonneg).1
  let T := fun M : Bool → Matrix (Fin k) (Fin k) ℂ =>
    ∑ z, (M z * ((1/2 : ℂ) • ρ z)).trace.re
  have hub (M : Bool → Matrix (Fin k) (Fin k) ℂ) (hM : IsPOVM M) : T M ≤ 1 := by
    have hsum := hM.2
    rw [Fintype.sum_bool] at hsum
    have h (z : Bool) : (M z * ρ z).trace.re ≤ 1 := by
      have eqn := congrArg (fun A : Matrix (Fin k) (Fin k) ℂ => (A * ρ z).trace.re) hsum
      simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, one_mul, ht, Complex.one_re] at eqn
      cases z <;> linarith [hn false (M true) (hM.1 _), hn true (M false) (hM.1 _)]
    simp [T, Matrix.trace_smul, Complex.mul_re] 
    linarith [h true, h false]
  let M0 := fun z : Bool => if z then (1 : Matrix (Fin k) (Fin k) ℂ) else 0
  have hp : IsPOVM M0 := by
    refine ⟨fun z => ?_, ?_⟩
    · cases z <;> simp [M0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
    · simp [M0]
  have hw : T M0 = 1/2 := by simp [T,M0, Matrix.trace_smul, ht]
  change 1/2 ≤ sSup {p | ∃ M, IsPOVM M ∧ p = T M} ∧ _ ≤ 1
  have mem : (1/2 : ℝ) ∈ {p | ∃ M, IsPOVM M ∧ p = T M} := ⟨M0,hp,hw.symm⟩
  have ub : (1:ℝ) ∈ upperBounds {p | ∃ M, IsPOVM M ∧ p = T M} := by
    rintro p ⟨M,hM,rfl⟩; exact hub M hM
  exact ⟨le_csSup ⟨1,ub⟩ mem,csSup_le ⟨_,mem⟩ ub⟩


private theorem sum_basis {n : ℕ} (b : Basis) (q : Fin n → ℝ)  :
    (∑ θ : Fin n → Basis, ∏ i ∈ indexSet θ b,q i) = ∏ i, (1+q i) := by
  classical
  have hu : (Finset.univ : Finset Basis) = {.plus,.cross} := rfl
  have h1 (i : Fin n) : (∑ t : Basis, if t = b then q i else 1) = 1+q i := by
    cases b <;> simp [hu, add_comm]
  simp_rw [← h1]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp [indexSet,Finset.prod_filter]

private theorem basis_average {n : ℕ} (b : Basis) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (1/2^n : ℝ) * (∑ θ : Fin n → Basis, Real.sqrt (∏ i ∈ indexSet θ b,q i)) ≤
      Real.sqrt ((1/2^n : ℝ) * ∑ θ : Fin n → Basis, ∏ i ∈ indexSet θ b,q i) := by
  classical
  have hu : (Finset.univ : Finset Basis) = {.plus,.cross} := rfl
  have card : Fintype.card Basis = 2 := by rw [Fintype.card,hu]; decide
  let p := fun θ : Fin n → Basis => ∏ i ∈ indexSet θ b,q i
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n → Basis)))
    (fun _ => (1:ℝ)) (fun θ => Real.sqrt (p θ))
  have hp (θ) : 0 ≤ p θ := Finset.prod_nonneg fun i _ => hq i
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (hp _), Fintype.card_fun,card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  apply Real.le_sqrt_of_sq_le
  change ((1/2^n : ℝ) * ∑ θ, Real.sqrt (p θ))^2 ≤ _
  have hp2 : 0 < (2:ℝ)^n := by positivity
  field_simp
  linarith only [h]


theorem solution {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) (h𝓕 : IsTwoUniversal 𝓕) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    deltaSec 𝓕 S = (1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis, deltaSecGiven 𝓕 S θ ∧
    deltaSec 𝓕 S ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
      Real.sqrt (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) ∧
    (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
      Real.sqrt (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
        ∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other) ∧
    (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) * ∑ θ : Fin n → Basis,
        ∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other) =
      (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt ((1 / 2 ^ n : ℝ) *
        ∏ i, (1 + PgBasis (S i).apply (choiceC' S).other)) := by
  have h := syndrome_basis_privacy 𝓕 h𝓕 S (fun _ _ => emptyString) (fun _ _ => emptyString)
  rw [erase_syndromes] at h
  simp only [Nat.cast_zero,add_zero] at h
  refine ⟨split_security 𝓕 S,h,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply basis_average
    intro i
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans (pg_range _ _).1
  · rw [sum_basis]

