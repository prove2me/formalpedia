-- Prove2me | solution 1 for NoisyStorageOT.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:27:42.141073+00:00
-- url     : https://prove2.me/submissions/e432d5ed-ba2e-4a56-922d-e889ac4a19a9

import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal

open NoisyStorageOT Matrix
open scoped MatrixOrder ComplexOrder Kronecker
set_option linter.unusedSectionVars false
noncomputable section
private abbrev Mat (I : Type) := Matrix I I ℂ
private abbrev Word (n : ℕ) := Fin n → Bool

section
variable {I : Type} [Fintype I] [DecidableEq I]
private def pair (A B : Mat I) : ℝ := (A*B).trace.re
private theorem gram {A : Mat I} (h : A.PosSemidef) : ∃ B, Bᴴ*B = A := by
  let B := CFC.sqrt A
  have hb : 0 ≤ B := CFC.sqrt_nonneg _
  exact ⟨B,by rw [hb.posSemidef.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self A h.nonneg⟩
private theorem pair_pos {A B : Mat I} (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ pair A B := by
  obtain ⟨C,rfl⟩ := gram ha
  have h := (RCLike.nonneg_iff.mp (hb.mul_mul_conjTranspose_same C).trace_nonneg).1
  change 0 ≤ (C*B*Cᴴ).trace.re at h
  rwa [trace_mul_cycle] at h
private theorem square_pos {A : Mat I} (h : A.IsHermitian) : 0 ≤ pair A A := by
  have p := (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rwa [h.eq] at p
private theorem pair_cs {A B : Mat I} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    pair A B ^ 2 ≤ pair A A * pair B B := by
  have quadratic (t : ℝ) : 0 ≤ pair A A*(t*t) + (2*pair A B)*t + pair B B := by
    let T := (t:ℂ) • A + B
    have sym : T.IsHermitian := by
      change ((t:ℂ) • A + B)ᴴ = _; simp [ha.eq,hb.eq,T]
    have h := square_pos sym
    simp only [pair,T,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,trace_mul_comm B A] at h
    dsimp only [pair]; nlinarith only [h]
  have h := discrim_le_zero quadratic
  dsimp [discrim] at h
  nlinarith

-- A Hermitian sign operator attaining the trace norm, including on the zero eigenspace.
private theorem norm_sign (A : Mat I) (ha : A.IsHermitian) :
    ∃ U : Mat I, U.IsHermitian ∧ U*U=1 ∧ WildeQIT.traceNorm A = pair U A := by
  classical
  let Φ : (I → ℂ) →+* Mat I := (Unitary.conjStarAlgAut ℂ _ ha.eigenvectorUnitary).toAlgEquiv.toRingEquiv.toRingHom.comp (diagonalRingHom I ℂ)
  let l (i : I) : ℂ := ha.eigenvalues i
  let u (i : I) : ℂ := if 0 ≤ ha.eigenvalues i then 1 else -1
  let v (i : I) : ℂ := ((|ha.eigenvalues i| : ℝ) : ℂ)
  have eig : A = Φ l := ha.spectral_theorem
  have mul : u*l = v := by
    funext i; simp only [Pi.mul_apply,u,l,v]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have sq : u*u = 1 := by funext i; simp only [Pi.mul_apply,u]; split_ifs <;> simp
  have pos : (Φ v).PosSemidef := by
    change (Unitary.conjStarAlgAut ℂ _ _ (diagonal v)).PosSemidef
    rw [Unitary.conjStarAlgAut_apply]
    exact (PosSemidef.diagonal (d := v) (fun i => Complex.zero_le_real.mpr (abs_nonneg _))).mul_mul_conjTranspose_same _
  have sym : (Φ u).IsHermitian := by
    change (Unitary.conjStarAlgAut ℂ _ _ (diagonal u)).IsHermitian
    rw [Unitary.conjStarAlgAut_apply]
    apply isHermitian_mul_mul_conjTranspose
    apply isHermitian_diagonal_iff.mpr
    intro i
    dsimp [u]; split_ifs <;> simp [IsSelfAdjoint]
  refine ⟨Φ u,sym,by rw [← map_mul,sq,map_one],?_⟩
  have root : CFC.sqrt (Aᴴ*A) = Φ v := by
    apply CFC.sqrt_unique _ pos.nonneg
    rw [ha.eq,eig,← map_mul,← map_mul,← mul]
    congr 1
    calc
      _ = (u*u)*(l*l) := by ring
      _ = l*l := by rw [sq,one_mul]
  rw [WildeQIT.traceNorm,root,pair,eig,← map_mul,mul]

private def sand (R A : Mat I) := R * A * R
private theorem sand_sym {R A : Mat I} (hr : R.IsHermitian) (ha : A.IsHermitian) :
    (sand R A).IsHermitian := by simpa only [sand,hr.eq] using isHermitian_mul_mul_conjTranspose R ha
private theorem sand_pos {R A : Mat I} (hr : R.IsHermitian) (ha : A.PosSemidef) :
    (sand R A).PosSemidef := by
  simpa only [sand,hr.eq] using ha.mul_mul_conjTranspose_same R
private theorem pair_sand (R A B : Mat I) : pair (sand R A) B = pair A (sand R B) := by
  dsimp [pair,sand]
  rw [Matrix.mul_assoc R A R, Matrix.mul_assoc R (A*R) B,trace_mul_comm R,Matrix.mul_assoc A R B]
  simp [Matrix.mul_assoc]

private theorem norm_weighted {R W : Mat I} (hr : R.IsHermitian) (hw : W.IsHermitian) :
    WildeQIT.traceNorm (sand R W)^2 ≤ pair (R*R) (R*R) * pair W W := by
  obtain ⟨U,hu,unit,e⟩ := norm_sign _ (sand_sym hr hw)
  have sh := sand_sym hr hu
  rw [e,← pair_sand]
  apply (pair_cs sh hw).trans
  apply mul_le_mul_of_nonneg_right _ (square_pos hw)
  let T := R*R
  have ht : T.IsHermitian := by change (R*R)ᴴ = _; simp [hr.eq,T]
  have h := square_pos ((sand_sym hu ht).sub ht)
  have step : pair (sand U T) (sand U T) = pair T T := by
    rw [pair_sand]
    simp [sand,Matrix.mul_assoc,← Matrix.mul_assoc U U,unit]
  have cross : pair (sand R U) (sand R U) = pair (sand U T) T := by
    calc
      _ = pair U (sand T U) := by rw [pair_sand]; simp only [sand,T,Matrix.mul_assoc]
      _ = _ := by simp only [pair,sand,Matrix.mul_assoc]
  simp only [pair,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re] at h
  rw [trace_mul_comm T (sand U T),show (sand U T * sand U T).trace.re = _ from step] at h
  rw [cross]; change pair (sand U T) T ≤ pair T T
  dsimp [pair] at *; linarith
end

section
variable {I : Type} [Fintype I] [DecidableEq I]
-- Fourth roots of the positive regularization and their inverses in a common eigenbasis.
private theorem weights {A : Mat I} (ha : A.PosSemidef) (t : ℝ) (ht : 0 < t) :
    ∃ R V : Mat I, R.IsHermitian ∧ V.IsHermitian ∧ R*V=1 ∧ V*R=1 ∧
      (R*R)*(R*R) = A + (t:ℂ) • 1 := by
  classical
  let ψ := Unitary.conjStarAlgAut ℂ _ ha.isHermitian.eigenvectorUnitary
  let Φ : (I → ℂ) →+* Mat I := ψ.toAlgEquiv.toRingEquiv.toRingHom.comp (diagonalRingHom I ℂ)
  let l := ha.isHermitian.eigenvalues
  let r (i : I) := Real.sqrt (Real.sqrt (l i+t))
  have pos i : 0 < l i+t := add_pos_of_nonneg_of_pos (ha.eigenvalues_nonneg i) ht
  have rp i : 0 < r i := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (pos i))
  let u (i : I) := (r i : ℂ)
  let v (i : I) := ((r i : ℂ))⁻¹
  have herm (w : I → ℝ) : (Φ (fun i => (w i : ℂ))).IsHermitian := by
    change (Unitary.conjStarAlgAut ℂ _ _ (diagonal _)).IsHermitian
    rw [Unitary.conjStarAlgAut_apply]
    apply isHermitian_mul_mul_conjTranspose
    exact isHermitian_diagonal_iff.mpr fun i => by simp [IsSelfAdjoint]
  have inv : u*v=1 := by
    funext i; change (r i : ℂ)*(r i : ℂ)⁻¹ = 1
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (rp i).ne')
  refine ⟨Φ u,Φ v,herm r,?_,by rw [← map_mul,inv,map_one],by rw [← map_mul,mul_comm,inv,map_one],?_⟩
  · simpa only [Complex.ofReal_inv,v] using herm (fun i => (r i)⁻¹)
  · have sp : A = Φ (fun i => (l i : ℂ)) := ha.isHermitian.spectral_theorem
    have scalar : (t:ℂ) • (1 : Mat I) = Φ (fun _ => (t:ℂ)) := by
      change _ = ψ (diagonal _)
      rw [show diagonal (fun _ : I => (t:ℂ)) = (t:ℂ) • (1 : Mat I) by
        ext i j; by_cases h : i=j <;> simp [h]]
      rw [map_smul,map_one]
    rw [sp,scalar,← map_add,← map_mul,← map_mul]
    congr 1
    funext i
    change ((r i : ℂ)*r i)*((r i : ℂ)*r i) = (l i:ℂ)+t
    norm_cast
    dsimp [r]
    nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg (l i+t)),Real.mul_self_sqrt (pos i).le]

private theorem sand_add (V A B : Mat I) : sand V (A+B) = sand V A + sand V B := by simp [sand,Matrix.mul_add,Matrix.add_mul]
private theorem sand_sum {X : Type} [Fintype X] (V : Mat I) (A : X → Mat I) :
    sand V (∑ x, A x) = ∑ x, sand V (A x) := by simp [sand,Finset.mul_sum,Finset.sum_mul]
private theorem sand_smul (s : ℂ) (V A : Mat I) : sand V (s • A) = s • sand V A := by simp [sand]
private theorem sand_cancel {R V : Mat I} (hl : R*V=1) (hr : V*R=1) (A : Mat I) :
    sand R (sand V A) = A := by
  dsimp [sand]
  calc
    _ = (R*V)*A*(V*R) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hl,hr,one_mul,mul_one]

private theorem psum {X : Type} [Fintype X] (A : X → Mat I) (h : ∀ x, (A x).PosSemidef) :
    (∑ x,A x).PosSemidef := nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (h i).nonneg)

-- Weak duality against the marginal bounds all POVM scores. A sub-POVM can
-- be completed by assigning its positive remainder to a single outcome.
private theorem submeasurement {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (A B : X → Mat I) (hA : ∀ x,(A x).PosSemidef) (hB : ∀ x,(B x).PosSemidef)
    (gap : (1 - ∑ x,B x).PosSemidef) :
    ∑ x,pair (B x) (A x) ≤ guessProb A := by
  classical
  let x₀ := Classical.choice ‹Nonempty X›
  let G := 1 - ∑ x,B x
  let N x := B x + if x = x₀ then G else 0
  have hN : IsPOVM N := by
    constructor
    · intro x; apply (hB x).add; split_ifs
      · exact gap
      · exact PosSemidef.zero
    · simp [N,Finset.sum_add_distrib,G]
  apply le_trans _ (le_csSup (s := {p : ℝ | ∃ M, IsPOVM M ∧ p = ∑ x,pair (M x) (A x)}) ?_
    (show (∑ x,pair (N x) (A x)) ∈ _ from ⟨N,hN,rfl⟩))
  · apply Finset.sum_le_sum
    intro x _
    dsimp [N,pair]
    split_ifs
    · have h := pair_pos gap (hA x)
      simp only [Matrix.add_mul,trace_add,Complex.add_re]; dsimp [pair,G] at h ⊢; linarith
    · simp
  · refine ⟨∑ x,(A x).trace.re,?_⟩
    rintro _ ⟨M,hM,rfl⟩
    apply Finset.sum_le_sum
    intro x _
    have hle : M x ≤ ∑ i,M i := Finset.single_le_sum (f := M) (fun i _ => (hM.1 i).nonneg) (Finset.mem_univ x)
    rw [hM.2] at hle
    have h := pair_pos (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)) (hA x)
    simpa [pair,Matrix.sub_mul,trace_sub] using h

private theorem pg_energy {X D : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype D]
    (A : X → D → Mat I) (hA : ∀ x d, (A x d).PosSemidef)
    (V : Mat I) (hv : V.IsHermitian)
    (gap : (1 - sand (V*V) (∑ x, ∑ d,A x d)).PosSemidef) :
    (∑ x, ∑ d, pair (sand V (A x d)) (sand V (A x d))) ≤ guessProb (fun x => ∑ d,A x d) := by
  classical
  let B (x : X) : Mat I := sand (V*V) (∑ d,A x d)
  have hvv : (V*V).IsHermitian := by change (V*V)ᴴ = _; simp [hv.eq]
  have h := submeasurement (fun x => ∑ d,A x d) B (fun x => psum _ (hA x))
    (fun x => sand_pos hvv (psum _ (hA x))) (by change (1 - ∑ x, sand (V*V) (∑ d,A x d)).PosSemidef; rw [← sand_sum]; exact gap)
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro x _
  have identity (d : D) : pair (sand V (A x d)) (sand V (A x d)) = pair (sand (V*V) (A x d)) (A x d) := by
    calc
      _ = pair (sand V (sand V (A x d))) (A x d) := (pair_sand V _ _).symm
      _ = _ := by simp only [sand,Matrix.mul_assoc]
  simp_rw [identity]
  have sum_pair (L : D → Mat I) (K : Mat I) : pair (∑ d,L d) K = ∑ d,pair (L d) K := by
    simp only [pair,Finset.sum_mul,trace_sum,Complex.re_sum]
  have pair_sum (L : D → Mat I) (K : Mat I) : pair K (∑ d,L d) = ∑ d,pair K (L d) := by
    simp only [pair,Finset.mul_sum,trace_sum,Complex.re_sum]
  change _ ≤ pair (sand (V*V) (∑ d,A x d)) (∑ d,A x d)
  rw [sand_sum,sum_pair]
  apply Finset.sum_le_sum
  intro d _
  rw [pair_sum]
  exact Finset.single_le_sum (f := fun e => pair (sand (V*V) (A x d)) (A x e))
    (fun e _ => pair_pos (sand_pos hvv (hA x d)) (hA x e)) (Finset.mem_univ d)
end

private def coeff {X Y : Type} [Fintype Y] [DecidableEq Y] (f : X → Y) (y : Y) (x : X) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ - if f x=y then 1 else 0

private def centered {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (y : Y) (A : X → Mat I) : Mat I := ∑ x, ((coeff f y x:ℝ):ℂ) • A x

private theorem coeff_sum {X Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X → Y) (x w : X) :
    ∑ y, coeff f y x * coeff f y w =
      (if f x = f w then 1 else 0) - (Fintype.card Y : ℝ)⁻¹ := by
  classical
  let c := (Fintype.card Y : ℝ)⁻¹
  have card : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (y : Y) : coeff f y x * coeff f y w =
      c*c - (if f x=y then c else 0) - (if f w=y then c else 0) +
      (if f x=y then (if f x=f w then 1 else 0) else 0) := by
    dsimp [coeff,c]
    split_ifs <;> grind
  simp_rw [h]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,c,card]
  ring

private theorem collision_count {n ℓ : ℕ} (F : Finset (Hash n ℓ)) (x w : Word n) :
    (∑ f : ↥F, if f.val x = f.val w then (1:ℝ) else 0) =
       ((F.filter fun f => f x=f w).card : ℝ) := by
  classical
  change (∑ f ∈ F.attach, _) = _
  rw [Finset.sum_attach F (fun f => if f x = f w then (1:ℝ) else 0)]
  simp

-- For different inputs the averaged coefficient product is nonpositive by two-universality.
private theorem energy {n ℓ : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (F : Finset (Hash n ℓ)) (hf : IsTwoUniversal F) (A : Word n → Mat I)
    (ha : ∀ x, (A x).PosSemidef) :
    (∑ f : ↥F, ∑ y, pair (centered f.val y A) (centered f.val y A)) ≤
      (F.card:ℝ) * ∑ x,pair (A x) (A x) := by
  classical
  let C (x w : Word n) := ∑ f : ↥F, ∑ y, coeff f.val y x * coeff f.val y w
  have hc (x w : Word n) : C x w =
      ((F.filter fun f => f x=f w).card:ℝ) - (F.card:ℝ) * ((2:ℝ)^ℓ)⁻¹ := by
    simp only [C,coeff_sum,Finset.sum_sub_distrib,collision_count,Finset.sum_const,
      Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Word,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have off (x w : Word n) (ne : x ≠ w) : C x w ≤ 0 := by
    have h := hf.2 x w ne
    rw [div_le_iff₀ (by exact_mod_cast hf.1.card_pos)] at h
    rw [hc,sub_nonpos]
    simpa [one_div,mul_comm] using h
  have diag (x : Word n) : C x x ≤ F.card := by
    rw [hc]; simp
  have expand (f : ↥F) (y : Word ℓ) : pair (centered f.val y A) (centered f.val y A) =
      ∑ x, ∑ w, (coeff f.val y x * coeff f.val y w) * pair (A x) (A w) := by
    simp only [centered,pair,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum,
      Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro w _
    rw [trace_mul_comm (A w) (A x)]
  calc
    _ = ∑ x, ∑ w, C x w * pair (A x) (A w) := by
      simp_rw [expand]
      simp only [C,Finset.sum_mul]
      conv_lhs => enter [2,f]; rw [Finset.sum_comm]; enter [2,x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ ≤ ∑ x, ∑ w, if w = x then (F.card:ℝ)*pair (A x) (A x) else 0 := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro w _
      split_ifs with eq
      · subst w; exact mul_le_mul_of_nonneg_right (diag x) (pair_pos (ha _) (ha _))
      · exact mul_nonpos_of_nonpos_of_nonneg (off x w (Ne.symm eq)) (pair_pos (ha _) (ha _))
    _ = _ := by simp [Finset.mul_sum]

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

private def bin {X Y I : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (A : X → Mat I) (y : Y) :=
  ∑ x, if f x=y then A x else 0

private theorem bin_distance {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    (f : X → Y) (A : X → Mat I) :
    nonUniformity (bin f A) = (1/2:ℝ)*∑ y,WildeQIT.traceNorm (centered f y A) := by
  classical
  let e := Equiv.prodComm Y I
  have marginal : ∑ y,bin f A y = ∑ x,A x := by
    unfold bin; rw [Finset.sum_comm]; simp
  have h : deviation (bin f A) = (blockDiagonal fun y => centered f y A).submatrix e e := by
    ext ⟨y,i⟩ ⟨z,j⟩
    change deviation (bin f A) (y,i) (z,j) = blockDiagonal (fun y => centered f y A) (i,y) (j,z)
    rw [dev_entry,blockDiagonal_apply']
    split_ifs
    · rw [← Matrix.sum_apply,marginal]
      simp only [centered,bin,Matrix.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : f x=y <;> simp [coeff,hx,sub_mul]
    · rfl
  change (1/2:ℝ)*WildeQIT.traceNorm (deviation _) = _
  rw [h,tr_sub,tr_blocks]

private theorem hashed_dist {n ℓ : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (F : Finset (Hash n ℓ)) (A : Word n → Mat I) :
    nonUniformity (hashedState F A) = (F.card:ℝ)⁻¹ * ∑ f : ↥F, nonUniformity (bin f.val A) := by
  apply dist_blocks (Equiv.prodComm _ _) _ (by positivity)
  rintro y ⟨f,i⟩ ⟨g,j⟩
  change hashedState F A y (f,i) (g,j) = if f=g then Complex.ofReal ((F.card:ℝ)⁻¹)*bin f.val A y i j else 0
  rw [hashedState,ensemble_entry]
  split_ifs
  · simp only [Fintype.sum_prod_type,bin,Matrix.sum_apply,Finset.mul_sum]
    rw [Finset.sum_eq_single f]
    · apply Finset.sum_congr rfl
      intro x _
      by_cases h : f.val x=y <;> simp [h]
    · intro z _ hz; simp [hz]
    · simp
  · rfl

private theorem side_dist {n ℓ : ℕ} {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (F : Finset (Hash n ℓ)) (A : Word n → D → Mat I) :
    nonUniformity (hashedStateSide F A) = (F.card:ℝ)⁻¹ *
      ∑ f : ↥F, ∑ d, nonUniformity (bin f.val (fun x => A x d)) := by
  classical
  rw [← Fintype.sum_prod_type (fun p : ↥F × D => nonUniformity (bin p.1.val (fun x => A x p.2)))]
  apply dist_blocks (Equiv.prodComm _ _) _ (by positivity)
  rintro y ⟨⟨f,d⟩,i⟩ ⟨⟨g,e⟩,j⟩
  change hashedStateSide F A y ((f,d),i) ((g,e),j) = if (f,d)=(g,e) then
    Complex.ofReal ((F.card:ℝ)⁻¹)*bin f.val (fun x => A x d) y i j else 0
  rw [hashedStateSide,ensemble_entry]
  split_ifs
  · simp only [Fintype.sum_prod_type,Prod.mk.injEq,bin,Matrix.sum_apply,Finset.mul_sum]
    rw [Finset.sum_eq_single f]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single d]
      · by_cases h : f.val x=y <;> simp [h]
      · intro z _ hz; simp [hz]
      · simp
    · intro z _ hz; simp [hz]
    · simp
  · rfl

private theorem square_total {Z : Type} [Fintype Z] (f : Z → ℝ) :
    (∑ z,f z)^2 ≤ Fintype.card Z * ∑ z,f z^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Z)) (fun _ => (1:ℝ)) f
  simpa using h

private theorem middle {n ℓ : ℕ} {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (F : Finset (Hash n ℓ)) (hf : IsTwoUniversal F) (A : Word n → D → Mat I)
    (hA : ∀ x d, (A x d).PosSemidef) (ht : (∑ x, ∑ d,A x d).trace = 1) :
    (F.card:ℝ)⁻¹ * (∑ f : ↥F, ∑ d, nonUniformity (bin f.val (fun x => A x d))) ≤
      (1/2:ℝ) * Real.sqrt ((Fintype.card D:ℝ) * 2^ℓ) * Real.sqrt (guessProb (fun x => ∑ d,A x d)) := by
  classical
  let S := ∑ x, ∑ d,A x d
  let P := guessProb (fun x => ∑ d,A x d)
  let E (f : ↥F) (d : D) (y : Word ℓ) := centered f.val y (fun x => A x d)
  let N (f : ↥F) (d : D) (y : Word ℓ) := WildeQIT.traceNorm (E f d y)
  let L := ∑ f, ∑ d, ∑ y,N f d y
  let K : ℝ := F.card * (Fintype.card D:ℝ) * 2^ℓ
  have kpos : 0 ≤ K := by dsimp [K]; positivity
  have sp : S.PosSemidef := psum _ fun x => psum _ (hA x)
  have step (t : ℝ) (htp : 0 < t) :
      L^2 ≤ K * ((1+t*(Fintype.card I:ℝ)) * ((F.card:ℝ)*P)) := by
    obtain ⟨R,V,rh,vh,rv,vr,root⟩ := weights sp t htp
    let V₂ := V*V
    let R₂ := R*R
    have hvr : V₂*R₂ = 1 := by
      calc
        _ = V*(V*R)*R := by dsimp [V₂,R₂]; simp [Matrix.mul_assoc]
        _ = _ := by rw [vr,mul_one,vr]
    have hrv : R₂*V₂ = 1 := by
      calc
        _ = R*(R*V)*V := by dsimp [V₂,R₂]; simp [Matrix.mul_assoc]
        _ = _ := by rw [rv,mul_one,rv]
    have gap : (1 - sand V₂ S).PosSemidef := by
      have norm : sand V₂ (S+(t:ℂ) • 1) = 1 := by
        rw [← root]
        change V₂ * (R₂*R₂) * V₂ = 1
        calc
          _ = (V₂*R₂)*(R₂*V₂) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hvr,hrv,one_mul]
      rw [sand_add] at norm
      rw [← norm,add_sub_cancel_left]
      have hv₂ : V₂.IsHermitian := by change (V*V)ᴴ = _; simp [vh.eq,V₂]
      exact sand_pos hv₂ (PosSemidef.one.smul (Complex.zero_le_real.mpr htp.le))
    have pg := pg_energy A hA V vh gap
    let B (x : Word n) (d : D) := sand V (A x d)
    let W (f : ↥F) (d : D) (y : Word ℓ) := centered f.val y (fun x => B x d)
    have be x d : (B x d).PosSemidef := sand_pos vh (hA x d)
    have form (f : ↥F) d y : sand R (W f d y) = E f d y := by
      dsimp only [W,E,centered,B]
      rw [sand_sum]
      simp_rw [sand_smul,sand_cancel rv vr]
    have sym (f : ↥F) d y : (W f d y).IsHermitian := by
      change (∑ x, ((coeff f.val y x:ℝ):ℂ) • B x d)ᴴ = _
      simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
        fun x => (be x d).isHermitian.eq]
      rfl
    have traceWeight : pair R₂ R₂ = 1 + t*(Fintype.card I:ℝ) := by
      change ((R*R)*(R*R)).trace.re = _
      rw [root,trace_add,ht,trace_smul,trace_one]
      simp [Complex.mul_re]
    have pt (f : ↥F) d y : N f d y^2 ≤ (1 + t*(Fintype.card I:ℝ)) * pair (W f d y) (W f d y) := by
      dsimp only [N]; rw [← form,← traceWeight]; exact norm_weighted rh (sym f d y)
    have en : (∑ f, ∑ d, ∑ y,pair (W f d y) (W f d y)) ≤ F.card * P := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ d, (F.card:ℝ) * ∑ x,pair (B x d) (B x d) := Finset.sum_le_sum fun d _ =>
          energy F hf (fun x => B x d) (fun x => be x d)
        _ = F.card * (∑ x, ∑ d,pair (B x d) (B x d)) := by rw [← Finset.mul_sum,Finset.sum_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left pg (Nat.cast_nonneg _)
    have total := square_total (fun z : ↥F × D × Word ℓ => N z.1 z.2.1 z.2.2)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_coe,Word,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc] at total
    apply total.trans
    apply mul_le_mul_of_nonneg_left _ kpos
    calc
      _ ≤ ∑ f, ∑ d, ∑ y,(1+t*(Fintype.card I:ℝ))*pair (W f d y) (W f d y) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun y _ => pt f d y
      _ = _ * (∑ f, ∑ d, ∑ y,pair (W f d y) (W f d y)) := by simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left en (by positivity)
  -- The trace bound holds for every positive regularization. Take its scalar limit.
  have vanish : L^2 ≤ K * ((F.card:ℝ)*P) := by
    let f (t : ℝ) := K * ((1+t*(Fintype.card I:ℝ))*((F.card:ℝ)*P))
    have con : Continuous f := by dsimp [f]; fun_prop
    have h : L^2 ≤ f 0 := ge_of_tendsto (con.continuousWithinAt (s := Set.Ioi 0))
      (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => step t ht))
    simpa [f] using h
  have cpos : (0:ℝ) < F.card := by exact_mod_cast hf.1.card_pos
  let size : ℝ := (Fintype.card D:ℝ) * 2^ℓ
  have nonneg : 0 ≤ size := by dsimp [size]; positivity
  have ppos : 0 ≤ P := by
    have h := submeasurement (fun x => ∑ d,A x d) (fun _ => 0) (fun x => psum _ (hA x))
      (fun _ => PosSemidef.zero) (by simp [PosSemidef.one])
    simpa [pair,P] using h
  have limit : L ≤ F.card * (Real.sqrt size * Real.sqrt P) := by
    have h : L^2 ≤ ((F.card:ℝ)*(Real.sqrt size * Real.sqrt P))^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt nonneg,Real.sq_sqrt ppos]
      dsimp [K,size] at vanish ⊢; linarith only [show K * ((F.card:ℝ)*P) =
        (F.card:ℝ)^2 * (size * P) by dsimp [K,size]; ring,vanish]
    exact le_of_sq_le_sq h (by positivity)
  have fin : (F.card:ℝ)⁻¹ * L ≤ Real.sqrt size * Real.sqrt P := by
    rw [inv_mul_le_iff₀ cpos]
    exact limit
  simp_rw [bin_distance]
  change (F.card:ℝ)⁻¹ * (∑ f, ∑ d,(1/2:ℝ)* ∑ y,N f d y) ≤ _
  simp only [← Finset.mul_sum]
  change (F.card:ℝ)⁻¹ * ((1/2:ℝ)*L) ≤ (1/2:ℝ)*Real.sqrt size*Real.sqrt P
  linarith only [fin]

private theorem prefactor (ℓ k : ℕ) :
    (1/2:ℝ)*Real.sqrt ((2:ℝ)^k * 2^ℓ) = (2:ℝ)^(((ℓ:ℝ)+k)/2-1) := by
  rw [← pow_add,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    Real.rpow_sub (by norm_num : 0 < (2:ℝ)),Real.rpow_one]
  push_cast
  rw [show ((k:ℝ)+ℓ)*(1/2) = (ℓ+k)/2 by ring]
  ring


theorem solution {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) (h𝓕 : IsTwoUniversal 𝓕) :
    (∀ {E : Type} [Fintype E] [DecidableEq E] (σ : (Fin n → Bool) → Matrix E E ℂ),
      IsCQState σ →
        nonUniformity (hashedState 𝓕 σ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * Real.sqrt (guessProb σ)) ∧
    (∀ (k : ℕ) {E : Type} [Fintype E] [DecidableEq E]
      (ρ : (Fin n → Bool) → (Fin k → Bool) → Matrix E E ℂ),
      IsCQState (fun p : (Fin n → Bool) × (Fin k → Bool) => ρ p.1 p.2) →
        nonUniformity (hashedStateSide 𝓕 ρ) ≤
          (2 : ℝ) ^ (((ℓ : ℝ) + (k : ℝ)) / 2 - 1) *
            Real.sqrt (guessProb (fun x => ∑ δ, ρ x δ))) := by

  constructor
  · intro E _ _ σ hσ
    have tr : (∑ x, ∑ _u : Unit, σ x).trace = 1 := by simpa [trace_sum] using hσ.2
    have h := middle 𝓕 h𝓕 (fun x (_ : Unit) => σ x) (fun x _ => hσ.1 x) tr
    rw [hashed_dist]
    have e : (1/2:ℝ)*Real.sqrt ((2:ℝ)^ℓ) = (2:ℝ)^((ℓ:ℝ)/2-1) := by
      simpa using prefactor ℓ 0
    rw [← e]; simpa using h
  · intro k E _ _ ρ hρ
    have tr : (∑ x, ∑ d,ρ x d).trace = 1 := by
      simpa only [trace_sum,Fintype.sum_prod_type] using hρ.2
    have h := middle 𝓕 h𝓕 ρ (fun x d => hρ.1 (x,d)) tr
    rw [side_dist]
    simpa only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      prefactor] using h
