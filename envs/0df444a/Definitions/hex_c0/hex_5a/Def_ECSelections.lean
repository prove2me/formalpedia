-- Prove2me | Definitions.hex_c0.hex_5a.Def_ECSelections
-- name    : ECSelections
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:18:14.256177+00:00
-- url     : https://prove2.me/theorems/c05ad465-7dc4-59ed-ac6f-6d47f3d40977
-- title:
--   The channel that retains a random subsystem
-- statement:
--   Conditioning on the public choice of subsystem writes the output entropy as the entropy of that choice plus the mean retained entropy. Tensor powers give the same decomposition over all choice strings, even if the input is entangled across uses.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.2, pp. 13–14.

import Definitions.hex_96.hex_a8.Def_ECNoise

-- EntanglementCost.Binary.Selection
/-! The first channel chooses an actual tensor factor and reports its label. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Nonadditivity Channels
open scoped Classical Matrix Kronecker

abbrev Kept (b : ℕ) (i : Block) := Fin (2^bits b i)
abbrev Rest (b : ℕ) (i : Block) := Fin (2^(5*b-bits b i))
abbrev Output (b : ℕ) := Σ i, Kept b i
abbrev Lost (b : ℕ) := Σ i, Rest b i

def law : Block → ℝ := Sum.elim (fun _ => 1/4) (fun _ => 1/12)

theorem law_total : ∑ i, law i = 1 := by
  rw [Fintype.sum_sum_type]
  norm_num [law]

theorem law_pos (i : Block) : 0 < law i := by cases i <;> norm_num [law]

variable {b : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K (Labels b)}

structure Factors (P : Paulis B d) where
  A : ∀ i, Matrix (Kept b i × Rest b i) d ℂ
  iso : ∀ i, (A i)ᴴ * A i = 1
  onto : ∀ i, A i * (A i)ᴴ = 1
  localObs : ∀ i (X : Matrix (Kept b i) (Kept b i) ℂ),
    (A i)ᴴ * (X ⊗ₖ (1:Matrix (Rest b i) (Rest b i) ℂ)) * A i ∈ localSpan P (blockSpace b i)

variable {P : Paulis B d} (A : Factors P)

def branch (i : Block) := flaggedSlice (A.A i) (includeFlag (Kept b) i) (Real.sqrt (law i):ℂ)

theorem branch_action (i : Block) (C : Matrix (Output b) (Output b) ℂ) :
    observable (branch A i) C =
      (law i:ℂ) • ((A.A i)ᴴ * (((includeFlag (Kept b) i)ᴴ * C * includeFlag (Kept b) i)
        ⊗ₖ (1:Matrix (Rest b i) (Rest b i) ℂ)) * A.A i) := by
  unfold branch
  rw [pullback,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (law_pos i).le]

theorem complete (i : Block) :
    ∑ k, (branch A i k)ᴴ * branch A i k = (law i:ℂ) • (1:Matrix d d ℂ) := by
  have eq := branch_action A i 1
  rw [Matrix.mul_one,flag_iso,Matrix.one_kronecker_one,Matrix.mul_one,A.iso] at eq
  simpa only [observable,Matrix.mul_one] using eq

def selection : KrausChannel d (Output b) (Lost b) where
  kraus k := branch A k.1 k.2
  complete := by
    rw [Fintype.sum_sigma]
    simp only [complete,← sum_smul,← Complex.ofReal_sum,law_total,Complex.ofReal_one,one_smul]

theorem selection_local : LocalBranches P (selection A) := by
  intro i C
  change observable (branch A i) C ∈ _
  rw [branch_action]
  have eq : {v : Labels b | blocks v ⊆ {i}} = (blockSpace b i : Set (Labels b)) :=
    Set.ext fun v => (block_mem i v).symm
  rw [eq]
  exact Submodule.smul_mem _ _ (A.localObs _ _)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BasisBound
/-! A common orthonormal basis with a rank bound for each column. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels
open scoped Classical Matrix
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ}
  {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d}

def BasisBound (A : Factors P) (U : Seeds b → Seeds b → unitary (Matrix d d ℂ)) : Prop :=
  ∃ V : unitary (Matrix (d × d) (d × d) ℂ), ∀ j,
    (((selection A).tensor (noise U)).output (column V j)).matrix.rank ≤ 2^(10*b+30)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Registers
/-! Simultaneous choice of all eight tensor decompositions and their sizes. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical Matrix
variable {b : ℕ}

theorem bits_le (b : ℕ) (i : Block) : bits b i ≤ b := by cases i <;> simp [bits]; omega

theorem input_product (b : ℕ) (i : Block) :
    Fintype.card (Kept b i) * Fintype.card (Rest b i) = 2^(5*b) := by
  have := bits_le b i
  rw [Fintype.card_fin,Fintype.card_fin,← pow_add, Nat.add_sub_of_le (by omega)]

theorem output_size (hb : 6 ≤ b) : Fintype.card (Output b) ≤ 2^(b+2) := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  have card (i : Block) : Fintype.card (Kept b i) = 2^bits b i := Fintype.card_fin _
  simp_rw [card]
  simp [bits]
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show b/2+2 ≤ b by omega)
  rw [pow_add] at h
  rw [pow_add]
  omega

theorem lost_size (even : Even b) : Fintype.card (Lost b) ≤ 2^(9*b/2+3) := by
  rw [Fintype.card_sigma]
  have h (i : Block) : Fintype.card (Rest b i) ≤ 2^(9*b/2) := by
    rw [Fintype.card_fin]
    apply Nat.pow_le_pow_right (by decide)
    obtain ⟨k,hk⟩ := even
    cases i <;> simp only [bits,Sum.elim_inl,Sum.elim_inr] <;> omega
  refine (sum_le_sum (s:=univ) fun i _ => h i).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul,show Fintype.card Block = 2^3 by simp [Block],
    ← pow_add,add_comm]

theorem factors {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (even : Even b) (D : Controls b) (J : LinearMap.BilinForm K (Space b))
    (L : Parities b) (h : Fin 6 → Auto (Space b))
    (dn : ∀ k, (D k).Nondegenerate) (da : ∀ k, (D k).IsAlt)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0)
    (P : Paulis (commutation D J L h) d) : Nonempty (Factors P) := by
  have dim := hilbert_size P
  have each (i : Block) := factor (e:=Kept b i) (g:=Rest b i) (commutation_alt D J L h da ja)
    (commutation_nd D J L h da ja dn jn) P (blockSpace b i) (block_nd D J L h dn da jn ja iso i)
    (by rw [block_size even,Fintype.card_fin]) (dim.trans (input_product b i).symm)
  choose A ha ha' loc using each
  exact ⟨⟨A,ha,ha',loc⟩⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Selected
/-! A single realization of both channels, including their common input basis. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels
open scoped Classical Matrix
variable {b : ℕ}

theorem selected_pair (hb : 6 ≤ b) (even : Even b) (D : Controls b)
    (J : LinearMap.BilinForm K (Space b)) (L : Parities b)
    (dn : ∀ k, (D k).Nondegenerate) (da : ∀ k, (D k).IsAlt)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) :
    ∃ (h : Fin 6 → Auto (Space b)) (R : Submodule K (Labels b))
      (P : Paulis (commutation D J L h) R)
      (U : Seeds b → Seeds b → unitary (Matrix R R ℂ)) (A : Factors P),
    Companion P U ∧ LocalBranches P (selection A) ∧
    Fintype.card (Output b) ≤ 2^(b+2) ∧ Fintype.card (Lost b) ≤ 2^(9*b/2+3) ∧
    BasisBound A U := by
  obtain ⟨h,R,P,U,comp⟩ := second_channel hb even D J L dn da jn ja iso
  obtain ⟨A⟩ := factors even D J L h dn da jn ja iso P
  exact ⟨h,R,P,U,A,comp,selection_local A,output_size hb,lost_size even,
    joint_rank (E:=Rest b) even P U comp (selection A) (selection_local A)
      (fun i => Fintype.card_fin _)⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Kept
/-! A normalized channel for one retained factor, before attaching any flag. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels Entropy StateEnsembles Finset
open scoped Matrix Kronecker
variable {d a e : Type} [Fintype d] [Fintype a] [Fintype e] [DecidableEq d]
  [DecidableEq a] [DecidableEq e]

def retain (A : Matrix (a × e) d ℂ) (h : Aᴴ * A = 1) : KrausChannel d a e where
  kraus := sliceK A
  complete := by
    have eq := slice_observable A 1
    rw [Matrix.one_kronecker_one,Matrix.mul_one,h] at eq
    simpa only [observable,Matrix.mul_one] using eq

omit [Fintype a] [DecidableEq d] in
theorem slices_onto (A : Matrix (a × e) d ℂ) (h : A * Aᴴ = 1) :
    ∑ k, sliceK A k * (sliceK A k)ᴴ = (Fintype.card e:ℂ) • (1:Matrix a a ℂ) := by
  ext x y
  have hk (k : e) : (sliceK A k * (sliceK A k)ᴴ) x y =
      (1:Matrix a a ℂ) x y := by
    change (A * Aᴴ) (x,k) (y,k) = _
    simp [h,Matrix.one_apply]
  simp only [Matrix.sum_apply,hk,sum_const,card_univ,nsmul_eq_mul,Matrix.smul_apply,smul_eq_mul]

theorem retain_mixed [Nonempty d] [Nonempty a] [Nonempty e] (A : Matrix (a × e) d ℂ)
    (h : Aᴴ * A = 1) (onto : A * Aᴴ = 1)
    (dim : Fintype.card d = Fintype.card a * Fintype.card e) :
    (retain A h).output (maximallyMixed d) = maximallyMixed a := by
  apply DensityMatrix.ext
  simp only [KrausChannel.output_matrix,KrausChannel.map,retain,maximallyMixed,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,← smul_sum,slices_onto A onto,smul_smul]
  congr 1
  push_cast [dim]
  field_simp

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.DirectSum
/-! Entropy of a classical flag with a different Hilbert space in each branch. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Finset
open scoped Matrix ComplexOrder
variable {I : Type} {O : I → Type} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)]

omit [DecidableEq I] [∀ i, DecidableEq (O i)] in
theorem shannon_sigma (p : I → ℝ) (q : ∀ i, O i → ℝ) (total : ∀ i, ∑ j, q i j = 1) :
    shannon (fun x : Sigma O => p x.1 * q x.1 x.2) =
      shannon p + ∑ i, p i * shannon (q i) := by
  simp only [shannon,Fintype.sum_sigma,mul_log_mul,sum_add_distrib,← mul_sum,
    total,mul_one,mul_neg,sum_neg_distrib,neg_add]

theorem entropy_sigma (p : I → ℝ) (s : ∀ i, DensityMatrix (O i))
    (τ : DensityMatrix (Sigma O))
    (decomp : τ.matrix = Matrix.blockDiagonal' fun i => (p i:ℂ) • (s i).matrix) :
    τ.vonNeumann = shannon p + ∑ i, p i * (s i).vonNeumann := by
  let U (i : I) := (s i).positive.isHermitian.eigenvectorUnitary
  let M (i : I) := (U i : Matrix (O i) (O i) ℂ)
  have iso : Matrix.blockDiagonal' M ∈ unitary (Matrix (Sigma O) (Sigma O) ℂ) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    have iden (i : I) : (M i)ᴴ * M i = 1 := (U i).property.1
    simp only [iden]
    exact Matrix.blockDiagonal'_one
  let V : unitary (Matrix (Sigma O) (Sigma O) ℂ) := ⟨_,iso⟩
  refine Eq.trans (τ.entropy_eq_shannon_of_diagonalization
    (fun x : Sigma O => p x.1 * (s x.1).weights x.2) V ?_)
    (shannon_sigma p (fun i => (s i).weights) (fun i => (s i).weights_sum))
  let v (i : I) (j : O i) : ℂ := ↑(p i * (s i).weights j)
  change τ.matrix = Matrix.blockDiagonal' M * Matrix.diagonal (fun x => v x.1 x.2) *
    (Matrix.blockDiagonal' M)ᴴ
  rw [decomp,← Matrix.blockDiagonal'_diagonal v,Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
  congr 1
  funext i
  have spec : (s i).matrix = M i * Matrix.diagonal (fun j => ((s i).weights j:ℂ)) * (M i)ᴴ :=
    (s i).positive.isHermitian.spectral_theorem
  have eq : v i = (p i:ℂ) • (fun j => ((s i).weights j:ℂ)) := by ext j; simp [v]
  rw [spec,eq,Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Fibres
/-! The public and private copies of a flag give an exact direct sum. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Matrix Classical
variable {I d : Type} {O E : I → Type} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)] [∀ i, Fintype (E i)]
  [Fintype d] [DecidableEq d]

omit [Fintype I] [Fintype d] [DecidableEq d] in
theorem include_same (i : I) (M : Matrix (O i) d ℂ) (x : O i) (y : d) :
    (includeFlag O i * M) ⟨i,x⟩ y = M x y := by
  simp [includeFlag,Matrix.mul_apply]

omit [Fintype I] [Fintype d] [DecidableEq d] [∀ i, DecidableEq (O i)] in
theorem include_other {i j : I} (h : i ≠ j) (M : Matrix (O i) d ℂ) (x : O j) (y : d) :
    (includeFlag O i * M) ⟨j,x⟩ y = 0 := by
  simp [includeFlag,Matrix.mul_apply,h.symm]

private theorem sandwich {a t : Type} [Fintype t] (M : Matrix a t ℂ)
    (X : Matrix t t ℂ) (x y : a) :
    (M * X * Mᴴ) x y = ∑ i, ∑ j, M x j * X j i * star (M y i) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]

theorem matrix_fibres (T : KrausChannel d (Sigma O) (Sigma E)) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (S : ∀ i, KrausChannel d (O i) (E i))
    (eq : ∀ i k, T.kraus ⟨i,k⟩ = (Real.sqrt (p i):ℂ) • (includeFlag O i * (S i).kraus k))
    (ρ : DensityMatrix d) :
    (T.output ρ).matrix = Matrix.blockDiagonal' fun i => (p i:ℂ) • ((S i).output ρ).matrix := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  simp only [KrausChannel.output_matrix,KrausChannel.map,Matrix.sum_apply,Fintype.sum_sigma,eq]
  rw [sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [sandwich,Matrix.smul_apply,smul_eq_mul,
        include_same,star_mul',Complex.star_def,Complex.conj_ofReal]
      have sq : (Real.sqrt (p i):ℂ) * (Real.sqrt (p i):ℂ) = (p i:ℂ) := by
        rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hp i)]
      simp only [mul_sum]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      rw [← sq]
      ring
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      simp only [sandwich,Matrix.smul_apply,include_other hij,smul_zero,star_zero,mul_zero,sum_const_zero]
  · intro k _ hk
    simp only [sandwich,Matrix.smul_apply,include_other hk,smul_zero,zero_mul,sum_const_zero]
  · simp

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.SelectedEntropy
/-! The entropy of the first channel separates into the flag and the retained subsystem. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels StateEnsembles Finset
open scoped Classical Matrix
variable {b : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d} (A : Factors P)

theorem selection_entropy (ρ : DensityMatrix d) :
    ((selection A).output ρ).vonNeumann = shannon law +
      ∑ i, law i * ((retain (A.A i) (A.iso i)).output ρ).vonNeumann :=
  entropy_sigma law _ _ (matrix_fibres (selection A) law (fun i => (law_pos i).le)
    (fun i => retain (A.A i) (A.iso i)) (fun _ _ => rfl) ρ)

theorem mean_log_size (even : Even b) :
    ∑ i, law i * Real.log (Fintype.card (Kept b i)) =
      3*(b:ℝ)/4 * Real.log 2 := by
  have card (i : Block) : Real.log (Fintype.card (Kept b i)) = bits b i * Real.log 2 := by
    rw [show Fintype.card (Kept b i) = _ from Fintype.card_fin _,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  simp_rw [card]
  rw [Fintype.sum_sum_type]
  obtain ⟨k,hk⟩ := even
  simp [law,bits,hk,show (k+k)/2 = k by omega]
  ring

theorem selection_mixed [Nonempty d] (even : Even b) :
    ((selection A).output (maximallyMixed d)).vonNeumann =
      shannon law + 3*(b:ℝ)/4 * Real.log 2 := by
  rw [selection_entropy,← mean_log_size even]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [retain_mixed _ _ (A.onto i) ((hilbert_size P).trans (input_product b i).symm),
    maximallyMixed_entropy]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Parallel
/-! The channel for a fixed string of choices on an arbitrary joint input. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset RegularizedHolevo
open scoped Matrix Classical

variable {I d : Type} [Fintype I] [DecidableEq I] {O E : I → Type}
  [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)] [∀ i, Fintype (E i)]
  [Fintype d] [DecidableEq d]

def parallel (S : ∀ i, KrausChannel d (O i) (E i)) :
    KrausChannel (I → d) (∀ i, O i) (∀ i, E i) where
  kraus k := Matrix.of fun x y => ∏ i, (S i).kraus (k i) (x i) (y i)
  complete := by
    ext x y
    have h (i : I) : ∑ k, ∑ z, star ((S i).kraus k z (x i)) * (S i).kraus k z (y i) =
        if x i = y i then 1 else 0 := by
      simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
        using congrArg (fun M : Matrix d d ℂ => M (x i) (y i)) (S i).complete
    let f (i : I) (k : E i) (z : O i) :=
      star ((S i).kraus k z (x i)) * (S i).kraus k z (y i)
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      star_prod,← prod_mul_distrib]
    trans ∏ i, ∑ k, ∑ z, f i k z
    · rw [Fintype.prod_sum (fun i k => ∑ z, f i k z)]
      exact sum_congr rfl fun k _ => (Fintype.prod_sum (fun i z => f i (k i) z)).symm
    · simp only [f,h,Fintype.prod_ite_zero,prod_const_one,Matrix.one_apply,funext_iff]

def gather {F : Type} (O : F → Type) (n : ℕ) :
    PositiveTensorIndex (Sigma O) n ≃ Σ f : Fin (n+1) → F, ∀ i, O (f i) :=
  (TensorFlags.tuple (Sigma O) n).trans
    { toFun := fun x => ⟨fun i => (x i).1,fun i => (x i).2⟩
      invFun := fun x i => ⟨x.1 i,x.2 i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem gather_at {F : Type} (O : F → Type) (n : ℕ) (f : Fin (n+1) → F)
    (x : ∀ i, O (f i)) (j : Fin (n+1)) :
    TensorFlags.tuple (Sigma O) n ((gather O n).symm ⟨f,x⟩) j = ⟨f j,x j⟩ := by
  change TensorFlags.tuple (Sigma O) n ((TensorFlags.tuple (Sigma O) n).symm
    (fun i => ⟨f i,x i⟩)) j = _
  rw [Equiv.apply_symm_apply]

variable {b n : ℕ} {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d} (A : Factors P)

abbrev KeptWord (b : ℕ) (s : Fin n → Block) := ∀ i, Kept b (s i)
abbrev RestWord (b : ℕ) (s : Fin n → Block) := ∀ i, Rest b (s i)

def chosen (s : Fin n → Block) :
    KrausChannel (Fin n → d) (KeptWord b s) (RestWord b s) :=
  parallel (fun i => retain (A.A (s i)) (A.iso (s i)))

def chance (s : Fin n → Block) := ∏ i, law (s i)

def retainedEntropy (ρ : DensityMatrix (Fin n → d)) :=
  ∑ s : Fin n → Block, chance s * ((chosen A s).output ρ).vonNeumann

def grouped (n : ℕ) : KrausChannel (Fin (n+1) → d)
    (Σ s : Fin (n+1) → Block, KeptWord b s) (Σ s : Fin (n+1) → Block, RestWord b s) :=
  ((positiveTensorPower (selection A) n).reindex (TensorFlags.tuple d n)
    (gather (Kept b) n)).reindexKraus (gather (Rest b) n)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.ParallelEntropy
/-! Exact entropy formula with an independent flag per channel use. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset RegularizedHolevo TensorFlags
open scoped Matrix Classical
variable {b n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d} (A : Factors P)

theorem grouped_kraus (s : Fin (n+1) → Block) (k : RestWord b s) :
    (grouped A n).kraus ⟨s,k⟩ =
      (Real.sqrt (chance s):ℂ) • (includeFlag (KeptWord b) s * (chosen A s).kraus k) := by
  ext ⟨t,x⟩ y : 1
  change (positiveTensorPower (selection A) n).kraus
    ((gather (Rest b) n).symm ⟨s,k⟩) ((gather (Kept b) n).symm ⟨t,x⟩)
    ((tuple d n).symm y) = _
  rw [tensor_kraus,Matrix.smul_apply,smul_eq_mul]
  simp only [gather_at,Equiv.apply_symm_apply]
  by_cases eq : s = t
  · subst t
    rw [include_same,chance,Real.sqrt_prod _ (fun i _ => (law_pos _).le),Complex.ofReal_prod]
    simp only [selection,branch,flaggedSlice,Matrix.smul_apply,smul_eq_mul,include_same,
      prod_mul_distrib,chosen,parallel,retain,Matrix.of_apply]
  · rw [include_other eq,mul_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
    apply prod_eq_zero (mem_univ j)
    simp only [selection,branch,flaggedSlice,Matrix.smul_apply,include_other hj,smul_zero]

theorem parallel_entropy (ρ : DensityMatrix (Fin (n+1) → d)) :
    ((grouped A n).output ρ).vonNeumann =
      shannon (chance (n:=n+1)) + retainedEntropy A ρ :=
  entropy_sigma _ _ _ (matrix_fibres (grouped A n) chance
    (fun _ => prod_nonneg fun _ _ => (law_pos _).le) (chosen A) (grouped_kraus A) ρ)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.UncertaintyGoal
/-!
# The remaining first-channel estimate

The quantification over the state includes entangled inputs. The
subsystem in each branch is defined by the Pauli observables that it
retains. No noise estimate or joint rank estimate occurs here.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy
open scoped Classical

def PerSite {b : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d} (A : Factors P) : Prop :=
  ∀ (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → d)),
    ((n+1:ℕ):ℝ) * ((b:ℝ)/1656 * Real.log 2) ≤ retainedEntropy A ρ

def RetainedBound (b : ℕ) (even : Even b) : Prop :=
  ∀ (M N : Auto (Space b)), rankCondition M N →
    ∀ (h : Fin 6 → Auto (Space b)) (R : Submodule K (Labels b))
      (P : Paulis (binaryForm even M N h) R) (A : Factors P), PerSite A

end EntanglementCost.Binary

end


