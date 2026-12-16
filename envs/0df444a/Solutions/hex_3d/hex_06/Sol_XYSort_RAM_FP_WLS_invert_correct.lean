-- Prove2me | solution 1 for XYSort.RAM.FP.WLS.invert_correct
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:54:00.144705+00:00
-- url     : https://prove2.me/submissions/b517ef72-8362-4fcc-a994-058a3b11003f

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_2c.hex_fe.Thm_XYSort_RAM_FP_GridMul_mul_correct

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.ProjectionRound
section
namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator
theorem roundDyadic_error (b : ℕ) (x : ℝ) :
    |roundDyadic b x - x| ≤ 1 / (2:ℝ)^b := by
  unfold roundDyadic
  have h : (0:ℝ) < 2^b := by positivity
  rw [abs_sub_comm,sub_div' h.ne',abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) h.le

variable {ι κ : Type}
theorem roundMatrix_symm (b : ℕ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (roundMatrix b A).IsSymm :=
  hA.map _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Cauchy-Schwarz applied to each row converts a uniform entry bound
into an operator norm bound, also for a rectangular block. -/
theorem opNorm_le_of_entries (A : Matrix ι κ ℝ) {k : ℕ} {δ : ℝ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k)
    (hδ : 0 ≤ δ) (hentry : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ k * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ k * δ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hrow' : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hrow
  have hcol' : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcol
  have row (i : ι) : ∑ j, (A i j)^2 ≤ k * δ^2 := by
    calc
      _ ≤ ∑ _j : κ, δ^2 := by
        apply sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((hentry i j).trans (le_abs_self _))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcol' (sq_nonneg _)
  have normx : (∑ j, (x.ofLp j)^2) = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : ι, k * δ^2 * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      simp only [Real.norm_eq_abs,sq_abs]
      exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans
        (mul_le_mul (row i) normx.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ ≤ k * (k * δ^2 * ‖x‖^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = _ := by ring

theorem roundMatrix_error (b : ℕ) (A : Matrix ι κ ℝ) {k : ℕ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k) :
    ‖roundMatrix b A - A‖ ≤ (k:ℝ) / 2^b := by
  rw [div_eq_mul_one_div]
  exact opNorm_le_of_entries _ hrow hcol (by positivity)
    (fun i j => roundDyadic_error b (A i j))

end XYSort.Projection
end

-- Solutions.SchurExact
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def X (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :=
  fromBlocks A C Cᵀ J

variable {A U : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J V : Matrix κ κ ℝ}
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_A (h : (X A C J).PosDef) : A.PosDef :=
  h.submatrix (Sum.inl_injective (β := κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_J (h : (X A C J).PosDef) : J.PosDef :=
  h.submatrix (Sum.inr_injective (α := ι))

theorem L_unit (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : IsUnit (L U C) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (U*C) 0 1
  have hw : W * L U C = 1 := by simp [W,L,fromBlocks_multiply]
  have hw' : L U C * W = 1 := by simp [W,L,fromBlocks_multiply]
  exact ⟨⟨_,W,hw',hw⟩,rfl⟩

theorem eliminate (h : (X A C J).PosDef) :
    X A C J * L A⁻¹ C = fromBlocks A 0 Cᵀ (Y C J A⁻¹) := by
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  simp [X,L,fromBlocks_multiply,Y,← Matrix.mul_assoc,hA,sub_eq_neg_add]

theorem diagonalize (h : (X A C J).PosDef) :
    (L A⁻¹ C)ᵀ * X A C J * L A⁻¹ C = middle A (Y C J A⁻¹) := by
  have hA := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  rw [Matrix.mul_assoc,eliminate h]
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,ht,Matrix.mul_assoc,hA]

theorem pos_Y (h : (X A C J).PosDef) : (Y C J A⁻¹).PosDef := by
  have hp := h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (L_unit A⁻¹ C))
  rw [conjTranspose_eq_transpose_of_trivial,diagonalize h] at hp
  exact hp.submatrix (Sum.inr_injective (α := ι))

/-- The displayed block inverse of Claim A.1. -/
theorem inverse_formula (h : (X A C J).PosDef) :
    (X A C J)⁻¹ = combine C A⁻¹ (Y C J A⁻¹)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [combine,← Matrix.mul_assoc,← Matrix.mul_assoc,eliminate h]
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have hV := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_Y h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,hA,hV,ht]

/-- The lower-right panel is the inverse Schur complement. -/
theorem inverse_22 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inr Sum.inr = (Y C J A⁻¹)⁻¹ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

end
end XYSort.Schur
end

-- Solutions.SchurBounds
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
private theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have h : ‖diagonal (fun _ : ι => (1:ℝ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact norm_one.le
  simpa using h

private theorem col_embed_norm (e : κ → ι) (he : Function.Injective e) :
    ‖(1 : Matrix ι ι ℝ).submatrix id e‖ ≤ 1 := by
  let Z := (1 : Matrix ι ι ℝ).submatrix id e
  have gram : Zᴴ * Z = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold Z
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul,submatrix_one _ he]
  have hh := l2_opNorm_conjTranspose_mul_self Z
  rw [gram] at hh
  change ‖Z‖ ≤ 1
  nlinarith [norm_one_le (ι := κ),sq_nonneg (‖Z‖-1)]

/-- Restricting the domain and codomain to coordinate subsets does not
increase the Euclidean operator norm, including for rectangular blocks. -/
theorem norm_submatrix_le (M : Matrix ι ι ℝ) {e : κ → ι} {f : τ → ι}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  let R := (1 : Matrix ι ι ℝ).submatrix id e
  let S := (1 : Matrix ι ι ℝ).submatrix id f
  have eq : Rᴴ * M * S = M.submatrix e f := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold R S
    rw [transpose_submatrix,transpose_one]
    have el : (1 : Matrix ι ι ℝ).submatrix e id * M = M.submatrix e id := by
      simpa using (submatrix_mul (1 : Matrix ι ι ℝ) M e id id Function.bijective_id).symm
    rw [el,← submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  have hr : ‖Rᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).le.trans (col_embed_norm e he)
  have hs : ‖S‖ ≤ 1 := col_embed_norm f hf
  rw [← eq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)))

local notation "op₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem inner_nonneg {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪op₂ A x, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,star_trivial]
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg x.ofLp

private theorem inner_symm {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : ⟪op₂ A y, x⟫ = ⟪op₂ A x, y⟫ := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM,ofLp_toEuclideanCLM,star_trivial,star_trivial,
    dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-- Norm monotonicity in the positive semidefinite order. The real
polarization inequality follows by testing positivity at x-y. -/
theorem norm_le_of_psd {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have bound (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      ⟪op₂ A x,x⟫ ≤ ‖B‖ := by
    have h := inner_nonneg hab x
    rw [map_sub,_root_.sub_apply,inner_sub_left,sub_nonneg] at h
    refine h.trans ((le_abs_self _).trans ?_)
    have hu := (op₂ B).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM,hx,mul_one] at hu
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rwa [hx,mul_one])
  rw [← l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  change ⟪op₂ A x,y⟫ ≤ ‖B‖
  have h := inner_nonneg ha (x-y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,inner_symm ha x y] at h
  linarith only [h,bound x hx,bound y hy]

variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ} {Λ : ℝ}
/-- The Schur complement is bounded above by the trailing principal block. -/
theorem norm_Y (h : (X A C J).PosDef) :
    ‖Y C J A⁻¹‖ ≤ ‖X A C J‖ := by
  have hj := norm_submatrix_le (X A C J) (Sum.inr_injective (α := ι)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inr Sum.inr = J by rfl] at hj
  refine (norm_le_of_psd (pos_Y h).posSemidef ?_).trans hj
  rw [Y,sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_A h).inv.posSemidef.conjTranspose_mul_mul_same C

/-- The extra term in the top-left block of the inverse is positive semidefinite. -/
theorem inverse_11 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inl Sum.inl =
      A⁻¹ + (A⁻¹*C) * (Y C J A⁻¹)⁻¹ * (A⁻¹*C)ᵀ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

/-- The inverse of the leading block is bounded above by the leading
block of the inverse. -/
theorem norm_A_inv (h : (X A C J).PosDef) :
    ‖A⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  have ha := norm_submatrix_le (X A C J)⁻¹
    (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  refine (norm_le_of_psd (pos_A h).inv.posSemidef ?_).trans ha
  rw [inverse_11 h,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_Y h).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹*C)

theorem norm_Y_inv (h : (X A C J).PosDef) :
    ‖(Y C J A⁻¹)⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  rw [← inverse_22 h]
  exact norm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Exact inheritance of the spectral bounds in Claim A.1 for both
recursive inputs, and a bound for the coupling block. -/
theorem recursive_bounds (h : (X A C J).PosDef)
    (hx : ‖X A C J‖ ≤ Λ) (hi : ‖(X A C J)⁻¹‖ ≤ Λ) :
    A.PosDef ∧ (Y C J A⁻¹).PosDef ∧
    ‖A‖ ≤ Λ ∧ ‖A⁻¹‖ ≤ Λ ∧ ‖Y C J A⁻¹‖ ≤ Λ ∧ ‖(Y C J A⁻¹)⁻¹‖ ≤ Λ ∧ ‖C‖ ≤ Λ := by
  have ha := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  rw [show (X A C J).submatrix Sum.inl Sum.inl = A by rfl] at ha
  have hc := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inl Sum.inr = C by rfl] at hc
  exact ⟨pos_A h,pos_Y h,ha.trans hx,(norm_A_inv h).trans hi,
    (norm_Y h).trans hx,(norm_Y_inv h).trans hi,hc.trans hx⟩

end
end XYSort.Schur
end

-- Solutions.SchurFactors
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U U' : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {V V' : Matrix κ κ ℝ}
variable {Λ r e₁ e₂ γ : ℝ}
private def euc {α : Type} (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

omit [DecidableEq ι] [DecidableEq κ] in
private lemma split_norm (x : ι ⊕ κ → ℝ) :
    ‖euc x‖ ^ 2 = ‖euc (x ∘ Sum.inl)‖ ^ 2 + ‖euc (x ∘ Sum.inr)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private lemma block_apply_le (h : ‖C‖ ≤ r) (x : κ → ℝ) :
    ‖euc (C *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2 := by
  have hr := (norm_nonneg _).trans h
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr
  exact (l2_opNorm_mulVec C (euc x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma blocks_norm_le {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖euc (A *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  exact h x.ofLp

theorem norm_middle_le (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) :
    ‖middle U V‖ ≤ r := by
  apply blocks_norm_le ((norm_nonneg U).trans hU)
  intro x
  rw [middle, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    split_norm, split_norm x, mul_add]
  exact add_le_add (block_apply_le hU _) (block_apply_le hV _)

private lemma norm_upper_le (C : Matrix ι κ ℝ) :
    ‖fromBlocks (0 : Matrix ι ι ℝ) C 0 (0 : Matrix κ κ ℝ)‖ ≤ ‖C‖ := by
  apply blocks_norm_le (norm_nonneg _)
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, zero_add, zero_add,
    split_norm, split_norm x, mul_add]
  have h : euc (0 : κ → ℝ) = 0 := WithLp.toLp_zero 2
  change ‖euc (C *ᵥ (x ∘ Sum.inr))‖ ^ 2 + ‖euc (0 : κ → ℝ)‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (block_apply_le (le_refl ‖C‖) _).trans (le_add_of_nonneg_left (by positivity))

theorem norm_middle_sub_le (hU : ‖U' - U‖ ≤ e₁) (hV : ‖V' - V‖ ≤ e₂) :
    ‖middle U' V' - middle U V‖ ≤ e₁ + e₂ := by
  have eq : middle U' V' - middle U V = middle (U' - U) (V' - V) := by
    simp only [middle,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero]
  rw [eq]
  exact norm_middle_le (hU.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hV)))
    (hV.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hU)))

private lemma identity_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_one, Matrix.one_mul] at eq
  nlinarith [sq_nonneg (‖(1 : Matrix ι ι ℝ)‖ - 1)]

theorem norm_L_le (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ 2 * Λ) (hC : ‖C‖ ≤ Λ) :
    ‖L U C‖ ≤ 3 * Λ ^ 2 := by
  have eq : L U C =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) +
        fromBlocks (0 : Matrix ι ι ℝ) (-(U*C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp [L]
  rw [eq]
  apply (norm_add_le _ _).trans
  have h : ‖U*C‖ ≤ 2 * Λ * Λ :=
    (l2_opNorm_mul U C).trans (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))
  have h' := norm_upper_le (-(U*C))
  rw [norm_neg] at h'
  exact (add_le_add identity_le (h'.trans h)).trans (by nlinarith)

theorem norm_L_sub_le (hU : ‖U' - U‖ ≤ e₁) (hC : ‖C‖ ≤ Λ) :
    ‖L U' C - L U C‖ ≤ Λ * e₁ := by
  have eq : L U' C - L U C =
      fromBlocks (0 : Matrix ι ι ℝ) (-((U' - U) * C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [Matrix.sub_mul]
    simp [L,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_comm]
  rw [eq, mul_comm Λ]
  apply (norm_upper_le _).trans
  rw [norm_neg]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))

private lemma transposed_norm (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma mul_norm {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma change_factors {A B A' B' : Matrix ι ι ℝ} {a b u v : ℝ}
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (dA : ‖A' - A‖ ≤ u) (dB : ‖B' - B‖ ≤ v) :
    ‖A' * B' * A'ᵀ - A * B * Aᵀ‖ ≤ u*b*a + a*v*a + a*b*u := by
  have step : A' * B' * A'ᵀ - A * B * Aᵀ =
      ((A' - A) * B' * A'ᵀ + A * (B' - B) * A'ᵀ) + A * B * (A'ᵀ - Aᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have tA' : ‖A'ᵀ‖ ≤ a := (transposed_norm _).trans_le hA'
  have tΔ : ‖A'ᵀ - Aᵀ‖ ≤ u := by rw [← transpose_sub, transposed_norm]; exact dA
  rw [step]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mul_norm (mul_norm hA hB) tΔ))
  exact (norm_add_le _ _).trans
    (add_le_add (mul_norm (mul_norm dA hB') tA') (mul_norm (mul_norm hA dB) tA'))

/-- Error before the last rounding, allowing the second inverse to inherit
the perturbation of its input Schur complement. -/
theorem combine_error (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ Λ) (hV : ‖V‖ ≤ Λ) (hC : ‖C‖ ≤ Λ)
    (h₁ : ‖U' - U‖ ≤ e₁) (h₂ : ‖V' - V‖ ≤ e₂ + Λ^2 * (Λ^2 * e₁ + γ))
    (s₁ : e₁ ≤ Λ) (s₂ : e₂ + Λ^2 * (Λ^2 * e₁ + γ) ≤ Λ) :
    ‖combine C U' V' - combine C U V‖ ≤
      12 * Λ^4 * e₁ + 9 * Λ^4 * (e₁ + e₂ + Λ^2 * (Λ^2 * e₁ + γ)) := by
  have u : ‖U‖ ≤ 2 * Λ := by linarith
  have v : ‖V‖ ≤ 2 * Λ := by linarith
  have u' : ‖U'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add U' U, hU, h₁, s₁]
  have v' : ‖V'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add V' V, hV, h₂, s₂]
  exact (change_factors (norm_L_le hΛ u hC) (norm_L_le hΛ u' hC)
    (norm_middle_le u v) (norm_middle_le u' v') (norm_L_sub_le h₁ hC)
    (norm_middle_sub_le h₁ h₂)).trans (le_of_eq (by ring))

end
end XYSort.Schur
end

-- Solutions.SchurPerturb
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Matrix ι κ ℝ} {U U' : Matrix ι ι ℝ}
    {J Z W V' : Matrix κ κ ℝ} {s Λ e₁ e₂ γ : ℝ}
local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
/-- The first inversion contributes two factors of the off-diagonal block.
Rounding the second input adds γ. -/
theorem input_error (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁)
    (hr : ‖W - Y C J U'‖ ≤ γ) : ‖W - Y C J U‖ ≤ Λ^2*e₁ + γ := by
  have hCt : ‖Cᵀ‖ ≤ Λ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hC
  have hl := (norm_nonneg _).trans hC
  have hu := (norm_nonneg _).trans hU
  have diff : Y C J U' - Y C J U = Cᵀ * (U-U') * C := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_cancel_left]
  have hdiff : ‖Y C J U' - Y C J U‖ ≤ Λ^2*e₁ := by
    rw [diff]
    have h₁ : ‖Cᵀ * (U-U')‖ ≤ Λ*e₁ := (l2_opNorm_mul _ _).trans
      (mul_le_mul hCt ((norm_sub_rev _ _).le.trans hU) (norm_nonneg _) hl)
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul h₁ hC (norm_nonneg _) (mul_nonneg hl hu)).trans_eq
      (by ring))
  rw [← sub_add_sub_cancel W (Y C J U') (Y C J U),add_comm (Λ^2*e₁)]
  exact (norm_add_le _ _).trans (add_le_add hr hdiff)

/-- Specialize the input estimate to b-bit entrywise dyadic rounding.
Using the same rounding rule on both halves preserves symmetry. -/
theorem rounded_input (b : ℕ) {k : ℕ} (hk : Fintype.card κ ≤ k)
    (hJ : Jᵀ = J) (hsym : U'ᵀ = U') (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁) :
    let W := Projection.roundMatrix b (Y C J U')
    Wᵀ = W ∧ ‖W - Y C J U‖ ≤ Λ^2*e₁ + (k:ℝ)/2^b := by
  have h : (Y C J U')ᵀ = Y C J U' := by
    rw [Y,transpose_sub,hJ,transpose_mul,transpose_mul,hsym,transpose_transpose,Matrix.mul_assoc]
  exact ⟨Projection.roundMatrix_symm b h,
    input_error hC hU (Projection.roundMatrix_error b _ hk hk)⟩

private theorem quadratic_upper (hz : ‖Z‖ ≤ s) (x : EuclideanSpace ℝ κ) :
    ⟪x, T Z x⟫ ≤ s * ‖x‖^2 := by
  have h := (T Z).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have le := h.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left le (norm_nonneg x)).trans_eq (by ring))

/-- Test positivity on s x − Z⁻¹x to deduce a lower bound on the quadratic
form directly from the inverse norm. -/
theorem quadratic_lower (hs : 0 < s) (hZ : Z.PosDef) (hi : ‖Z⁻¹‖ ≤ s)
    (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ s * ⟪x, T Z x⟫ := by
  let y := T Z⁻¹ x
  have hzy : T Z y = x := by
    unfold y
    rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv Z ((isUnit_iff_isUnit_det _).mp hZ.isUnit),
      map_one,one_apply_eq_self]
  have hmove : ⟪y, T Z x⟫ = ‖x‖^2 := by
    have h := ContinuousLinearMap.adjoint_inner_right (T Z) y x
    rwa [← ContinuousLinearMap.star_eq_adjoint,← map_star,star_eq_conjTranspose,
      hZ.isHermitian.eq,hzy,real_inner_self_eq_norm_sq] at h
  have hnonneg (z : EuclideanSpace ℝ κ) : 0 ≤ ⟪z, T Z z⟫ := by
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hZ.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have h := hnonneg (s • x - y)
  rw [map_sub,map_smul,hzy] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hmove,real_inner_self_eq_norm_sq] at h
  have he : ⟪y,x⟫ ≤ s*‖x‖^2 := (real_inner_comm x y).le.trans (quadratic_upper hi x)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,he]

private theorem pos_of_quadratic (hs : 0 < s) (hw : Wᵀ = W)
    (h : ∀ x : EuclideanSpace ℝ κ, ‖x‖^2 ≤ s * ⟪x,T W x⟫) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ s := by
  have hW : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hw) ?_
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
    have hpos := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (h x)
    have he := pos_of_mul_pos_right hpos hs.le
    rw [inner_toEuclideanCLM] at he
    simpa only [star_trivial] using he
  refine ⟨hW,?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le ?_
  intro x
  by_cases hz : T W⁻¹ x = 0
  · rw [hz,norm_zero]
    positivity
  have hq := h (T W⁻¹ x)
  rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW.isUnit),
    map_one,one_apply_eq_self] at hq
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖T W⁻¹ x‖^2 := (sq _).symm
    _ ≤ _ := hq
    _ ≤ s * (‖T W⁻¹ x‖ * ‖x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le
    _ = _ := by ring

/-- The next level doubles the allowed norm and inverse norm. This amount
of slack preserves positive definiteness of the rounded Schur complement. -/
theorem perturb_bounds (hs : 1 ≤ s) (hl : 2*s ≤ Λ) (hZ : Z.PosDef)
    (hz : ‖Z‖ ≤ s) (hi : ‖Z⁻¹‖ ≤ s) (hw : Wᵀ = W) (he : ‖W-Z‖ ≤ 1/(2*Λ)) :
    W.PosDef ∧ ‖W‖ ≤ 2*s ∧ ‖W⁻¹‖ ≤ 2*s := by
  have sp : 0 < s := by linarith
  have h2 : 0 < 2*s := by positivity
  have hsmall : ‖W-Z‖ ≤ 1/(2*s) :=
    he.trans (one_div_le_one_div_of_le h2 (by linarith))
  have q (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ 2*s * ⟪x,T W x⟫ := by
    have hlo := quadratic_lower sp hZ hi x
    have hup := quadratic_upper ((norm_sub_rev Z W).le.trans hsmall) x
    rw [map_sub,_root_.sub_apply,inner_sub_right] at hup
    have hp := mul_le_mul_of_nonneg_left hup h2.le
    rw [← mul_assoc (2*s) (1/(2*s)),mul_one_div,div_self h2.ne',one_mul] at hp
    linarith only [hp,hlo]
  obtain ⟨hp,hwi⟩ := pos_of_quadratic h2 hw q
  have he1 : 1/(2*s) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq (by simp)
  exact ⟨hp,(norm_le_norm_sub_add W Z).trans (by linarith),hwi⟩

/-- Error in the second inverse relative to the exact Schur complement,
including the recursive error measured on the perturbed input. -/
theorem second_error (hZ : Z.PosDef) (hW : W.PosDef)
    (hz : ‖Z⁻¹‖ ≤ Λ) (hw : ‖W⁻¹‖ ≤ Λ)
    (he : ‖W-Z‖ ≤ Λ^2*e₁+γ) (hv : ‖V' - W⁻¹‖ ≤ e₂) :
    ‖V' - Z⁻¹‖ ≤ e₂ + Λ^2*(Λ^2*e₁+γ) := by
  rw [← sub_add_sub_cancel V' W⁻¹ Z⁻¹]
  apply (norm_add_le _ _).trans
  refine add_le_add hv ?_
  rw [Matrix.inv_sub_inv (iff_of_true hW.isUnit hZ.isUnit)]
  have hp := (norm_nonneg _).trans hw
  have hd := (norm_nonneg _).trans he
  have h₁ : ‖W⁻¹ * (Z-W)‖ ≤ Λ*(Λ^2*e₁+γ) :=
    (norm_mul_le _ _).trans (mul_le_mul hw ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) hp)
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hp hd)).trans_eq
    (by ring))

end XYSort.Schur
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
variable {Λ γ e₁ e₂ : ℝ} {a g r j : ℕ}
theorem budget_mono (hl : 1 ≤ Λ) (hg : 0 ≤ γ) : Monotone (budget Λ γ) := by
  have h : 1 ≤ 3*K Λ := by unfold K; linarith only [one_le_pow₀ (n:=8) hl]
  exact fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hle) hg

theorem leaf_bound (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (r : ℕ) : γ ≤ budget Λ γ r := by
  simpa [budget] using budget_mono hl hg (Nat.zero_le r)

theorem root_bound (safe : Safe Λ γ a g) : budget Λ γ g ≤ 1/2^a := by
  apply safe.cap.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right a 4)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one))

theorem Safe.small (safe : Safe Λ γ a g) (hr : r ≤ g) :
    budget Λ γ r ≤ 1/(16*Λ^4) := by
  apply ((budget_mono safe.one safe.nonneg hr).trans safe.cap).trans
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((show (16:ℝ) = 2^4 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (by positivity)

/-- The computed Schur complement stays inside the next level's window. -/
theorem perturbation (safe : Safe Λ γ a g) (hr : r ≤ g) (h₁ : e₁ ≤ budget Λ γ r) :
    Λ^2*e₁ + γ ≤ 1/(2*Λ) := by
  have cap := safe.small hr
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  calc
    _ ≤ Λ^2 * (1/(16*Λ^4)) + 1/(16*Λ^4) := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.trans cap) (sq_nonneg _))
      ((leaf_bound safe.one safe.nonneg _).trans cap)
    _ = (Λ^2 + 1)/(16*Λ^4) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_right₀ safe.one (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ safe.one (show 1 ≤ 4 by decide),show 0 ≤ Λ^4 by positivity]

/-- Both approximate diagonal blocks stay below 2Λ, including the error
from inverting the perturbed matrix in the second recursive call. -/
theorem factor_bounds (safe : Safe Λ γ a g) (hr : r ≤ g)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    e₁ ≤ Λ ∧ e₂ + Λ^2*(Λ^2*e₁+γ) ≤ Λ := by
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  have small : budget Λ γ r ≤ 1/16 := by
    apply (safe.small hr).trans
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ safe.one))
  have hpert := mul_le_mul_of_nonneg_left (perturbation safe hr h₁) (sq_nonneg Λ)
  rw [show Λ^2*(1/(2*Λ)) = Λ/2 by field_simp] at hpert
  constructor <;> linarith only [small,h₁,h₂,hpert,safe.one]

/-- Collect the changes to the three factors, plus the final rounding.
All coefficients are bounded by 64Λ⁸. -/
theorem merge_error (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (n₁ : 0 ≤ e₁) (n₂ : 0 ≤ e₂) :
    12*Λ^4*e₁ + 9*Λ^4*(e₁+e₂+Λ^2*(Λ^2*e₁+γ)) + γ ≤ K Λ*(e₁+e₂+γ) := by
  have a : Λ^4 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have b : Λ^6 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have c : 1 ≤ Λ^8 := one_le_pow₀ hl
  have first : 21*Λ^4 + 9*Λ^8 ≤ K Λ := by unfold K; linarith only [a,c]
  have second : 9*Λ^4 ≤ K Λ := by unfold K; linarith only [a,c]
  have round : 9*Λ^6+1 ≤ K Λ := by unfold K; linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_right first n₁,
    mul_le_mul_of_nonneg_right second n₂,mul_le_mul_of_nonneg_right round hg]

theorem merge_budget (hl : 1 ≤ Λ) (hg : 0 ≤ γ)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    K Λ*(e₁+e₂+γ) ≤ budget Λ γ (r+1) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂)
    (leaf_bound hl hg r)) (show 0 ≤ K Λ by unfold K; positivity)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end XYSort.Schur
end

-- Solutions.SchurStep
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}
theorem leaf_bound_matrix (b : ℕ) (h : A.PosDef) (hd : Fintype.card ι ≤ d)
    (safe : Safe Λ (gamma d b) a g) (r : ℕ) :
    let Q := roundMatrix b A⁻¹
    Qᵀ = Q ∧ ‖Q - A⁻¹‖ ≤ budget Λ (gamma d b) r := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq
  exact ⟨roundMatrix_symm b hsym, (roundMatrix_error b A⁻¹ hd hd).trans
    (leaf_bound safe.one safe.nonneg r)⟩

theorem combine_symm (C : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = V) : (combine C U V)ᵀ = combine C U V := by
  have hm : (middle U V)ᵀ = middle U V := by
    simp [middle, fromBlocks_transpose, hU, hV]
  rw [combine, transpose_mul, transpose_mul, transpose_transpose, hm, Matrix.mul_assoc]

/-- If each child is correct in the next spectral window, the parent is
correct in its own window. The second guarantee is applied to the rounded
input actually passed to that call. -/
theorem step_bound (hX : (X A C J).PosDef) (hn : ‖X A C J‖ ≤ s)
    (hi : ‖(X A C J)⁻¹‖ ≤ s) (hs : 1 ≤ s) (hl : 2*s ≤ Λ)
    (hd : Fintype.card (ι ⊕ κ) ≤ d) (safe : Safe Λ (gamma d b) a g) (hr : r+1 ≤ g)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (h₁ : ∀ W : Matrix ι ι ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₁ W)ᵀ = solve₁ W ∧ ‖solve₁ W - W⁻¹‖ ≤ budget Λ (gamma d b) r)
    (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ)
    (h₂ : ∀ W : Matrix κ κ ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₂ W)ᵀ = solve₂ W ∧ ‖solve₂ W - W⁻¹‖ ≤ budget Λ (gamma d b) r) :
    let Q := step b A C J solve₁ solve₂
    Qᵀ = Q ∧ ‖Q - (X A C J)⁻¹‖ ≤ budget Λ (gamma d b) (r+1) := by
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  let V := solve₂ W
  have sle : s ≤ 2*s := by linarith
  have sl := sle.trans hl
  have hr' : r ≤ g := Nat.le_of_succ_le hr
  have hk : Fintype.card κ ≤ d := (Fintype.card_le_of_injective
    (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective).trans hd
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds hX hn hi
  obtain ⟨su, eu⟩ := h₁ A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J hX).isHermitian.eq
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans sl) eu
  obtain ⟨pw, nw, iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  obtain ⟨sv, ev⟩ := h₂ W pw nw iw
  have ev' := second_error py pw (iy.trans sl) (iw.trans hl) ew ev
  obtain ⟨s₁, s₂⟩ := factor_bounds safe hr' le_rfl le_rfl
  have err := combine_error safe.one (ia.trans sl) (iy.trans sl) (nc.trans sl) eu ev' s₁ s₂
  have bp := safe.nonneg.trans (leaf_bound safe.one safe.nonneg r)
  have tot := (merge_error safe.one safe.nonneg bp bp).trans
    (merge_budget safe.one safe.nonneg le_rfl le_rfl)
  refine ⟨roundMatrix_symm b (combine_symm C su sv), ?_⟩
  change ‖roundMatrix b (combine C U V) - (X A C J)⁻¹‖ ≤ _
  rw [inverse_formula hX, ← sub_add_sub_cancel _ (combine C U V), add_comm]
  exact (norm_add_le _ _).trans ((add_le_add err (roundMatrix_error b _ hd hd)).trans tot)

end XYSort.Schur
end

-- Solutions.SchurDivide
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem halves_card (n : ℕ) : Fintype.card (Halves n) = n :=
  (Fintype.card_congr (splitIndex n)).symm.trans (Fintype.card_fin _)

theorem scalar_eq (b : ℕ) {n : ℕ} (hn : n ≤ 1) (M : Square n) :
    scalar b M = roundMatrix b M⁻¹ := by
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  rw [inv_subsingleton]
  simp only [Ring.inverse_eq_inv,scalar]

theorem split_symm {ι κ : Type} {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (h : M.PosDef) :
    X M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ = M := by
  have sym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have eq : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    ext i j
    exact congrArg (fun N => N (Sum.inr i) (Sum.inl j)) sym
  rw [X,eq,fromBlocks_toBlocks]

end
end XYSort.Schur
end

-- Solutions.SchurReindex
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} (e : I ≃ J) (X : Matrix I I ℝ)
theorem reindex_pos (h : X.PosDef) : (Matrix.reindex e e X).PosDef :=
  h.submatrix e.symm.injective

theorem reindex_back_symm (Y : Matrix J J ℝ) (h : Yᵀ = Y) :
    (Matrix.reindex e.symm e.symm Y)ᵀ = Matrix.reindex e.symm e.symm Y :=
  Matrix.IsSymm.reindex h e.symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem reindex_inv : (Matrix.reindex e e X)⁻¹ = Matrix.reindex e e X⁻¹ :=
  Matrix.inv_reindex e e X

omit [DecidableEq I] [DecidableEq J] in
private theorem norm_perm (x : J → ℝ) :
    ‖(WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℝ I)‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun j => ‖x j‖^2)

private theorem reindex_le : ‖Matrix.reindex e e X‖ ≤ ‖X‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(WithLp.toLp 2 (Matrix.reindex e e X *ᵥ x.ofLp) : EuclideanSpace ℝ J)‖ ≤ ‖X‖ * ‖x‖
  rw [reindex_apply,submatrix_mulVec_equiv,Equiv.symm_symm,norm_perm e.symm]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := norm_perm e x.ofLp
  exact (Matrix.l2_opNorm_mulVec X y).trans_eq (congrArg (‖X‖ * ·) hy)

theorem reindex_norm : ‖Matrix.reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_le e X) ?_
  have h := reindex_le e.symm (Matrix.reindex e e X)
  rwa [← Matrix.reindex_symm,Equiv.symm_apply_apply] at h

/-- Transporting an approximate inverse back to the original index type
does not change its error. -/
theorem reindex_error (Y : Matrix J J ℝ) :
    ‖Matrix.reindex e.symm e.symm Y - X⁻¹‖ = ‖Y - (Matrix.reindex e e X)⁻¹‖ := by
  rw [← reindex_norm e (Matrix.reindex e.symm e.symm Y - X⁻¹),reindex_inv]
  change ‖reindexLinearEquiv ℝ ℝ e e (Matrix.reindex e.symm e.symm Y - X⁻¹)‖ = _
  rw [map_sub,coe_reindexLinearEquiv,
    ← Matrix.reindex_symm,Equiv.apply_symm_apply]

end XYSort.Schur
end

-- Solutions.SchurRecursion
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g h n r : ℕ} {Λ s : ℝ}
/-- Induction invariant of Claim A.1. The spectral bound doubles on
descent. The error budget grows by a factor 3K on ascent. -/
theorem recurse_bound (safe : Safe Λ (gamma d b) a g)
    (hr : r ≤ g) (hd : n ≤ d) (size : n ≤ 2^r) (hs : 1 ≤ s)
    (room : (2:ℝ)^r*s ≤ Λ) (M : Square n) (pd : M.PosDef)
    (norm : ‖M‖ ≤ s) (inv : ‖M⁻¹‖ ≤ s) :
    let Q := recurse b r n M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ budget Λ (gamma d b) r := by
  induction r generalizing n s with
  | zero =>
    have hn : n ≤ 1 := size
    rw [recurse,scalar_eq b hn]
    exact leaf_bound_matrix b pd (by simpa using hd) safe 0
  | succ r ih =>
    rw [recurse]
    split
    · rename_i hn
      rw [scalar_eq b hn]
      exact leaf_bound_matrix b pd (by simpa using hd) safe (r+1)
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    have pdW : W.PosDef := reindex_pos e M pd
    have eq : X A C J = W := split_symm pdW
    have pn : (X A C J).PosDef := eq.symm ▸ pdW
    have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e M).trans_le norm
    have ni : ‖(X A C J)⁻¹‖ ≤ s := by
      rw [eq]
      unfold W
      rw [reindex_inv,reindex_norm]
      exact inv
    have two : (2:ℝ) ≤ 2^(r+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
    have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
    have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
    have hcard : Fintype.card (Halves n) ≤ d := (halves_card n).trans_le hd
    rw [pow_succ] at size
    have first := ih (n:=n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    have second := ih (n:=n-n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    let Q := step b A C J (recurse b r (n/2)) (recurse b r (n-n/2))
    obtain ⟨sym,err⟩ := step_bound pn nn ni hs hl hcard safe hr
      (recurse b r (n/2)) first (recurse b r (n-n/2)) second
    rw [eq] at err
    exact ⟨reindex_back_symm e Q sym,(reindex_error e M Q).trans_le err⟩

end
end XYSort.Schur
end

-- Solutions.ReplaySample
section
namespace XYSort.RAM
theorem Exec.deterministic_replay {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z : Data}
    (e : Exec P X Y tape cmd s t z) (det : ClockDeterministic cmd)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other cmd s t z := by
  induction e generalizing other with
  | skip => exact .skip
  | prim p => cases p <;> first | exact .prim _ | cases det
  | seq _ _ first second =>
    obtain ⟨da,db⟩ := (Bool.and_eq_true _ _).mp det
    exact .seq (first da other) (second db _)
  | ifTrue g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifTrue g (ih det.2.1 _)
  | ifFalse g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifFalse g (ih det.2.2 _)
  | whileFalse g => exact .whileFalse g
  | whileTrue g _ _ step loop =>
    have dc := ((Bool.and_eq_true _ _).mp det).2
    exact .whileTrue g (step dc _) (loop det _)

end XYSort.RAM
end

-- Solutions.FastTransform
section
namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]
def plate (M : Mat R α) (j : Fin d) (x : Vec R d → α) (i : Vec R d) :=
  ∑ t, M (i j) t * x (Function.update i j t)

def sweep (M : Mat R α) (x : Vec R d → α) : ℕ → Vec R d → α
  | 0 => x
  | j+1 => if h : j<d then plate M ⟨j,h⟩ (sweep M x j) else sweep M x j

def tensor (M : Mat R α) (x : Vec R d → α) := sweep M x d

private def entry (M : Mat R α) (l : ℕ) (i k : Vec R d) (j : Fin d) : α :=
  if j.val < l then M (i j) (k j) else if i j = k j then 1 else 0

private theorem digit_step (M : Mat R α) (j : Fin d) (i k : Vec R d) :
    ∑ t, M (i j) t * ∏ v, entry M j.val (Function.update i j t) k v =
    ∏ v, entry M (j.val+1) i k v := by
  have part (t : Fin R) : ∏ v, entry M j.val (Function.update i j t) k v =
      (if t=k j then 1 else 0) * ∏ v ∈ univ.erase j, entry M (j.val+1) i k v := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    · simp [entry]
    · apply prod_congr rfl
      intro v hv
      have ne : v ≠ j := (mem_erase.mp hv).1
      have n : v.val ≠ j.val := fun e => ne (Fin.ext e)
      simp only [entry, Function.update_of_ne ne,show v.val < j.val+1 ↔ v.val < j.val by omega]
  simp_rw [part, ← mul_assoc]
  rw [← sum_mul, ← mul_prod_erase univ _ (mem_univ j)]
  simp [entry]

theorem sweep_apply (M : Mat R α) (x : Vec R d → α) (l : ℕ) (bound : l ≤ d) (i : Vec R d) :
    sweep M x l i = ∑ k, (∏ v, entry M l i k v) * x k := by
  induction l generalizing i with
  | zero =>
    simp only [sweep, entry, Nat.not_lt_zero, if_false, prod_boole, mem_univ, forall_const,
      ← funext_iff, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  | succ l ih =>
    rw [sweep, dif_pos (show l < d from bound),plate]
    simp_rw [ih (Nat.le_of_succ_le bound),mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul]
    exact congrArg (· * x k) (digit_step M ⟨l,bound⟩ i k)

theorem tensor_apply (M : Mat R α) (x : Vec R d → α) (i : Vec R d) :
    tensor M x i = ∑ k, (∏ v, M (i v) (k v)) * x k := by
  rw [tensor,sweep_apply _ _ _ le_rfl]
  simp only [entry,Fin.isLt,if_true]

def op (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :=
  tensor W (fun t => tensor U x t * tensor V y t) j

theorem op_expand (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    op U V W x y j =
      ∑ a, ∑ b, (∏ i, ∑ t, W (j i) t * U t (a i) * V t (b i)) * (x a * y b) := by
  simp only [op,tensor_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin R),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem op_map {β : Type} [CommSemiring β] (g : α →+* β)
    (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    g (op U V W x y j) = op (fun i k => g (U i k)) (fun i k => g (V i k))
      (fun i k => g (W i k)) (g ∘ x) (g ∘ y) j := by
  simp only [op_expand,map_sum,map_mul,map_prod,Function.comp_apply]

def address (i : Vec R d) := (finFunctionFinEquiv i).val

theorem address_lt (i : Vec R d) : address i < R^d := (finFunctionFinEquiv i).isLt

theorem address_digit (i : Vec R d) (j : Fin d) :
    address i / R^j.val % R = (i j).val := by
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv i)) j).val = _
  rw [Equiv.symm_apply_apply]

theorem address_update (i : Vec R d) (j : Fin d) (t : Fin R) :
    address (Function.update i j t) =
      address i - address i / R^j.val % R * R^j.val + t.val*R^j.val := by
  rw [address_digit]
  unfold address
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,
    ← add_sum_erase univ _ (mem_univ j),← add_sum_erase univ (fun v => (i v).val * R^v.val) (mem_univ j)]
  have part : ∑ v ∈ univ.erase j, (Function.update i j t v).val * R^v.val =
      ∑ v ∈ univ.erase j, (i v).val * R^v.val := by
    apply sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [part,Function.update_self]
  omega

end XYSort.Fast
end

-- Solutions.FastConvolution
section
namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}
theorem scale_pos (K : ℕ) : 0 < scale K := by
  apply Int.natAbs_pos.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.natCast_inj.mp h)

theorem interpolate (i j a : Fin (2*K)) (h : i.val+j.val<2*K) :
    ∑ t, back K a t * forward K t i * forward K t j =
      if i.val+j.val=a.val then (scale K : ℤ) else 0 := by
  let b : Fin (2*K) := ⟨i.val+j.val,h⟩
  have mul (t : Fin (2*K)) : forward K t i * forward K t j = vand K t b := by
    change (points K t) ^ i.val * (points K t) ^ j.val = (points K t) ^ (i.val+j.val)
    rw [pow_add]
  simp_rw [mul_assoc,mul,back,mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : a=b
  · rw [if_pos he,smul_eq_mul,mul_one,Int.sign_mul_self]
    rw [if_pos (show i.val+j.val=a.val from congrArg Fin.val he.symm)]
    rfl
  · rw [if_neg he,smul_eq_mul,mul_zero,mul_zero]
    exact (if_neg (fun e => he (Fin.ext e.symm))).symm

def exponent {R : ℕ} (K : ℕ) (a : Vec R d) := ∑ j, (a j).val * K^j.val

def Fits (K : ℕ) (a : Vec (2*K) d) := ∀ j, (a j).val < K

instance fitsDecidable (a : Vec (2*K) d) : Decidable (Fits K a) := by
  unfold Fits
  infer_instance

def source (K : ℕ) (x : ℕ) (a : Vec (2*K) d) :=
  if Fits K a then x / 2^(exponent K a) % 2 else 0

def coeff (K x y : ℕ) (j : Vec (2*K) d) :=
  ∑ a : Vec (2*K) d, ∑ b : Vec (2*K) d,
    if ∀ l, (a l).val + (b l).val = (j l).val then source K x a * source K y b else 0

theorem coeff_bound (K x y : ℕ) (j : Vec (2*K) d) :
    coeff K x y j ≤ ((2*K)^d)^2 := by
  have one (x : ℕ) (a : Vec (2*K) d) : source K x a ≤ 1 := by
    unfold source
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · decide
  unfold coeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ∑ _ : Vec (2*K) d, 1)
    (fun a _ => sum_le_sum fun b _ => ?_)).trans ?_
  · split
    · exact Nat.mul_le_mul (one _ _) (one _ _)
    · decide
  · simp [Vec,sq]

theorem coeff_expand (K x y : ℕ) (j : Vec (2*K) d) :
    op (forward K) (forward K) (back K)
      (fun a => (source K x a : ℤ)) (fun a => (source K y a : ℤ)) j =
      (↑(scale K)^d:ℤ) * (coeff K x y j : ℤ) := by
  rw [op_expand,coeff]
  simp only [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · have h (l : Fin d) := interpolate (a l) (b l) (j l) (by
        have := ha l
        have := hb l
        omega)
      simp_rw [h]
      rw [prod_ite_zero]
      simp only [mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin]
      split <;> simp
    · simp [source,hb]
  · simp [source,ha]

theorem restore (K x y : ℕ) (j : Vec (2*K) d) {R : ℕ} [NeZero R]
    (room : scale K ^ d * ((2*K)^d)^2 < R) :
    (op (fun i t => (forward K i t : ZMod R)) (fun i t => (forward K i t : ZMod R))
      (fun i t => (back K i t : ZMod R)) (fun a => (source K x a : ZMod R))
      (fun a => (source K y a : ZMod R)) j).val / (scale K ^ d) = coeff K x y j := by
  have h := congrArg (Int.castRingHom (ZMod R)) (coeff_expand K x y j)
  rw [op_map] at h
  simp only [Int.coe_castRingHom,Function.comp_def,Int.cast_natCast,Int.cast_pow,Int.cast_mul] at h
  have lim := (Nat.mul_le_mul_left (scale K ^ d) (coeff_bound K x y j)).trans_lt room
  rw [h,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt lim]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (scale_pos K))

end XYSort.Fast
end

-- Solutions.FastMultiply
section
namespace XYSort.Fast
open Finset
variable {K d : ℕ}
private theorem bit_sum (x u : ℕ) :
    ∑ i ∈ range u, (x / 2^i % 2)*2^i = x % 2^u := by
  induction u with
  | zero => simp [Nat.mod_one]
  | succ u ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.mod_add_div x (2^u)
    have g := Nat.mod_add_div (x / 2^u) 2
    have b := Nat.mod_add_div x (2^u*2)
    rw [← Nat.div_div_eq_div_mul] at b
    have p := congrArg (fun z => 2^u * z) g
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^u)] at p
    omega

def inflate (a : Vec K d) : Vec (2*K) d := fun j => ⟨(a j).val,by have := (a j).isLt; omega⟩

theorem inflate_ok (a : Vec K d) : Fits K (inflate a) := fun j => (a j).isLt

theorem source_sum (K d x : ℕ) (h : x < 2^(K^d)) :
    ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) = x := by
  have he : ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) =
      ∑ a ∈ (univ : Finset (Vec (2*K) d)).filter (Fits K), (x / 2^(exponent K a) % 2) * 2^(exponent K a) := by
    simp [sum_filter,source,ite_mul]
  rw [he]
  conv_rhs => rw [← Nat.mod_eq_of_lt h,← bit_sum]
  apply sum_bij (fun a _ => exponent K a)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    exact mem_range.mpr (address_lt a')
  · intro a ha b hb eq
    have hm := (mem_filter.mp ha).2
    have hn := (mem_filter.mp hb).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    let b' : Vec K d := fun j => ⟨(b j).val,hn j⟩
    have h' : a'=b' := finFunctionFinEquiv.injective (Fin.ext eq)
    funext j
    exact Fin.ext (congrArg (@Fin.val K) (congrFun h' j))
  · intro i hi
    let t : Fin (K^d) := ⟨i,mem_range.mp hi⟩
    let a : Vec K d := finFunctionFinEquiv.symm t
    exact ⟨inflate a,mem_filter.mpr ⟨mem_univ _,inflate_ok a⟩,
      congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply t)⟩
  · intro a _
    rfl

theorem coeff_sum (K d x y : ℕ) (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ j : Vec (2*K) d, coeff K x y j * 2^(exponent K j) = x*y := by
  conv_rhs => rw [← source_sum K d x hx,← source_sum K d y hy]
  simp only [coeff,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · let c : Vec (2*K) d := fun j => ⟨(a j).val+(b j).val,by
        have := ha j
        have := hb j
        omega⟩
      have hc : exponent K c = exponent K a + exponent K b := by
        simp only [exponent,c,Nat.add_mul,sum_add_distrib]
      rw [Fintype.sum_eq_single c]
      · rw [if_pos (by intro j; rfl),hc,pow_add]
        ring
      · intro t ht
        rw [if_neg (fun h => ht (funext fun j => Fin.ext (h j).symm)),zero_mul]
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
scoped instance nonzero (P : Program) (n : ℕ) : NeZero (radix P n) :=
  ⟨(radix_pos P n).ne'⟩

def At {R d : ℕ} (P : Program) (n : ℕ) (s : Data) (a : ℕ)
    (x : Vec R d → ZMod (radix P n)) :=
  ∀ i, s.mem (a+address i) = (x i).val

def Table {R : ℕ} (P : Program) (n : ℕ) (s : Data) (c : ℕ) (M : Mat R (ZMod (radix P n))) :=
  ∀ i j, s.mem (c+i.val*R+j.val) = (M i j).val

theorem addr_eq {R d i : ℕ} (hi : i < R^d) :
    address (finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (R^d))) = i := by
  unfold address
  rw [Equiv.apply_symm_apply]

theorem addr_inj {R d : ℕ} {i j : Vec R d} (h : address i = address j) : i=j :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem At.move {P : Program} {n R d a b m : ℕ} {s z : Data}
    {x : Vec R d → ZMod (radix P n)} (h : At P n s a x) (fr : Frame s z b m)
    (apart : Apart a (R^d) b m) : At P n z a x := by
  intro i
  have := address_lt i
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem Table.move {P : Program} {n R a b m : ℕ} {s z : Data}
    {M : Mat R (ZMod (radix P n))} (h : Table P n s a M) (fr : Frame s z b m)
    (apart : Apart a (R*R) b m) : Table P n z a M := by
  intro i j
  have hi := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at hi
  have := j.isLt
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
end

-- Solutions.DivBorrow
section
namespace XYSort.RAM.DV
open MS
theorem Bits.move {s z : Data} {p a x b m : ℕ}
    (h : Bits s p a x) (fr : Frame s z b m) (sep : Apart a p b m) :
    Bits z p a x := by
  intro i hi
  unfold Apart at sep
  rw [fr _ (by omega),h _ hi]

def diff (p x y c : ℕ) := (x+2^p-(y+c))%2^p

def borrow (x y c : ℕ) := if x<y+c then 1 else 0

variable {p x y c j k : ℕ}
theorem diff_eq (hx : x<2^p) (hy : y<2^p) (hc : c≤1) :
    x+2^p*borrow x y c = y+diff p x y c+c := by
  unfold diff borrow
  split
  next lt =>
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_one]
    omega
  next ge =>
    rw [show x+2^p-(y+c) = x-(y+c)+2^p by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mul_zero]
    omega

def BorrowAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j+2^(p-j)*borrow x y c=y/2^j+diff p x y c/2^j+k

theorem borrow_next (hj : j<p) (h : BorrowAt p x y c j k) :
    let t := (x/2^j%2+2)-(y/2^j%2+k)
    t%2=diff p x y c/2^j%2 ∧ BorrowAt p x y c (j+1) (1-t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [BorrowAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem borrow_last (hx : x<2^p) (hy : y<2^p) (h : BorrowAt p x y c p k) :
    k=borrow x y c := by
  have hd : diff p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2.symm

end XYSort.RAM.DV
end

-- Solutions.DivSubtract
section
namespace XYSort.RAM.DV
open MS
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
set_option maxHeartbeats 800000 in
theorem subtract_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape subtract s (3+((12+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (diff p x y c) ∧ z.reg 37=borrow x y c := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (diff p x y c) ∧ BorrowAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s subInit
  have ez₀ : Exec P X Y tape (straight subInit) s 3 z₀ := straight_exec P X Y subInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,subInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,subInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,subInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [BorrowAt,hc] using diff_eq hx hy hc
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight subOps) w 12 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w subOps
    have ev : Exec P X Y τ (straight subOps) w 12 v := straight_exec P X Y subOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,subOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := (x/2^j%2+2)-(y/2^j%2+w.reg 37)
    have hc' := cw.1
    have t₁ : y/2^j%2+w.reg 37≤x/2^j%2+2 := by omega
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=1-t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      have s₁ := safe_sub t₁ (show x/2^j%2+2<radix P n by omega)
      have s₂ := safe_sub (show t/2≤1 by omega) (show 1<radix P n by omega)
      unfold t at s₂ t₂ ⊢
      simp (config := {decide := true}) only [v,subOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,unit,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2+w.reg 37<radix P n by omega),
        s₁,s₂,Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))/2<radix P n by omega),
        Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))%2<radix P n by omega),
        forall_const,and_self]
    have more := borrow_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change BorrowAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight subOps) I 12 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,borrow_last hx hy cz⟩

end XYSort.RAM.DV
end

-- Solutions.DivNewton
section
namespace XYSort.DivNewton
def step (S y r : ℕ) := r * (2*S-y*r) / S

def iterate (S y seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j+1 => step S y (iterate S y seed j)

variable {S x y r seed u p a b : ℕ}
theorem residual (h : y*r≤S) :
    y*step S y r ≤ S ∧
    (S-y*step S y r)*S = (S-y*r)^2 + y*(r*(2*S-y*r)%S) := by
  have ident : y*(r*(2*S-y*r))+(S-y*r)^2 = S*S := by
    rw [show 2*S-y*r = S+(S-y*r) by omega]
    have t : y*r+(S-y*r)=S := by omega
    calc
      _ = y*r*S + (y*r+(S-y*r))*(S-y*r) := by ring
      _ = (y*r+(S-y*r))*S := by rw [t, Nat.mul_comm S (S-y*r)]; exact (Nat.add_mul ..).symm.trans (by rw [t])
      _ = _ := by rw [t]
  have eq := congrArg (fun z : ℕ => y*z) (Nat.mod_add_div (r*(2*S-y*r)) S)
  rw [Nat.mul_add, Nat.mul_comm S (_ / _),← Nat.mul_assoc] at eq
  have le : y*step S y r ≤ S := by
    by_cases hS : S=0
    · simp [step,hS]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hS)
    unfold step
    omega
  refine ⟨le,?_⟩
  rw [Nat.sub_mul]
  unfold step
  omega

private theorem shrink (hS : 0<S) (h : y*r≤S) (cur : a*(S-y*r)≤S)
    (gain : 4*b ≤ 3*(a*a)) (room : 4*b*y≤S) :
    y*step S y r≤S ∧ b*(S-y*step S y r)≤S := by
  obtain ⟨bound,eq⟩ := residual h
  refine ⟨bound,Nat.le_of_mul_le_mul_right ?_ hS⟩
  rw [Nat.mul_assoc,eq]
  have h₁ := Nat.mul_le_mul_right ((S-y*r)^2) gain
  have h₂ := Nat.mul_le_mul cur cur
  have h₃ := Nat.mul_le_mul room (Nat.mod_lt (r*(2*S-y*r)) hS).le
  nlinarith only [h₁,h₂,h₃]

theorem half (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 8*y≤S) (j : ℕ) :
    y*iterate S y seed j≤S ∧ 2*(S-y*iterate S y seed j)≤S := by
  induction j with
  | zero => exact ⟨h,ini⟩
  | succ j ih => exact shrink hS ih.1 ih.2 (by decide) room

private theorem double_steps (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 16*2^u*y≤S) (j : ℕ) :
    y*iterate S y seed (2+j)≤S ∧
    (2*2^(min u (2^j)))*(S-y*iterate S y seed (2+j))≤S := by
  induction j with
  | zero =>
    have space : 16*y≤S := (Nat.mul_le_mul_right y
      (Nat.le_mul_of_pos_right 16 (by positivity))).trans room
    have fst := shrink (b:=3) hS h ini (by decide) (by omega)
    have snd := shrink (b:=4) hS fst.1 fst.2 (by decide) (by omega)
    have fac : 2*2^min u (2^0) ≤ 4 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (show min u (2^0)≤1 by omega))
    exact ⟨snd.1,(Nat.mul_le_mul_right _ fac).trans snd.2⟩
  | succ j ih =>
    apply shrink hS ih.1 ih.2
    · have le : min u (2^(j+1)) ≤ min u (2^j)+min u (2^j) := by
        rw [pow_succ]
        omega
      have ht := Nat.pow_le_pow_right (show 0<2 by decide) le
      rw [pow_add 2 (min u (2^j))] at ht
      nlinarith only [ht, Nat.zero_le (2^min u (2^j)*2^min u (2^j))]
    · apply le_trans _ room
      apply Nat.mul_le_mul_right
      have := Nat.pow_le_pow_right (show 0<2 by decide) (min_le_left u (2^(j+1)))
      omega

theorem estimate (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 16*2^u*y≤S) (j : ℕ) (depth : u≤2^j) (hx : x<2^u) :
    y*iterate S y seed (2+j)≤S ∧ x*(S-y*iterate S y seed (2+j))≤S := by
  obtain ⟨b,e⟩ := double_steps hS h ini room j
  rw [min_eq_left depth] at e
  exact ⟨b,(Nat.mul_le_mul_right _ (show x≤2*2^u by omega)).trans e⟩

theorem quotient_bounds (hS : 0<S) (hy : 0<y) (h : y*r≤S) (approx : x*(S-y*r)≤S) :
    (x*r/S)*y ≤ x ∧ x < (x*r/S+2)*y := by
  have eq := Nat.mod_add_div (x*r) S
  have e : x*S = x*(S-y*r) + y*(x*r%S) + (x*r/S)*y*S := by
    rw [Nat.mul_sub]
    have t := Nat.mul_le_mul_left x h
    nlinarith only [Nat.sub_add_cancel t,congrArg (fun z : ℕ => y*z) eq]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hS
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := S)
    have m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt (x*r) hS) hy
    have n : S ≤ y*S := Nat.le_mul_of_pos_left S hy
    nlinarith only [e,m,n,approx]

theorem corrected {q : ℕ} (h : q*y ≤ x) (h' : x < (q+2)*y) :
    x/y = (if y≤x-q*y then q+1 else q) ∧
    x%y = (if y≤x-q*y then x-q*y-y else x-q*y) := by
  have mod := Nat.mod_add_div x y
  rw [Nat.mul_comm y] at mod
  split
  next yes =>
    have e : x/y=q+1 := Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega) h'
    rw [e,Nat.succ_mul] at mod
    exact ⟨e,by omega⟩
  next no =>
    have e : x/y=q := Nat.div_eq_of_lt_le h (by rw [Nat.succ_mul]; omega)
    rw [e] at mod
    exact ⟨e,by omega⟩

def grid (p : ℕ) := 2^(p-1)

def start (p y : ℕ) := 2^(p-2-Nat.log 2 y)

def reciprocal (p y j : ℕ) := iterate (grid p) y (start p y) j

theorem grid_pos (p : ℕ) : 0 < grid p := Nat.pow_pos (by decide)

theorem grid_eq (hp : 0<p) : 2*grid p = 2^p := by
  unfold grid
  rw [Nat.mul_comm,← pow_succ,Nat.sub_add_cancel hp]

theorem start_ok (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤p) :
    y*start p y ≤ grid p ∧ 2*(grid p-y*start p y) ≤ grid p := by
  have h := Nat.log_lt_of_lt_pow hy.ne' yf
  have low := Nat.pow_log_le_self 2 hy.ne'
  have high := Nat.lt_pow_succ_log_self (b:=2) (by decide) y
  have one := Nat.mul_le_mul_right (start p y) low
  have two := Nat.mul_le_mul_right (start p y) high.le
  have e : 2^(Nat.log 2 y+1)*start p y = grid p := by
    unfold grid start
    rw [← pow_add,show Nat.log 2 y+1+(p-2-Nat.log 2 y)=p-1 by omega]
  rw [e] at two
  rw [pow_succ, Nat.mul_comm _ 2,Nat.mul_assoc] at e
  omega

theorem precision (yf : y<2^u) (hp : 2*u+5≤p) : 16*2^u*y≤grid p := by
  have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 4+u+u≤p-1 by omega)
  rw [pow_add 2 (4+u),pow_add 2 4] at le
  exact (Nat.mul_le_mul_left _ yf.le).trans le

theorem rec_bounds (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤p) (j : ℕ) :
    reciprocal p y j < 2^p ∧ 0 < y*reciprocal p y j ∧ y*reciprocal p y j ≤ grid p := by
  obtain ⟨b,e⟩ := start_ok hy yf hp
  have t := precision yf hp
  have lo : 16*y≤grid p := (Nat.mul_le_mul_right y
    (Nat.le_mul_of_pos_right 16 (by positivity))).trans t
  have g := grid_pos p
  have eq := grid_eq (show 0<p by omega)
  obtain ⟨bound,er⟩ := half g b e (by omega) j
  unfold reciprocal
  have h := Nat.le_mul_of_pos_left (iterate (grid p) y (start p y) j) hy
  omega

theorem rec_next (y : ℕ) (hp : 2*u+5≤p) (j : ℕ) :
    reciprocal p y (j+1) =
      reciprocal p y j * (2^p - y*reciprocal p y j) / 2^(p-1) := by
  unfold reciprocal
  rw [iterate, step, grid_eq (by omega)]
  rfl

theorem divide (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤p)
    (j : ℕ) (depth : u≤2^j) :
    let q := x*reciprocal p y (2+j) / 2^(p-1)
    q*y≤x ∧ x < (q+2)*y ∧
    x/y = (if y≤x-q*y then q+1 else q) ∧
    x%y = (if y≤x-q*y then x-q*y-y else x-q*y) := by
  obtain ⟨b,e⟩ := start_ok hy yf hp
  obtain ⟨bound,er⟩ := estimate (grid_pos p) b e (precision yf hp) j depth xf
  obtain ⟨lo,hi⟩ := quotient_bounds (grid_pos p) hy bound er
  exact ⟨lo,hi,corrected lo hi⟩

theorem depth {K d : ℕ} (hp : 2*u+5 ≤ K^d) : u ≤ 2^(K*d) := by
  have h := Nat.pow_le_pow_left (@Nat.lt_two_pow_self K).le d
  rw [←pow_mul] at h
  omega

end XYSort.DivNewton
end

-- Solutions.FastPlate
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dot {m : ℕ} (x y : Fin R → ZMod m) (u : ℕ) :=
  ∑ t : Fin R, if t.val < u then y t * x t else 0

theorem dot_succ {m : ℕ} (x y : Fin R → ZMod m) (u : Fin R) :
    dot x y (u.val+1) = dot x y u.val + y u * x u := by
  have split (t : Fin R) : (if t.val < u.val+1 then y t*x t else 0) =
      (if t.val < u.val then y t*x t else 0) + (if t=u then y t*x t else 0) := by
    by_cases h : t=u
    · subst t; simp
    · have ne : t.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,show t.val < u.val+1 ↔ t.val < u.val by omega]
  unfold dot
  simp_rw [split,sum_add_distrib]
  simp

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<7 ∨ j=9 ∨ j=10 ∨ 16<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem dot_correct {e : ℕ} (x y : Fin R → ZMod (radix P n))
    (hR : 0<R) (size : R<radix P n)
    (rr : s.reg 8=0) (rs : s.reg 10=R-1) (ru : s.reg 1=1) (rz : s.reg 7=0)
    (ra : s.reg 5=a) (rc : s.reg 6=c) (re : s.reg 27=e)
    (ha : ∀ t : Fin R, a+t.val*e < radix P n) (hc : c+R < radix P n)
    (hx : ∀ t : Fin R, s.mem (a+t.val*e)=(x t).val)
    (hy : ∀ t : Fin R, s.mem (c+t.val)=(y t).val) :
    ∃ z, Exec P X Y tape dotCmd s (10*R+2) z ∧ Hold s z ∧
      z.reg 7=(∑ t, y t*x t).val := by
  let I (u : ℕ) (v : Data) := Hold s v ∧ v.reg 7=(dot x y u).val
  have init : I 0 s := ⟨⟨rfl,fun _ _ => rfl⟩,by simp [dot,rz]⟩
  have step (u : ℕ) (hu : u<R) (v : Data) (w : ℕ → Fin (radix P n))
      (start : v.reg 8=0+u) (stop : v.reg 10=0+R-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ z, Exec P X Y w (straight dotCode) v 7 z ∧ z.reg 8=0+u ∧
        z.reg 10=0+R-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 8 (0+u+1)) := by
    let t : Fin R := ⟨u,hu⟩
    obtain ⟨⟨mem,stay⟩,sum⟩ := inv
    let z := calculate P X Y w v dotCode
    have keep (j : ℕ) (hj : j<7 ∨ 7<j ∧ j<11 ∨ 16<j) : z.reg j=v.reg j := by
      simp only [z,calculate,dotCode,Prim.eval,Data.write,show j ≠ 7 by omega,
        show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
        show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,if_false]
    refine ⟨z,straight_exec P X Y dotCode w v,(keep 8 (by decide)).trans start,
      (keep 10 (by decide)).trans stop,(keep 1 (by decide)).trans one,⟨mem,?_⟩,?_⟩
    · intro j hj
      exact (show (z.write _ 8 _).reg j = z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (stay j hj))
    have sa : a+u*e < radix P n := ha t
    have se : u*e < radix P n := by omega
    have sc : c+u < radix P n := by omega
    have xm : s.mem (a+u*e)=(x t).val := hx t
    have ym : s.mem (c+u)=(y t).val := hy t
    have out : (dot x y (u+1)).val = ((dot x y u).val + ((y t).val * (x t).val % radix P n)) % radix P n :=
      (congrArg ZMod.val (dot_succ x y t)).trans (by rw [ZMod.val_add,ZMod.val_mul])
    simp (config := {decide:=true}) only [z,calculate,dotCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,start,zero_add,sum,stay 5 (by decide),stay 6 (by decide),
      stay 27 (by decide),ra,rc,re,mem,Nat.mod_eq_of_lt se,Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sc,xm,ym,Nat.mod_eq_of_lt (x t).val_lt,Nat.mod_eq_of_lt (y t).val_lt,out]
  obtain ⟨z,run,_,_,_,keep,out⟩ := exec_range (cur:=8) (last:=10) (one:=1) (base:=0) (m:=R)
    P X Y tape s (straight dotCode) I 7 (by decide) (by decide) (by omega) (by omega)
      rr (by omega) ru init step
  refine ⟨z,run,keep,?_⟩
  simpa [dot, Fin.isLt] using out

end XYSort.RAM.FM
end

-- Solutions.FastCell
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 800000 in
theorem cell_correct (i : Vec R d) (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s) (ri : s.reg 2=address i)
    (ra : s.reg 22=a) (rr : s.reg 25=R) (rc : s.reg 26=c)
    (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hc : c+R*R < radix P n)
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape cell s (10+(10*R+2)) z ∧
      z.reg 2 = address i ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 7=(plate M j x i).val := by
  let v := calculate P X Y tape s prepareDot
  let A := a+(address i-(i j).val*R^j.val)
  let C := c+(i j).val*R
  have eq (t : Fin R) : A+t.val*R^j.val=a+address (Function.update i j t) := by
    rw [address_update,address_digit,← Nat.add_assoc]
  have off (t : Fin R) : A+t.val*R^j.val<radix P n := by
    rw [eq]; have := address_lt (Function.update i j t); omega
  have le := Nat.mul_le_mul_right (R^j.val) (Nat.mod_le (address i/R^j.val) R)
  rw [address_digit] at le
  have digit := le.trans (Nat.div_mul_le_self ..)
  have ai := address_lt i
  have di := Nat.div_le_self (address i) (R^j.val)
  have row := Nat.mul_le_mul_right R (show (i j).val+1≤R from (i j).isLt)
  rw [Nat.succ_mul] at row
  have hR := (i j).isLt
  have cc : C+R < radix P n := by unfold C; omega
  have keep (k : ℕ) (hk : k<3 ∨ k=9 ∨ 10<k) : v.reg k=s.reg k := by
    simp only [v,calculate,prepareDot,Prim.eval,Data.write,show k ≠ 3 by omega,
      show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 10 by omega,if_false]
  have setup : v.reg 10=R-1 ∧ v.reg 5=A ∧ v.reg 6=C := by
    have part := off (i j)
    have mA : A < radix P n := by omega
    have mC : C < radix P n := by omega
    unfold A at mA
    unfold C at mC
    simp (config := {decide:=true}) only [v,calculate,prepareDot,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ri,rr,re,rc,ra,base.2.1,A,C,
      Nat.mod_eq_of_lt (show address i / R^j.val < radix P n by omega),address_digit,
      Nat.mod_eq_of_lt (show (i j).val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R < radix P n by omega),
      show address i + radix P n - (i j).val*R^j.val =
        address i - (i j).val*R^j.val + radix P n by omega,
      show R + radix P n - 1 = R-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show R-1 < radix P n by omega),
      Nat.mod_eq_of_lt (show address i-(i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt mA,Nat.mod_eq_of_lt mC,and_self]
  obtain ⟨z,run,⟨mem,k⟩,sum⟩ := dot_correct P X Y (dropTape tape 10) v
    (fun t => x (Function.update i j t)) (M (i j)) (by omega) (by omega)
    (by change 0%radix P n=0; simp) setup.1 base.2.1 (by change 0%radix P n=0; simp)
    setup.2.1 setup.2.2 re off cc
    (fun t => by rw [eq]; exact hx _) (fun t => hM _ _)
  refine ⟨z,.seq (straight_exec P X Y prepareDot tape s) run,
    (k 2 (by decide)).trans ri,?_,mem,sum⟩
  intro l hl
  exact (k l (by omega)).trans (keep l (by omega))

end XYSort.RAM.FM
end

-- Solutions.FastLayer
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem pass_correct (f : Cmd) (cost dst : ℕ)
    (y : Vec R d → ZMod (radix P n))
    (base : Base n s) (reg : 21<dst) (rb : s.reg dst=b) (rl : s.reg 24=R^d)
    (hb : b+R^d < radix P n)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 2=address i → Stable s v 21 → Frame s v b (R^d) →
      ∃ z, Exec P X Y w f v cost z ∧ z.reg 2 = address i ∧ Stable v z 21 ∧
        z.mem=v.mem ∧ z.reg 7=(y i).val) :
    ∃ z, Exec P X Y tape (pass dst f) s ((cost+2+3)*R^d+3) z ∧
      Stable s z 21 ∧ Frame s z b (R^d) ∧ At P n z b y := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b+i ∨ b+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (b+address l) = (y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (.seq f (straight (send dst))) v (cost+2) z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    obtain ⟨p,run,pi,stay,mem,out⟩ :=
      compute l v u (vi.trans al.symm) keep (fun j hj => inv.1 j (by omega))
    let z := calculate P X Y (dropTape u cost) p (send dst)
    have write (j : ℕ) : z.mem j =
        if j = b+i then (y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,send,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(stay dst (by omega)).trans ((keep dst (by omega)).trans rb),
        pi,al,Nat.mod_eq_of_lt (show b+i < radix P n by omega),out,mem]
    refine ⟨z,.seq run (straight_exec P X Y (send dst) _ p),pi.trans al,?_,?_,?_⟩
    · intro j hj
      exact (show z.reg j=p.reg j from if_neg (by omega)).trans (stay j hj)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (.seq f (straight (send dst))) (cost+2) I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

def layerCost (R d : ℕ) := ((10+(10*R+2)+2+3)*R^d+3)+((2+2+3)*R^d+3)

theorem layer_correct (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape layer s (layerCost R d) z ∧ Stable s z 21 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (plate M j x) := by
  obtain ⟨v, run, stay, fr, out⟩ := pass_correct P X Y tape s cell (10+(10*R+2)) 23
    (plate M j x) base (by decide) rb rl hb
    (fun i v w vi keep fr => cell_correct P X Y w v i j (base_keep base keep) vi
      ((keep 22 (by decide)).trans ra) ((keep 25 (by decide)).trans rr)
      ((keep 26 (by decide)).trans rc) ((keep 27 (by decide)).trans re)
      ha hc (hx.move fr sep) (hM.move fr tab))
  obtain ⟨z, run', stay', fr', out'⟩ := pass_correct P X Y
    (dropTape tape ((10+(10*R+2)+2+3)*R^d+3)) v (straight copy) 2 22
    (plate M j x) (base_keep base stay) (by decide) ((stay 22 (by decide)).trans ra)
    ((stay 24 (by decide)).trans rl) ha (by
      intro i p w vi keep fp
      let q := calculate P X Y w p copy
      refine ⟨q,straight_exec P X Y copy w p,vi,?_,rfl,?_⟩
      · intro k hk
        simp only [q,calculate,copy,Prim.eval,Data.write,show k ≠ 3 by omega,
          show k ≠ 7 by omega,if_false]
      have := address_lt i
      have m := (fp (b+address i) (by unfold Apart at sep; omega)).trans (out i)
      simp (config := {decide:=true}) only [q,calculate,copy,Prim.eval,Data.write,Op.eval,
        if_false,if_true,(keep 23 (by decide)).trans ((stay 23 (by decide)).trans rb),
        vi,Nat.mod_eq_of_lt (show b+address i<radix P n by omega),m,
        Nat.mod_eq_of_lt (plate M j x i).val_lt])
  exact ⟨z,.seq run run',fun i hi => (stay' i hi).trans (stay i hi),
    fun k ka kb => (fr' k ka).trans (fr k kb),out'⟩

end XYSort.RAM.FM
end

-- Solutions.FastTensor
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def tensorCost (R d : ℕ) := 3+((layerCost R d+1+3)*d+2)

theorem tensor_correct
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (rd : s.reg 29=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape tensorCmd s (tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let I (u : ℕ) (v : Data) :=
    (∀ k, k<2 ∨ k=9 ∨ (21<k ∧ k≤26) ∨ 29<k → v.reg k=s.reg k) ∧
    (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → v.mem k=s.mem k) ∧
    v.reg 27=R^u ∧ Table P n v c M ∧ At P n v a (sweep M x u)
  let v := calculate P X Y tape s initTensor
  have init : I 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,?_,hM,hx⟩
    · intro k hk
      simp only [v,calculate,initTensor,Prim.eval,Data.write,show k ≠ 27 by omega,
        show k ≠ 28 by omega,show k ≠ 29 by omega,if_false]
    · exact (Nat.mod_eq_of_lt (show 1<radix P n by omega)).trans (pow_zero R).symm
  have stop : v.reg 29=0+d-1 := by
    change (s.reg 29+radix P n-s.reg 1)%radix P n=_
    rw [rd,base.2.1,show d+radix P n-1=d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  have step (i : ℕ) (hi : i<d) (p : Data) (w : ℕ → Fin (radix P n))
      (st : p.reg 28=0+i) (sp : p.reg 29=0+d-1) (unit : p.reg 1=1)
      (inv : I i p) :
      ∃ q, Exec P X Y w tensorBody p (layerCost R d+1) q ∧
        q.reg 28=0+i ∧ q.reg 29=0+d-1 ∧ q.reg 1=1 ∧
        I (i+1) (q.write (radix P n) 28 (0+i+1)) := by
    obtain ⟨keep,frame,re,tbl,arr⟩ := inv
    have bp : Base n p := ⟨(keep 0 (by decide)).trans base.1,unit,
      (keep 9 (by decide)).trans base.2.2⟩
    have pr := (keep 25 (by decide)).trans rr
    obtain ⟨r,run,stay,fr,out⟩ := layer_correct P X Y w p ⟨i,hi⟩ bp
      ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
      ((keep 24 (by decide)).trans rl) pr ((keep 26 (by decide)).trans rc) re
      ha hb hc sep tab arr tbl
    let q := r.write (radix P n) 27 (r.reg 27*r.reg 25)
    have eq : Exec P X Y (dropTape w (layerCost R d)) (.bin 27 .mul 27 25) r 1 q := .prim _
    refine ⟨q,.seq run eq,(stay 28 (by decide)).trans st,(stay 29 (by decide)).trans sp,
      (stay 1 (by decide)).trans unit,?_,fun k ka kb => (fr k ka kb).trans (frame k ka kb),
      ?_,?_,?_⟩
    · intro k hk
      exact (show (q.write _ 28 _).reg k=q.reg k from if_neg (by omega)).trans
        ((show q.reg k=r.reg k from if_neg (by omega)).trans
          ((stay k (by omega)).trans (keep k hk)))
    · change (r.reg 27*r.reg 25)%radix P n=_
      have le := Nat.pow_le_pow_right hr (show i+1≤d from hi)
      rw [stay 27 (by decide),stay 25 (by decide),pr,re,← pow_succ,Nat.mod_eq_of_lt (by omega)]
    · intro l j
      have row := Nat.mul_le_mul_right R (show l.val+1≤R from l.isLt)
      rw [Nat.succ_mul] at row
      have := j.isLt
      unfold Apart at ta tab
      exact (fr (c+l.val*R+j.val) (by omega) (by omega)).trans (tbl _ _)
    · rw [XYSort.Fast.sweep,dif_pos hi]
      exact out
  obtain ⟨z,run,_,_,_,keep,frame,_,_,arr⟩ := exec_range (cur:=28) (last:=29) (one:=1)
    (base:=0) (m:=d) P X Y (dropTape tape 3) v tensorBody I (layerCost R d+1)
    (by decide) (by decide) (by omega) (by omega) (by change 0%radix P n=0; simp)
    stop base.2.1 init step
  exact ⟨z,.seq (straight_exec P X Y initTensor tape s) run,
    fun k hk => keep k (by omega),frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastPoint
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
theorem pointwise_correct {n R d a b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+3, ∃ z, Exec P X Y tape pointwise s t z ∧ Stable s z 21 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < a+i ∨ a+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (a+address l) = (x l * y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight point) v 6 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i) (by omega)).trans (by simpa only [al] using hx l :
      s.mem (a+i) = (x l).val)
    have vy := (inv.1 (b+i) (by unfold Apart at sep; omega)).trans (by simpa only [al] using hy l :
      s.mem (b+i) = (y l).val)
    let z := calculate P X Y u v point
    have write (j : ℕ) : z.mem j =
        if j = a+i then (x l * y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,point,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        vi,Nat.mod_eq_of_lt (show a+i < radix P n by omega),
        Nat.mod_eq_of_lt (show b+i < radix P n by omega),vx,vy,
        Nat.mod_eq_of_lt (ZMod.val_lt (x l)),Nat.mod_eq_of_lt (ZMod.val_lt (y l)), ZMod.val_mul]
    refine ⟨z,straight_exec P X Y point u v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,point,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight point) 6 I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨_,by omega,z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

end XYSort.RAM.FM
end

-- Solutions.FastDispatch
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem dispatch_correct {src mat : ℕ}
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (hs : 29<src) (hm : 29<mat)
    (base : Base n s)
    (ra : s.reg src=a) (rb : s.reg 32=b) (rl : s.reg 33=R^d)
    (rr : s.reg 34=R) (rc : s.reg mat=c) (rd : s.reg 35=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape (dispatch src mat) s (6+tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let p := calculate P X Y tape s (dispatchCode src mat)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,dispatchCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 29 by omega,if_false]
  have rfit : R≤R^d := Nat.le_self_pow (show d≠0 by omega) R
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d ∧ p.reg 25=R ∧
      p.reg 26=c ∧ p.reg 29=d := by
    simp (config := {decide := true}) only [p,calculate,dispatchCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rc,base.2.2,Nat.add_zero,show mat≠22 by omega,
      show mat≠23 by omega,show mat≠24 by omega,show mat≠25 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),Nat.mod_eq_of_lt (show R<radix P n by omega),
      Nat.mod_eq_of_lt (show c<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨pa,pb,pl,pr,pc,pd⟩ := regs
  obtain ⟨z,run,stay,frame,out⟩ := tensor_correct P X Y (dropTape tape 6) p
    (base_keep base keep) pa pb pl pr pc pd hr hd fit ha hb hc sep tab hx hM ta
  exact ⟨z,.seq (straight_exec P X Y (dispatchCode src mat) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩

theorem runPoint_correct {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 30=a) (rb : s.reg 31=b) (rl : s.reg 33=R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+6, ∃ z, Exec P X Y tape runPoint s t z ∧ Stable s z 29 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let p := calculate P X Y tape s pointCode
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,pointCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,if_false]
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d := by
    simp (config := {decide := true}) only [p,calculate,pointCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),and_self]
  obtain ⟨t,ht,z,run,stay,frame,out⟩ := pointwise_correct P X Y (dropTape tape 3) p
    (base_keep base keep) regs.1 regs.2.1 regs.2.2 ha hb sep hx hy
  exact ⟨3+t,by omega,z,.seq (straight_exec P X Y pointCode tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩

end XYSort.RAM.FM
end

-- Solutions.FastKernel
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem kernel_cost {q : ℕ} (hr : 0 < R) (hq : q ≤ 20*R^d+6) :
    (6+tensorCost R d)+((6+tensorCost R d)+(q+(6+tensorCost R d))) ≤
      (30*R+200)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.pow_pos hr
  have hdn := Nat.mul_le_mul_left d hn
  rw [Nat.mul_one,Nat.mul_comm d] at hdn
  rw [tensorCost,layerCost]
  ring_nf
  omega

theorem kernel_correct
    {x y : Vec R d → ZMod (radix P n)}
    {U V W : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 30=a) (rb : s.reg 31=a+R^d) (rc : s.reg 32=a+2*R^d)
    (rl : s.reg 33=R^d) (rr : s.reg 34=R) (rd : s.reg 35=d)
    (ru : s.reg 36=u) (rv : s.reg 37=v) (rw : s.reg 38=w)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+3*R^d < radix P n)
    (hu : u+R*R < radix P n) (hv : v+R*R < radix P n) (hw : w+R*R < radix P n)
    (su : Apart u (R*R) a (3*R^d)) (sv : Apart v (R*R) a (3*R^d))
    (sw : Apart w (R*R) a (3*R^d))
    (hx : At P n s a x) (hy : At P n s (a+R^d) y)
    (tU : Table P n s u U) (tV : Table P n s v V) (tW : Table P n s w W) :
    ∃ t ≤ (30*R+200)*(d+1)*R^d, ∃ z, Exec P X Y tape kernel s t z ∧
      Stable s z 29 ∧ Frame s z a (3*R^d) ∧ At P n z a (op U V W x y) := by
  unfold Apart at su sv sw
  have ha' : a+R^d < radix P n := by omega
  have hb' : (a+R^d)+R^d < radix P n := by omega
  have hc' : (a+2*R^d)+R^d < radix P n := by omega
  obtain ⟨p,r₁,k₁,f₁,o₁⟩ := dispatch_correct P X Y tape s (src:=30) (mat:=36)
    (by decide) (by decide) base ra rc rl rr ru rd hr hd fit ha' hc' hu
    (.inl (by omega)) (by unfold Apart; omega) hx tU (by unfold Apart; omega)
  have s₁ : Frame s p a (3*R^d) := fun i hi => f₁ i (by omega) (by omega)
  have y₁ : At P n p (a+R^d) y := by
    intro i
    have := address_lt i
    exact (f₁ _ (by omega) (by omega)).trans (hy i)
  let w₁ := dropTape tape (6+tensorCost R d)
  obtain ⟨q,r₂,k₂,f₂,o₂⟩ := dispatch_correct P X Y w₁ p (src:=31) (mat:=37)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 31 (by decide)).trans rb)
    ((k₁ 32 (by decide)).trans rc) ((k₁ 33 (by decide)).trans rl) ((k₁ 34 (by decide)).trans rr)
    ((k₁ 37 (by decide)).trans rv) ((k₁ 35 (by decide)).trans rd) hr hd fit hb' hc' hv
    (.inl (by omega)) (by unfold Apart; omega) y₁ (tV.move s₁ sv) (by unfold Apart; omega)
  have s₂ : Frame s q a (3*R^d) :=
    fun i hi => (f₂ i (by omega) (by omega)).trans (s₁ i hi)
  have g₂ : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have x₂ : At P n q a (tensor U x) := by
    intro i
    have := address_lt i
    exact (f₂ _ (by omega) (by omega)).trans (o₁ i)
  let w₂ := dropTape w₁ (6+tensorCost R d)
  obtain ⟨t,ht,r,r₃,k₃,f₃,o₃⟩ := runPoint_correct P X Y w₂ q (base_keep base g₂)
    ((g₂ 30 (by decide)).trans ra) ((g₂ 31 (by decide)).trans rb)
    ((g₂ 33 (by decide)).trans rl) ha' hb' (.inl le_rfl) x₂ o₂
  have s₃ : Frame s r a (3*R^d) :=
    fun i hi => (f₃ i (by omega)).trans (s₂ i hi)
  have g₃ : Stable s r 29 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  obtain ⟨z,r₄,k₄,f₄,o₄⟩ := dispatch_correct P X Y (dropTape w₂ t) r (src:=30) (mat:=38)
    (by decide) (by decide) (base_keep base g₃) ((g₃ 30 (by decide)).trans ra)
    ((g₃ 32 (by decide)).trans rc) ((g₃ 33 (by decide)).trans rl) ((g₃ 34 (by decide)).trans rr)
    ((g₃ 38 (by decide)).trans rw) ((g₃ 35 (by decide)).trans rd) hr hd fit ha' hc' hw
    (.inl (by omega)) (by unfold Apart; omega) o₃ (tW.move s₃ sw) (by unfold Apart; omega)
  exact ⟨_,kernel_cost hr ht,z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),
    fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi => (f₄ i (by omega) (by omega)).trans (s₃ i hi),o₄⟩

end XYSort.RAM.FM
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem installList_props (M : Mat R ℤ) (is : List (Fin R × Fin R)) :
    ClockSafe (installList M is) ∧ ClockDeterministic (installList M is) := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons p is ih =>
    rcases p with ⟨i,j⟩
    unfold ClockSafe ClockDeterministic at *
    rw [installList,Cmd.clockSafe,Cmd.clockDeterministic,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem install_det (M : Mat R ℤ) : ClockDeterministic (install M) :=
  (installList_props M _).2

private theorem signed_word {r : ℕ} [NeZero r] (x : ℤ) :
    (x.toNat%r+r-(-x).toNat%r)%r = (x : ZMod r).val := by
  have hr : (-x).toNat%r ≤ x.toNat%r+r :=
    (Nat.mod_lt _ (NeZero.pos r)).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub hr,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
    ZMod.natCast_self,add_zero]
  have e : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  exact congrArg ZMod.val (by simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod r)) e)

private theorem matrix_off (i j : Fin R) :
    i.val*R+j.val < R*R := by
  have le := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at le
  omega

private theorem matrix_inj {i j k l : Fin R}
    (h : a+i.val*R+j.val = a+(k.val*R+l.val)) : (i,j)=(k,l) := by
  have e : i.val=k.val := by
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · have le := Nat.mul_le_mul_right R (show i.val+1≤k.val from lt)
      rw [Nat.succ_mul] at le
      omega
    · exact eq
    · have le := Nat.mul_le_mul_right R (show k.val+1 ≤ i.val from gt)
      rw [Nat.succ_mul] at le
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by change j.val=l.val; omega))

private theorem installList_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (is : List (Fin R × Fin R))
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ z, Exec P X Y tape (installList M is) s (6*is.length) z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ ∀ i j : Fin R, z.mem (a+i.val*R+j.val) =
        if (i,j)∈is then (M i j : ZMod (radix P n)).val else s.mem (a+i.val*R+j.val) := by
  induction is with
  | nil =>
    rw [installList,List.length_nil,mul_zero]
    exact ⟨s,.skip,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => if_neg (by simp) |>.symm⟩
  | cons p is ih =>
    obtain ⟨k,l⟩ := p
    obtain ⟨w,ew,sw,fw,tw⟩ := ih
    let z := calculate P X Y (dropTape tape (6*is.length)) w
      (installOps (k.val*R+l.val) (M k l))
    have ez : Exec P X Y (dropTape tape (6*is.length))
        (straight (installOps (k.val*R+l.val) (M k l))) w 6 z :=
      straight_exec P X Y _ _ _
    have off := matrix_off k l
    have w22 := (sw 22 (by decide)).trans ra
    have writes (m : ℕ) : z.mem m = if m=a+(k.val*R+l.val) then
        (M k l : ZMod (radix P n)).val else w.mem m := by
      simp (config := {decide := true}) only [z,installOps,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_true,if_false,w22,
        Nat.mod_eq_of_lt (show k.val*R+l.val<radix P n by omega),
        Nat.mod_eq_of_lt (show a+(k.val*R+l.val)<radix P n by omega),signed_word]
    rw [List.length_cons,Nat.mul_succ,installList]
    refine ⟨z,.seq ew ez,?_,?_,?_⟩
    · intro m hm
      simp only [z,installOps,calculate,Prim.eval,Data.write,Data.store,if_false,
        show m≠2 by omega,show m≠3 by omega,sw m hm]
    · intro m hm
      rw [writes,if_neg (by omega),fw _ hm]
    · intro i j
      simp only [writes,List.mem_cons]
      by_cases e : (i,j)=(k,l)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [if_pos (by omega),if_pos (Or.inl rfl)]
      · simp only [if_neg (fun eq => e (matrix_inj eq)),or_iff_right e,tw]

theorem install_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (_base : Base n s)
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+1, ∃ z, Exec P X Y tape (install M) s t z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  obtain ⟨z,ez,sz,fz,tz⟩ := installList_correct P X Y tape s M Finset.univ.toList ra ha
  refine ⟨_,?_,z,ez,sz,fz,?_⟩
  · simp only [Finset.length_toList, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_assoc]
    omega
  · intro i j
    simpa using tz i j

end XYSort.RAM.FM
end

-- Solutions.FastExponent
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n K d : ℕ}
private def digit (K x j : ℕ) := x/(2*K)^j%(2*K)

private def digPrefix (K x h : ℕ) := ∑ j ∈ range h, digit K x j * K^j

private def flag (K x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => if K ≤ digit K x h then 0 else flag K x h

private theorem flag_eq (K x h : ℕ) :
    flag K x h = if ∀ j : Fin h, digit K x j.val < K then 1 else 0 := by
  induction h with
  | zero => simp [flag]
  | succ h ih =>
    have iff : (∀ j : Fin (h+1), digit K x j.val < K) ↔
        (∀ j : Fin h, digit K x j.val < K) ∧ digit K x h < K := by
      constructor
      · intro H
        exact ⟨fun j => H j.castSucc,H (Fin.last h)⟩
      rintro ⟨g,w⟩ j
      by_cases e : j.val=h
      · rw [e]; exact w
      · exact g ⟨j.val,by omega⟩
    simp only [flag,ih,iff]
    split_ifs <;> grind

private theorem flag_full (i : Vec (2*K) d) :
    flag K (address i) d = (if Fits K i then 1 else 0) := by
  rw [flag_eq]
  simp only [digit,address_digit,Fits]

private theorem prefix_full (i : Vec (2*K) d) :
    digPrefix K (address i) d = exponent K i := by
  rw [digPrefix,← Fin.sum_univ_eq_sum_range (fun j => digit K (address i) j*K^j)]
  simp only [digit,address_digit,exponent]

private theorem prefix_next (K x j : ℕ) :
    digPrefix K x (j+1) = digPrefix K x j + digit K x j*K^j := sum_range_succ _ _

private theorem prefix_lt (x h : ℕ) (hk : 2≤K) :
    digPrefix K x h < (2*K)^h := by
  induction h with
  | zero => simp [digPrefix]
  | succ j ih =>
    have dg : digit K x j < 2*K := Nat.mod_lt _ (by omega)
    have le := Nat.mul_le_mul_right ((2*K)^j) dg
    rw [Nat.succ_mul, Nat.mul_comm (2*K) (_^_)] at le
    have sub := Nat.mul_le_mul_left (digit K x j) (Nat.pow_le_pow_left (show K≤2*K by omega) j)
    rw [prefix_next,pow_succ]
    omega

theorem axis_room {R : ℕ} (hk : 2≤K) (space : 4*((2*K)^d)^3+2<R) :
    (2*K)^d+1<R ∧ d+1<R ∧ 1<R := by
  have le : (2*K)^d ≤ ((2*K)^d)^3 := Nat.le_self_pow (by decide) _
  have lt : d < (2*K)^d := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

theorem exponent_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Vec (2*K) d)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (base : Base n s) (ri : s.reg 20=address i)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d) :
    ∃ u ≤ 30*(d+1), ∃ z, Exec P X Y tape exponentCmd s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=exponent K i ∧ z.reg 3=(if Fits K i then 1 else 0) := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  let x := address i
  have addr : x < radix P n := (address_lt i).trans (by omega)
  let I := fun (j : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=digPrefix K x j ∧
    w.reg 3=flag K x j ∧ w.reg 5=K^j ∧ w.reg 6=(2*K)^j
  let y := calculate P X Y tape s expInit
  have ey : Exec P X Y tape (straight expInit) s 5 y := straight_exec P X Y expInit tape s
  have sy (l : ℕ) (hl : l<2 ∨ 6<l) : y.reg l = s.reg l := by
    simp only [y,expInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega]
  have start : I 0 y := by
    refine ⟨rfl,fun j hj => sy j (by omega),?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [y,expInit,calculate,Prim.eval,Data.write,digPrefix,flag,
        Nat.mod_eq_of_lt one]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 4=1+j) (stop : w.reg 27=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ b, Exec P X Y τ expStep w 8 b ∧ b.reg 4=1+j ∧ b.reg 27=1+d-1 ∧ b.reg 1=1 ∧
        I (j+1) (b.write (radix P n) 4 (1+j+1)) := by
    obtain ⟨mw,sw,w2,w3,w5,w6⟩ := inv
    let v := calculate P X Y τ w expOps
    have ev : Exec P X Y τ (straight expOps) w 6 v := straight_exec P X Y expOps τ w
    have sv (l : ℕ) (hl : l<2 ∨ l=3 ∨ l=4 ∨ 8<l) : v.reg l=w.reg l := by
      simp only [v,expOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,
        show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
    have quot : x/(2*K)^j < radix P n := (Nat.div_le_self _ _).trans_lt addr
    have dg : digit K x j < radix P n := (Nat.mod_le _ _).trans_lt quot
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have ph := (prefix_lt x (j+1) hk).trans bp
    have high : digPrefix K x j + digit K x j*K^j <radix P n := (prefix_next K x j) ▸ ph
    have mul : digit K x j*K^j<radix P n := by omega
    have vals : v.reg 2=digPrefix K x (j+1) ∧ v.reg 5=K^(j+1) ∧ v.reg 6=(2*K)^(j+1) ∧
        v.reg 7=digit K x j := by
      have h20 : w.reg 20=x := (sw 20 (by decide)).trans ri
      have h25 := (sw 25 (by decide)).trans r25
      have h26 := (sw 26 (by decide)).trans r26
      rw [pow_succ] at bp kp
      unfold digit at dg high mul
      simp (config := {decide := true}) only [v,expOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w5,w6,h20,h25,h26,Nat.mod_eq_of_lt quot,Nat.mod_eq_of_lt dg,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
        prefix_next,digit,pow_succ,and_self]
    have v26 := (sv 26 (by decide)).trans ((sw 26 (by decide)).trans r26)
    have choose : ∃ b, Exec P X Y (dropTape τ 6) expFlag v 2 b ∧ b.mem=v.mem ∧
        (∀ l, l≠3 → b.reg l=v.reg l) ∧ b.reg 3=flag K x (j+1) := by
      rw [flag]
      split
      next yes =>
        have le : v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact yes
        refine ⟨_,.ifTrue le (.prim _),rfl,fun _ h => if_neg h,Nat.zero_mod _⟩
      next no =>
        have gt : ¬ v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact no
        exact ⟨v,.ifFalse gt .skip,rfl,fun _ _ => rfl,(sv _ (by decide)).trans w3⟩
    obtain ⟨b,eb,mb,sb,b3⟩ := choose
    refine ⟨b,.seq ev eb,?_,?_,?_,mb.trans mw,?_,?_,?_,?_,?_⟩
    · rw [sb _ (by decide),sv _ (by decide),cur]
    · rw [sb _ (by decide),sv _ (by decide),stop]
    · rw [sb _ (by decide),sv _ (by decide),unit]
    · intro l hl
      exact (show (b.write (radix P n) 4 (1+j+1)).reg l=b.reg l from if_neg (by omega)).trans
        ((sb l (by omega)).trans ((sv l (by omega)).trans (sw l hl)))
    · exact (sb _ (by decide)).trans vals.1
    · exact b3
    · exact (sb _ (by decide)).trans vals.2.1
    · exact (sb _ (by decide)).trans vals.2.2.1
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,_⟩ := exec_range (base:=1) (m:=d) (cur:=4) (last:=27) (one:=1)
    P X Y (dropTape tape 5) y expStep I 8 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sy 27 (by decide)).trans (by omega))
    ((sy 1 (by decide)).trans base.2.1) start step
  exact ⟨_,by omega,z,.seq ey ez,mz,sz,z2.trans (prefix_full i),z3.trans (flag_full i)⟩

end XYSort.RAM.FM
end

-- Solutions.FastPad
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d : ℕ}
theorem fits_exponent_lt {i : Vec (2*K) d} (h : Fits K i) :
    exponent K i < K^d := by
  let j : Vec K d := fun l => ⟨(i l).val,h l⟩
  have e : address j=exponent K i := by
    unfold address
    rw [finFunctionFinEquiv_apply]
    rfl
  exact e ▸ address_lt j

private theorem padRead_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a x : ℕ) (i : Vec (2*K) d)
    (af : a+K^d<radix P n)
    (r2 : s.reg 2=exponent K i) (r3 : s.reg 3=(if Fits K i then 1 else 0))
    (r9 : s.reg 9=0) (ra : s.reg 22=a)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape padRead s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2 = ((source K x i : ZMod (radix P n))).val := by
  by_cases h : Fits K i
  · have gt : ¬s.reg 3≤s.reg 9 := by rw [r3,if_pos h,r9]; decide
    let z := calculate P X Y (dropTape tape 1) s padLoad
    have ex : Exec P X Y (dropTape tape 1) (straight padLoad) s 2 z :=
      straight_exec P X Y padLoad _ _
    refine ⟨4,le_rfl,z,.ifFalse gt ex,rfl,?_,?_⟩
    · intro l hl
      simp only [z,padLoad,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega]
    have bound := fits_exponent_lt h
    simp (config := {decide := true}) only [z,padLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,r2,ra,Nat.mod_eq_of_lt (show a+exponent K i < radix P n by omega),
      src _ bound,source,if_pos h,ZMod.val_natCast]
  · have le : s.reg 3≤s.reg 9 := by rw [r3,if_neg h,r9]
    refine ⟨2,by decide,_,.ifTrue le (.prim _),rfl,fun l hl => if_neg (by omega),?_⟩
    change 0 % radix P n = _
    simp [source,h]

set_option maxHeartbeats 800000 in
theorem pad_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b x : ℕ)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (r24 : s.reg 24=(2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 60*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape padCmd s u z ∧ Stable s z 29 ∧
      Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  have pos : 0 < (2*K)^d := by positivity
  let I := fun (j : ℕ) (w : Data) =>
    Stable s w 21 ∧ Frame s w b ((2*K)^d) ∧
    ∀ i : Vec (2*K) d, address i < j →
      w.mem (b+address i) = ((source K x i : ZMod (radix P n))).val
  let y := calculate P X Y tape s padInit
  have ey : Exec P X Y tape (straight padInit) s 2 y := straight_exec P X Y padInit tape s
  have sy : Stable s y 21 := by
    intro l hl
    simp only [y,padInit,calculate,Prim.eval,Data.write,if_false,show l≠20 by omega,
      show l≠21 by omega]
  have y20 : y.reg 20=0 := by simp [y,padInit,calculate,Prim.eval,Data.write]
  have y21 : y.reg 21=0+(2*K)^d-1 := by
    simp (config := {decide := true}) only [y,padInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r24,base.2.1,show (2*K)^d+radix P n-1 = (2*K)^d-1+radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show (2*K)^d-1<radix P n by omega),zero_add]
  have start : I 0 y := ⟨sy,fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (j : ℕ) (hj : j<(2*K)^d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+j) (stop : w.reg 21=0+(2*K)^d-1) (unit : w.reg 1=1)
      (inv : I j w) :
      ∃ t z, Exec P X Y τ padStep w t z ∧ 0≤t ∧ t≤30*(d+1)+6 ∧
        z.reg 20=0+j ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (j+1) (z.write (radix P n) 20 (0+j+1)) := by
    obtain ⟨sw,mw,atw⟩ := inv
    let i : Vec (2*K) d := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((2*K)^d))
    have hi : address i=j := addr_eq hj
    obtain ⟨u,hu,v,ev,mv,sv,v2,v3⟩ := exponent_correct P X Y τ w i hk space
      (base_keep base sw) (cur.trans (by omega)) ((sw _ (by decide)).trans r25)
      ((sw _ (by decide)).trans r26) ((sw _ (by decide)).trans r27)
    have srcv (l : ℕ) (hl : l<K^d) : v.mem (a+l)=x/2^l%2 := by
      unfold Apart at sep
      rw [mv,mw _ (by omega),src _ hl]
    obtain ⟨p,hp,r,er,mr,sr,r2⟩ := padRead_correct P X Y (dropTape τ u) v a x i af v2 v3
      (base_keep (base_keep base sw) sv).2.2
      ((sv _ (by decide)).trans ((sw _ (by decide)).trans ra)) srcv
    have rwreg : Stable w r 19 := fun l h => (sr _ h).trans (sv _ h)
    let z := calculate P X Y (dropTape τ (u+p)) r padWrite
    have ez : Exec P X Y (dropTape τ (u+p)) (straight padWrite) r 2 z :=
      straight_exec P X Y padWrite _ _
    have sz : Stable w z 19 := by
      intro l hl
      simp only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠4 by omega,
        rwreg l hl]
    have r23 := (rwreg 23 (by decide)).trans ((sw _ (by decide)).trans rb)
    have r20 : r.reg 20=j := (rwreg _ (by decide)).trans (cur.trans (zero_add _))
    have writes (l : ℕ) : z.mem l =
        if l=b+j then ((source K x i : ZMod (radix P n))).val else w.mem l := by
      simp (config := {decide := true}) only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,r20,r23,r2,Nat.mod_eq_of_lt (show b+j<radix P n by omega),mr,mv]
    refine ⟨u+p+2,z,.seq (.seq ev er) ez,Nat.zero_le _,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      exact (show (z.write (radix P n) 20 (0+j+1)).reg l=z.reg l from if_neg (by omega)).trans
        ((sz _ (by omega)).trans (sw _ hl))
    · intro l hl
      change z.mem l = _
      rw [writes,if_neg (by omega),mw _ hl]
    · intro k h
      change z.mem (b+address k) = _
      rw [writes]
      split
      next e => rw [addr_inj (show address i=address k by omega)]
      next e => exact atw _ (by omega)
  obtain ⟨t,z,ez,_,bound,_,_,_,sz,mz,atz⟩ := exec_range_bounds
    (base:=0) (m:=(2*K)^d) (cur:=20) (last:=21) (one:=1)
    P X Y (dropTape tape 2) y padStep I (fun _ => 0) (fun _ => 30*(d+1)+6)
    (by decide) (by decide) (by omega) (by omega) y20 y21
    ((sy _ (by decide)).trans base.2.1) start step
  refine ⟨2+t,?_,z,.seq ey ez,fun l h => sz l (by omega),mz,fun i => atz i (address_lt i)⟩
  rw [rangeCost_const] at bound
  have le := Nat.mul_le_mul_right ((2*K)^d)
    (show 30*(d+1)+6+3+4≤60*(d+1) by omega)
  rw [Nat.add_mul] at le
  omega

end XYSort.RAM.FM
end

-- Solutions.FastBuckets
section
namespace XYSort.Fast
open Finset
def bucket (K d x y i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then coeff K x y j else 0

theorem bucket_zero (K d x y r : ℕ) : bucket K d x y 0 r = 0 := by simp [bucket]

theorem bucket_le (K d x y i r : ℕ) : bucket K d x y i r ≤ ((2*K)^d)^3 := by
  unfold bucket
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ((2*K)^d)^2)
    (fun j _ => ?_)).trans ?_
  · split
    · exact coeff_bound K x y j
    · exact Nat.zero_le _
  · simp [Vec,show ∀ t : ℕ, t^3 = t*t^2 from fun t => by ring]

theorem bucket_succ {K d : ℕ} (x y r : ℕ) (j : Vec (2*K) d) :
    bucket K d x y (address j+1) r = bucket K d x y (address j) r +
      (if exponent K j = r then coeff K x y j else 0) := by
  let w (l : Vec (2*K) d) := if l = j then
      (if exponent K j = r then coeff K x y j else 0) else 0
  have hw : ∑ l, w l = (if exponent K j = r then coeff K x y j else 0) := by simp [w]
  unfold bucket
  conv_rhs => rw [← hw,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l=j
  · simp [w,he]
  · have hn : address l ≠ address j := fun h => he (RAM.FM.addr_inj h)
    simp only [w,if_neg he,add_zero,show address l < address j+1 ↔ address l < address j by omega]

theorem bucket_sum {K d x y : ℕ} (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ r ∈ range (2*K^d), bucket K d x y ((2*K)^d) r * 2^r = x*y := by
  have hp : x*y < 2^(2*K^d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  conv_rhs => rw [← coeff_sum K d x y hx hy]
  simp only [bucket,sum_mul,address_lt,true_and,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    by_cases e : coeff K x y j = 0
    · rw [e,zero_mul]
    · have hb : coeff K x y j * 2^exponent K j ≤ x*y := by
        rw [← coeff_sum K d x y hx hy]
        exact single_le_sum (f := fun j : Vec (2*K) d => coeff K x y j * 2^exponent K j)
          (fun _ _ => Nat.zero_le _) (mem_univ _)
      have hm : 2^(2*K^d) ≤ 2^exponent K j :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      have hh : 2^exponent K j ≤ coeff K x y j * 2^exponent K j :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

def tailValue (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ k ∈ range (m-i), f (i+k) * 2^k

theorem tailValue_succ (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    tailValue f m i = f i + tailValue f m (i+1) * 2 := by
  unfold tailValue
  rw [show m-i=m-(i+1)+1 by omega,sum_range_succ',add_comm,sum_mul]
  simp only [add_zero,pow_zero,mul_one,pow_succ,← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem tailValue_step {f : ℕ → ℕ} {m i c v : ℕ} (hi : i<m)
    (h : v / 2^i = c + tailValue f m i) :
    (c + f i) % 2 = v / 2^i % 2 ∧ v / 2^(i+1) = (c + f i) / 2 + tailValue f m (i+1) := by
  rw [tailValue_succ f hi,← add_assoc] at h
  rw [pow_succ,← Nat.div_div_eq_div_mul,h]
  omega

end XYSort.Fast
end

-- Solutions.FastScatter
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
private theorem scatterOne_ok {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : Vec (2*K) d)
    (space : 4*((2*K)^d)^3+2 < radix P n)
    (re : s.reg 2 = exponent K j) (ri : s.reg 20 = address j)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b)
    (r28 : s.reg 28 = scale K ^ d) (r29 : s.reg 29 = 2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (val : s.mem (a+address j) < radix P n)
    (read : s.mem (a+address j) / scale K ^ d = coeff K x y j)
    (tab : ∀ r < 2*K^d, s.mem (b+r) = Fast.bucket K d x y (address j) r) :
    ∃ u ≤ 9, ∃ z, Exec P X Y tape scatterOne s u z ∧ Stable s z 19 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y (address j+1) r := by
  by_cases hl : 2*K^d ≤ exponent K j
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_succ,if_neg (by omega),add_zero,tab r hr]
  · let z := calculate P X Y (dropTape tape 1) s addHere
    have fit : a+address j < radix P n := by have := address_lt j; omega
    have fit' : b+exponent K j < radix P n := by omega
    have ht := tab (exponent K j) (by omega)
    have hlim := bucket_le K d x y (address j+1) (exponent K j)
    rw [bucket_succ,if_pos rfl] at hlim
    have hprev : s.mem (b+exponent K j) < radix P n := by omega
    have hc : coeff K x y j < radix P n := by omega
    have hs : s.mem (b+exponent K j) + coeff K x y j < radix P n := by omega
    have update (i : ℕ) : z.mem i = if i=b+exponent K j then
        s.mem (b+exponent K j) + coeff K x y j else s.mem i := by
      simp (config := {decide := true}) only [z,addHere,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,ra,rb,re,ri,r28,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,
        read,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit',Nat.mod_eq_of_lt hprev,Nat.mod_eq_of_lt hs]
    refine ⟨9,le_rfl,z,.ifFalse (by omega) (straight_exec P X Y addHere (dropTape tape 1) s),?_,?_,?_⟩
    · intro k hk
      simp only [z,addHere,calculate,Prim.eval,Data.store,Data.write,show k ≠ 3 by omega,
        show k ≠ 4 by omega,show k ≠ 5 by omega,if_false]
    · intro i hi
      rw [update,if_neg (by omega)]
    · intro r hr
      rw [update,bucket_succ]
      by_cases e : exponent K j = r
      · subst r
        rw [if_pos rfl,if_pos rfl,ht]
      · rw [if_neg e,if_neg (by omega),add_zero,tab r hr]

theorem scatter_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j)
    (empty : ∀ r < 2*K^d, s.mem (b+r) = 0) :
    ∃ t ≤ (30*(d+1)+12)*(2*K)^d + 4, ∃ z, Exec P X Y tape scatter s t z ∧
      Stable s z 21 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y ((2*K)^d) r := by
  let p := calculate P X Y tape s initScatter
  have first : Exec P X Y tape (straight initScatter) s 2 p := straight_exec P X Y _ _ _
  have stable : Stable s p 21 := by
    intro j hj
    simp only [p,initScatter,calculate,Prim.eval,Data.write,show j ≠ 20 by omega,
      show j ≠ 21 by omega,if_false]
  have hpos : 0 < (2*K)^d := Nat.pow_pos (by omega)
  have dec : ((2*K)^d+radix P n-1) % radix P n = (2*K)^d-1 := by
    rw [show (2*K)^d+radix P n-1 = radix P n+((2*K)^d-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have pp : p.reg 20=0 ∧ p.reg 21=(2*K)^d-1 := by
    simp (config := {decide := true}) only [p,initScatter,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rl,add_zero,dec,Nat.zero_mod,and_self]
  let I (i : ℕ) (q : Data) := Stable s q 21 ∧ Frame s q b (2*K^d) ∧
    ∀ r < 2*K^d, q.mem (b+r) = Fast.bucket K d x y i r
  have init : I 0 p := by
    refine ⟨stable,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_zero]
    exact empty r hr
  have next (i : ℕ) (hi : i<(2*K)^d) (q : Data) (w : ℕ → Fin (radix P n))
      (q20 : q.reg 20=0+i) (q21 : q.reg 21=0+(2*K)^d-1) (q1 : q.reg 1=1) (inv : I i q) :
      ∃ t z, Exec P X Y w scatterBody q t z ∧ 0 ≤ t ∧ t ≤ 30*(d+1)+9 ∧
        z.reg 20=0+i ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨keep,frame,tab⟩ := inv
    let j : Vec (2*K) d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have aj : address j=i := addr_eq hi
    obtain ⟨t,ht,w',ex,mem,km,re,_⟩ :=
      exponent_correct P X Y w q j hk space (base_keep base keep) (by omega)
        ((keep 25 (by decide)).trans r25) ((keep 26 (by decide)).trans r26)
        ((keep 27 (by decide)).trans r27)
    have ks : Stable s w' 21 := fun k h => (km k (by omega)).trans (keep k h)
    have read : w'.mem (a+address j) = (v j).val := by
      rw [mem]
      exact At.move hv frame sep j
    obtain ⟨u,hu,z,act,zk,zf,zt⟩ := scatterOne_ok P X Y (dropTape w t) w' j
      (x := x) (y := y) space re ((km 20 (by decide)).trans (by omega))
      ((ks 22 (by decide)).trans ra) ((ks 23 (by decide)).trans rb)
      ((ks 28 (by decide)).trans r28) ((ks 29 (by decide)).trans r29)
      ha hb (by rw [read]; exact ZMod.val_lt _) (by rw [read]; exact hc j)
      (by rw [mem,aj]; exact tab)
    have kq : Stable q z 19 := fun k h => (zk k h).trans (km k h)
    refine ⟨_,z,.seq ex act,Nat.zero_le _,by omega,(kq 20 (by decide)).trans q20,
      (kq 21 (by decide)).trans q21,(kq 1 (by decide)).trans q1,?_,?_,?_⟩
    · intro k h
      simp only [Data.write,if_neg (show k ≠ 20 by omega)]
      exact (kq k (by omega)).trans (keep k h)
    · intro k h
      change z.mem k = s.mem k
      rw [zf k h,mem,frame k h]
    · rw [aj] at zt
      exact zt
  obtain ⟨t,z,run,_,bound,_,_,_,keep,frame,arr⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) p scatterBody I (fun _ => 0) (fun _ => 30*(d+1)+9)
      (cur := 20) (last := 21) (one := 1) (base := 0) (m := (2*K)^d)
      (by decide) (by decide) (by omega) (by omega) pp.1 (by rw [zero_add]; exact pp.2)
      ((stable 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (30*(d+1)) 9 3] at bound
  change t ≤ (30*(d+1)+12)*(2*K)^d + 2 at bound
  exact ⟨2+t,by omega,z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastCarry
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count Finset
theorem empty_correct {n b m : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (fit : b+m < radix P n) :
    ∃ z, Exec P X Y tape emptyOut s (5*m+3) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+m ≤ j → mem j = s.mem j) ∧
    (∀ j, i ≤ j → j < m → mem (b+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  let ps : List Prim := [.bin 3 .add 23 2,.store 3 9]
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight ps) v 2 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let z := calculate P X Y u v ps
    have write (j : ℕ) : z.mem j = if j = b+i then 0 else v.mem j := by
      simp (config := {decide := true}) only [z,ps,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 23 (by decide)).trans rb,(keep 9 (by decide)).trans base.2.2,
        vi,Nat.mod_eq_of_lt (show b+i < radix P n by omega)]
    refine ⟨z,straight_exec P X Y ps u v,vi,?_,?_,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro j hj h
      rw [write]
      split
      · rfl
      · exact inv.2 j (by omega) h
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 29 m
    (straight ps) 2 I base.2.1 base.2.2 rm (by omega) init step
  exact ⟨z,run,keep,frame,fun i hi => arr i (Nat.zero_le _) hi⟩

theorem carry_correct {n b m v L : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (f : ℕ → ℕ) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (pos : 0 < m) (fit : b+m < radix P n)
    (space : 2*L+2 < radix P n) (bound : ∀ i, f i ≤ L)
    (total : ∑ i ∈ range m, f i * 2^i = v) (tab : ∀ i < m, s.mem (b+i) = f i) :
    ∃ z, Exec P X Y tape carry s (5+(8*m+2)) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = v/2^i%2 := by
  let a := calculate P X Y tape s startCarry
  have first : Exec P X Y tape (straight startCarry) s 5 a := straight_exec P X Y _ _ _
  have stable : Stable s a 21 := by
    intro j hj
    simp only [a,startCarry,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 7 by omega,if_false]
  have dec : (b+m+radix P n-1) % radix P n = b+m-1 := by
    rw [show b+m+radix P n-1 = radix P n+(b+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 < radix P n := by omega
  have aa : a.reg 2=b ∧ a.reg 3=b+m-1 ∧ a.reg 4=0 ∧ a.reg 7=2 := by
    simp (config := {decide := true}) only [a,startCarry,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rb,rm,add_zero,Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt fit,dec,show 1+1=2 by rfl,Nat.mod_eq_of_lt h2,Nat.zero_mod,and_self]
  let I (i : ℕ) (p : Data) := Stable s p 21 ∧ Frame s p b i ∧ p.reg 7=2 ∧
    p.reg 4 ≤ L ∧ v/2^i=p.reg 4 + tailValue f m i ∧
    ∀ j < i, p.mem (b+j) = v/2^j%2
  have init : I 0 a := by
    refine ⟨stable,fun _ _ => rfl,aa.2.2.2,by rw [aa.2.2.1]; omega,?_,fun _ h => by omega⟩
    simp [tailValue,aa.2.2.1,total]
  have next (i : ℕ) (hi : i<m) (p : Data) (w : ℕ → Fin (radix P n))
      (p2 : p.reg 2=b+i) (p3 : p.reg 3=b+m-1) (p1 : p.reg 1=1) (inv : I i p) :
      ∃ z, Exec P X Y w (straight carryOne) p 5 z ∧ z.reg 2=b+i ∧ z.reg 3=b+m-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 2 (b+i+1)) := by
    obtain ⟨keep,frame,p7,p4,eq,bits⟩ := inv
    have read : p.mem (b+i) = f i := (frame _ (Or.inr le_rfl)).trans (tab i hi)
    have fi := bound i
    have hval : f i < radix P n := by omega
    have hsum : p.reg 4 + f i < radix P n := by omega
    have hdiv : (p.reg 4 + f i) / 2 < radix P n := by omega
    have hmod : v/2^i % 2 < radix P n := by omega
    obtain ⟨bit,cont⟩ := tailValue_step hi eq
    let z := calculate P X Y w p carryOne
    have update : z.reg 4 = (p.reg 4 + f i)/2 ∧
        ∀ j, z.mem j = if j = b+i then v/2^i%2 else p.mem j := by
      simp (config := {decide := true}) only [z,carryOne,calculate,Prim.eval,Data.write,Op.eval,
        Data.store,if_false,if_true,p2,p7,read,Nat.mod_eq_of_lt hval,Nat.mod_eq_of_lt hsum,
        Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hmod,bit,forall_const, and_self]
    refine ⟨z,straight_exec P X Y carryOne w p,p2,p3,p1,?_,?_,p7,?_,?_,?_⟩
    · intro j hj
      simp only [z,carryOne,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      change z.mem j = s.mem j
      rw [update.2,if_neg (by omega),frame _ (by omega)]
    · change z.reg 4 ≤ L
      rw [update.1]; omega
    · change _ = z.reg 4 + _
      rw [update.1,cont]
    · intro j hj
      change z.mem (b+j) = _
      rw [update.2]
      split
      · rw [show j=i by omega]
      · exact bits j (by omega)
  obtain ⟨z,run,_,_,_,keep,frame,_,_,_,arr⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight carryOne) I 5 (cur := 2) (last := 3)
      (one := 1) (base := b) (m := m) (by decide) (by decide) (by omega) fit
      aa.1 aa.2.1 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastRepack
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem repack_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 100*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape repack s t z ∧ Stable s z 21 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  have hp : 0 < K^d := Nat.pow_pos (by omega)
  obtain ⟨p,first,pk,pf,zeros⟩ := empty_correct P X Y tape s base rb r29 hb
  let w := dropTape tape (5*(2*K^d)+3)
  obtain ⟨u,hu,q,second,qk,qf,buckets⟩ :=
    scatter_correct P X Y w p hk space (base_keep base pk)
      ((pk 22 (by decide)).trans ra) ((pk 23 (by decide)).trans rb)
      ((pk 24 (by decide)).trans rl) ((pk 25 (by decide)).trans r25)
      ((pk 26 (by decide)).trans r26) ((pk 27 (by decide)).trans r27)
      ((pk 28 (by decide)).trans r28) ((pk 29 (by decide)).trans r29)
      ha hb sep (hv.move pf sep) hc zeros
  have ks : Stable s q 21 := fun i h => (qk i h).trans (pk i h)
  obtain ⟨z,last,zk,zf,bits⟩ :=
    carry_correct P X Y (dropTape w u) q (Fast.bucket K d x y ((2*K)^d)) (base_keep base ks)
      ((ks 23 (by decide)).trans rb) ((ks 29 (by decide)).trans r29) (by omega) hb
      (L := ((2*K)^d)^3) (by omega) (bucket_le _ _ _ _ _) (bucket_sum hx hy) buckets
  refine ⟨_,?_,z,.seq first (.seq second last),fun i h => (zk i h).trans (ks i h),
    fun i h => (zf i h).trans ((qf i h).trans (pf i h)),bits⟩
  have h1 := Nat.pow_le_pow_left (show K≤2*K by omega) d
  have h2 : (2*K)^d ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul, Nat.mul_assoc 30] at hu
  rw [Nat.mul_assoc 100]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastPrepare
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem runPad_correct {src dst : ℕ} (hs : 38<src) (hd : 29<dst)
    (base : Base n s) (ra : s.reg src=a) (rb : s.reg dst=b)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d) (rk : s.reg 47=K)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (bits : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 70*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape (runPad src dst) s u z ∧
      Stable s z 29 ∧ Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  let p := calculate P X Y tape s (padArgs src dst)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,padArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d := by
    simp (config := {decide := true}) only [p,calculate,padArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rk,base.2.2,Nat.add_zero,show dst≠22 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := pad_correct P X Y (dropTape tape 6) p a b x
    hk space af bf sep (base_keep base keep) pa pb pl pr pk pd bits
  refine ⟨6+u,?_,z,.seq (straight_exec P X Y (padArgs src dst) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 60] at hu
  rw [Nat.mul_assoc 70]; omega

theorem runRepack_correct {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (scale_fit : scale K^d < radix P n) (base : Base n s)
    (ra : s.reg 30 = a) (rb : s.reg 46 = b) (rl : s.reg 33 = (2*K)^d)
    (r25 : s.reg 34=2*K) (r26 : s.reg 47=K) (r27 : s.reg 35=d)
    (r28 : s.reg 43=scale K ^ d) (r29 : s.reg 44=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 110*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape runRepack s t z ∧ Stable s z 29 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  let p := calculate P X Y tape s repackArgs
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,repackArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,show i ≠ 29 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d ∧ p.reg 28=scale K^d ∧ p.reg 29=2*K^d := by
    simp (config := {decide := true}) only [p,calculate,repackArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,r25,r26,r27,r28,r29,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),
      Nat.mod_eq_of_lt scale_fit,Nat.mod_eq_of_lt (show 2*K^d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd,ps,pm⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := repack_correct P X Y (dropTape tape 8) p
    hk space (base_keep base keep) pa pb pl pr pk pd ps pm ha hb sep hx hy hv hc
  refine ⟨8+u,?_,z,.seq (straight_exec P X Y repackArgs tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 100] at hu
  rw [Nat.mul_assoc 110]; omega

end XYSort.RAM.FM
end

-- Solutions.FastSpec
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def DisjointMul (K d a u b c e : ℕ) : Prop :=
  Apart a (3*(2*K)^d) u (2*((2*K)*(2*K))) ∧
  Apart a (3*(2*K)^d) b (K^d) ∧ Apart a (3*(2*K)^d) c (K^d) ∧
  Apart a (3*(2*K)^d) e (2*K^d) ∧
  Apart u (2*((2*K)*(2*K))) b (K^d) ∧ Apart u (2*((2*K)*(2*K))) c (K^d)

def MulSpec (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ {n d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data),
    2≤K → 0<d → 4*((2*K)^d)^3+2<radix P n →
    scale K ^ d * ((2*K)^d)^2 < radix P n →
    a+3*(2*K)^d < radix P n → u+2*((2*K)*(2*K)) < radix P n →
    b+K^d < radix P n → c+K^d < radix P n → e+2*K^d < radix P n →
    Base n s → s.reg 30=a → s.reg 35=d → s.reg 36=u →
    s.reg 39=b → s.reg 45=c → s.reg 46=e →
    DisjointMul K d a u b c e → x < 2^(K^d) → y < 2^(K^d) →
    (∀ j<K^d, s.mem (b+j)=x/2^j%2) → (∀ j<K^d, s.mem (c+j)=y/2^j%2) →
    ∃ t ≤ (100*K*K+1000)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape cmd s t z ∧ Stable s z 47 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<u ∨ u+2*((2*K)*(2*K))≤k) →
        (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem tables_det (K : ℕ) : ClockDeterministic (tables K) := by
  unfold ClockDeterministic tables put
  simp only [Cmd.clockDeterministic,show (install (forward K)).clockDeterministic=true
    from install_det _,show (install (back K)).clockDeterministic=true from install_det _]
  rfl

theorem put_correct {src : ℕ} (M : Mat R ℤ)
    (base : Base n s) (ra : s.reg src=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+2, ∃ z, Exec P X Y tape (put src M) s t z ∧ Stable s z 29 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  let p := s.write (radix P n) 22 (s.reg src+s.reg 9)
  have ex : Exec P X Y tape (.bin 22 .add src 9) s 1 p := .prim _
  have k : Stable s p 29 := fun i hi => if_neg (by omega)
  have reg : p.reg 22=a := by
    change (s.reg src+s.reg 9)%radix P n=_
    rw [ra,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ht,z,run,keep,fr,out⟩ := install_correct P X Y (dropTape tape 1) p M
    (base_keep base k) reg ha
  exact ⟨1+t,by omega,z,.seq ex run,fun i hi => (keep i (by omega)).trans (k i hi),fr,out⟩

theorem tables_correct {K : ℕ}
    (base : Base n s) (ru : s.reg 36=u) (rw : s.reg 38=u+(2*K)*(2*K))
    (hu : u+2*((2*K)*(2*K)) < radix P n) :
    ∃ t ≤ 80*K*K+4, ∃ z, Exec P X Y tape (tables K) s t z ∧ Stable s z 29 ∧
      Frame s z u (2*((2*K)*(2*K))) ∧
      Table P n z u (fun i j => (forward K i j : ZMod (radix P n))) ∧
      Table P n z (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))) := by
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := put_correct P X Y tape s (forward K) base ru (by omega)
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := put_correct P X Y (dropTape tape t) p (back K)
    (base_keep base k₁) ((k₁ 38 (by decide)).trans rw) (by omega)
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 80*K*K+4=(10*(2*K)*(2*K)+2)+(10*(2*K)*(2*K)+2) by ring]
  exact Nat.add_le_add ht hl

theorem pads_correct
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hb : b+K^d < radix P n) (hc : c+K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (ra' : s.reg 31=a+(2*K)^d)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (rk : s.reg 47=K)
    (ab : Apart a (3*(2*K)^d) b (K^d)) (ac : Apart a (3*(2*K)^d) c (K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ 140*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape pads s t z ∧ Stable s z 29 ∧
      Frame s z a (3*(2*K)^d) ∧
      At P n z a (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) ∧
      At P n z (a+(2*K)^d) (fun i : Vec (2*K) d => (source K y i : ZMod (radix P n))) := by
  unfold Apart at ab ac
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := runPad_correct P X Y tape s (src:=39) (dst:=30)
    (by decide) (by decide) base rb ra rl rr rd rk hk dd space hb (by omega)
    (by unfold Apart; omega) vx
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := runPad_correct P X Y (dropTape tape t) p (src:=45) (dst:=31)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 45 (by decide)).trans rc)
    ((k₁ 31 (by decide)).trans ra') ((k₁ 33 (by decide)).trans rl)
    ((k₁ 34 (by decide)).trans rr) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 47 (by decide)).trans rk) hk dd space hc (by omega) (by unfold Apart; omega)
    (x:=y) (fun j hj => (f₁ (c+j) (by omega)).trans (vy j hj))
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 140*(d+1)*(2*K)^d=70*(d+1)*(2*K)^d+70*(d+1)*(2*K)^d by ring]
  exact Nat.add_le_add ht hl

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem body_det : ClockDeterministic body := rfl

theorem body_correct {n K d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (hb : b+K^d < radix P n) (hc : c+K^d < radix P n) (he : e+2*K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (re : s.reg 46=e)
    (r31 : s.reg 31=a+(2*K)^d) (r32 : s.reg 32=a+2*(2*K)^d)
    (r33 : s.reg 33=(2*K)^d) (r34 : s.reg 34=2*K)
    (r37 : s.reg 37=u) (r38 : s.reg 38=u+(2*K)*(2*K))
    (r43 : s.reg 43=scale K^d) (r44 : s.reg 44=2*K^d) (r47 : s.reg 47=K)
    (tU : Table P n s u (fun i j => (forward K i j : ZMod (radix P n))))
    (tW : Table P n s (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))))
    (sep : DisjointMul K d a u b c e)
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ (60*K+450)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape body s t z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2 := by
  obtain ⟨au,ab,ac,ae,_⟩ := sep
  obtain ⟨t,ht,p,r₁,k₁,f₁,v₁,v₂⟩ := pads_correct P X Y tape s hk dd space ha hb hc
    base ra r31 r33 r34 rd rb rc r47 ab ac vx vy
  have U : Apart u ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have W : Apart (u+(2*K)*(2*K)) ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have af : u+(2*K)*(2*K) < radix P n := by omega
  have fit : d < radix P n := Nat.lt_of_succ_lt (axis_room hk space).2.1
  obtain ⟨l,hl,q,r₂,k₂,f₂,arr⟩ := kernel_correct P X Y (dropTape tape t) p
    (base_keep base k₁) ((k₁ 30 (by decide)).trans ra) ((k₁ 31 (by decide)).trans r31)
    ((k₁ 32 (by decide)).trans r32) ((k₁ 33 (by decide)).trans r33)
    ((k₁ 34 (by decide)).trans r34) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 36 (by decide)).trans ru) ((k₁ 37 (by decide)).trans r37) ((k₁ 38 (by decide)).trans r38)
    (by omega) dd fit ha af af (by omega) U U W v₁ v₂ (tU.move f₁ U) (tU.move f₁ U) (tW.move f₁ W)
  have g : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have sf : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  obtain ⟨m,hm,z,r₃,k₃,f₃,out⟩ := runRepack_correct P X Y (dropTape (dropTape tape t) l) q
    hk dd space sf (base_keep base g) ((g 30 (by decide)).trans ra) ((g 46 (by decide)).trans re)
    ((g 33 (by decide)).trans r33) ((g 34 (by decide)).trans r34) ((g 47 (by decide)).trans r47)
    ((g 35 (by decide)).trans rd) ((g 43 (by decide)).trans r43) ((g 44 (by decide)).trans r44)
    (by omega) he (by unfold Apart at *; omega) hx hy arr (fun j => restore K x y j room)
  refine ⟨t+(l+m),?_,z,.seq r₁ (.seq r₂ r₃),fun i hi => (k₃ i hi).trans (g i hi),
    fun i ai ei => (f₃ i ei).trans ((f₂ i ai).trans (f₁ i ai)),out⟩
  exact (Nat.add_le_add ht (Nat.add_le_add hl hm)).trans_eq (by ring)

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem initialize_det (K : ℕ) : ClockDeterministic (initParams K) := by rfl

private def Fixed (i : ℕ) : Prop :=
  i<2 ∨ 4 < i ∧ i≠33 ∧ i≠34 ∧ i≠43 ∧ i≠47

set_option maxHeartbeats 1200000 in
theorem initialize_correct {n K d a u : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u) :
    ∃ t ≤ 100*(d+1), ∃ z, Exec P X Y tape (initParams K) s t z ∧ Stable s z 47 ∧
      (∀ i, 30 ≤ i → i≠31 → i≠32 → i≠33 → i≠34 → i≠37 → i≠38 → i≠43 → i≠44 → i≠47 →
        z.reg i=s.reg i) ∧ z.mem=s.mem ∧
      z.reg 31=a+(2*K)^d ∧ z.reg 32=a+2*(2*K)^d ∧ z.reg 33=(2*K)^d ∧ z.reg 34=2*K ∧
      z.reg 37=u ∧ z.reg 38=u+(2*K)*(2*K) ∧ z.reg 43=scale K^d ∧ z.reg 44=2*K^d ∧
      z.reg 47=K := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  have sfit : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  have rfit : 2*K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt (show (2*K)^d < _ by omega)
  have kfit : K < radix P n := by omega
  have scfit : scale K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt sfit
  let I := fun (j : ℕ) (w : Data) => w.mem=s.mem ∧ (∀ i, Fixed i → w.reg i=s.reg i) ∧
    w.reg 3=scale K ∧ w.reg 4=K^j ∧ w.reg 33=(2*K)^j ∧ w.reg 34=2*K ∧
    w.reg 43=scale K^j ∧ w.reg 47=K
  let y := calculate P X Y tape s (initPowers K)
  have ey : Exec P X Y tape (straight (initPowers K)) s 7 y := straight_exec P X Y _ _ _
  have sy (i : ℕ) (h : Fixed i) : y.reg i=s.reg i := by
    unfold Fixed at h
    simp only [y,initPowers,calculate,Prim.eval,Data.write,if_false,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠33 by omega,
      show i≠34 by omega,show i≠43 by omega,show i≠47 by omega]
  have start : I 0 y := by
    refine ⟨rfl,sy,?_⟩
    simp (config := {decide := true}) only [y,initPowers,calculate,Prim.eval,Data.write,
      if_false,if_true,pow_zero,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt rfit,
      Nat.mod_eq_of_lt kfit,Nat.mod_eq_of_lt scfit,and_self]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=1+j) (stop : w.reg 35=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight powerStep) w 3 v ∧ v.reg 2=1+j ∧ v.reg 35=1+d-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (1+j+1)) := by
    obtain ⟨mw,sw,w3,w4,w33,w34,w43,w47⟩ := inv
    let v := calculate P X Y τ w powerStep
    have ev : Exec P X Y τ (straight powerStep) w 3 v := straight_exec P X Y powerStep τ w
    have sv (i : ℕ) (h : Fixed i) : v.reg i=w.reg i := by
      unfold Fixed at h
      simp only [v,powerStep,calculate,Prim.eval,Data.write,if_false,show i≠4 by omega,
        show i≠33 by omega,show i≠43 by omega]
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have sp : scale K^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (scale_pos K) hj).trans_lt sfit
    rw [pow_succ] at bp kp sp
    refine ⟨v,ev,cur,stop,unit,mw,?_,?_⟩
    · intro i hi
      exact (show (v.write (radix P n) 2 (1+j+1)).reg i=v.reg i from
        if_neg (by unfold Fixed at hi; omega)).trans ((sv _ hi).trans (sw _ hi))
    simp (config := {decide := true}) only [v,powerStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,w3,w4,w33,w34,w43,w47,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
      Nat.mod_eq_of_lt sp,pow_succ,and_self]
  obtain ⟨v,ev,_,_,_,mv,sv,_,v4,v33,v34,v43,v47⟩ :=
    exec_range (base:=1) (m:=d) (cur:=2) (last:=35) (one:=1) P X Y
      (dropTape tape 7) y (straight powerStep) I 3 (by decide) (by decide)
      (by omega) (by omega) (Nat.mod_eq_of_lt one)
      ((sy _ (by unfold Fixed; omega)).trans (by omega))
      ((sy _ (by unfold Fixed; omega)).trans base.2.1) start step
  let τ := dropTape (dropTape tape 7) ((3+3)*d+2)
  let z := calculate P X Y τ v initOffsets
  have ez : Exec P X Y τ (straight initOffsets) v 6 z := straight_exec P X Y initOffsets τ v
  have sz (i : ℕ) (hi : Fixed i) (h31 : i≠31) (h32 : i≠32) (h37 : i≠37)
      (h38 : i≠38) (h44 : i≠44) : z.reg i=s.reg i := by
    simp only [z,initOffsets,calculate,Prim.eval,Data.write,if_false,h31,h32,h37,h38,h44,sv i hi]
  refine ⟨_,by omega,z,.seq ey (.seq ev ez),?_,?_,mv,?_⟩
  · intro i hi
    apply sz <;> first | (unfold Fixed; omega) | omega
  · intro i hi h31 h32 h33 h34 h37 h38 h43 h44 h47
    exact sz _ (by unfold Fixed; omega) h31 h32 h37 h38 h44
  have v30 := (sv 30 (by unfold Fixed; omega)).trans ra
  have v36 := (sv 36 (by unfold Fixed; omega)).trans ru
  have v9 := (sv 9 (by unfold Fixed; omega)).trans base.2.2
  have kp := Nat.pow_le_pow_left (show K≤2*K by omega) d
  simp (config := {decide := true}) only [z,initOffsets,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,v4,v33,v34,v43,v47,v30,v36,v9,Nat.add_zero,
    Nat.mod_eq_of_lt (show a+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show a+(2*K)^d+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show u<radix P n by omega),
    Nat.mod_eq_of_lt (show (2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show u+(2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show K^d+K^d<radix P n by omega),true_and,and_true]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem multiply_det (K : ℕ) : ClockDeterministic (multiply K) := by
  have i := initialize_det K
  have t := tables_det K
  have b := body_det
  unfold ClockDeterministic at *
  rw [multiply,Cmd.clockDeterministic,Cmd.clockDeterministic,i,t,b]
  rfl

theorem multiply_cost {K d i j l : ℕ} (hk : 2≤K) (hi : i ≤ 100*(d+1)) (hj : j ≤ 80*K*K+4)
    (hl : l ≤ (60*K+450)*(d+1)*(2*K)^d) :
    i+(j+l) ≤ (100*K*K+1000)*(d+1)*(2*K)^d := by
  have hp : 0<(2*K)^d := by positivity
  have ih := hi.trans (Nat.le_mul_of_pos_right _ hp)
  have jh := (hj.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))).trans
    (Nat.le_mul_of_pos_right _ hp)
  apply (Nat.add_le_add ih (Nat.add_le_add jh hl)).trans
  simp only [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have h : 3*K ≤ K*K+2 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  simp only [Nat.mul_assoc]
  omega

theorem multiply_correct (K : ℕ) : MulSpec K (multiply K) := by
  intro n d a u x y b c e P X Y tape s hk dd space room ha hu hb hc he base ra rd ru rb rc re
    sep hx hy vx vy
  obtain ⟨i,hi,p,r₁,k₁,g,f₁,r31,r32,r33,r34,r37,r38,r43,r44,r47⟩ :=
    initialize_correct P X Y tape s hk dd space room ha hu base ra rd ru
  have ku := (g 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ru
  obtain ⟨j,hj,q,r₂,k₂,f₂,o₂,t₂⟩ :=
    tables_correct P X Y (dropTape tape i) p (base_keep base k₁) ku r38 hu
  have same (m : ℕ) (hm : m=30 ∨ m=35 ∨ m=36 ∨ m=39 ∨ m=45 ∨ m=46) : q.reg m=s.reg m :=
    (k₂ m (by omega)).trans (g m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  have stable : Stable s q 47 := fun m hm => (k₂ m (by omega)).trans (k₁ m hm)
  have ub := sep.2.2.2.2.1
  have uc := sep.2.2.2.2.2
  unfold Apart at ub uc
  obtain ⟨l,hl,z,r₃,k₃,f₃,out⟩ := body_correct P X Y (dropTape (dropTape tape i) j) q
    hk dd space room ha hu hb hc he (base_keep base stable)
    ((same 30 (by decide)).trans ra) ((same 35 (by decide)).trans rd)
    ((same 36 (by decide)).trans ru) ((same 39 (by decide)).trans rb)
    ((same 45 (by decide)).trans rc) ((same 46 (by decide)).trans re)
    ((k₂ 31 (by decide)).trans r31) ((k₂ 32 (by decide)).trans r32)
    ((k₂ 33 (by decide)).trans r33) ((k₂ 34 (by decide)).trans r34)
    ((k₂ 37 (by decide)).trans r37) ((k₂ 38 (by decide)).trans r38)
    ((k₂ 43 (by decide)).trans r43) ((k₂ 44 (by decide)).trans r44)
    ((k₂ 47 (by decide)).trans r47) o₂ t₂ sep hx hy
    (fun m hm => (f₂ (b+m) (by omega)).trans (by rw [f₁]; exact vx m hm))
    (fun m hm => (f₂ (c+m) (by omega)).trans (by rw [f₁]; exact vy m hm))
  exact ⟨_,multiply_cost hk hi hj hl,z,.seq r₁ (.seq r₂ r₃),
    fun m hm => (k₃ m (by omega)).trans (stable m hm),
    fun m ma mu me => (f₃ m ma me).trans ((f₂ m mu).trans (congrFun f₁ m)),out⟩

end XYSort.RAM.FM
end

-- Solutions.DivLayout
section
namespace XYSort.RAM.DV
open MS XYSort.Fast
def Layout.p (L : Layout) := L.K^L.d

def Layout.stop (L : Layout) := L.m+2*((2*L.K)*(2*L.K))

def Layout.work (L : Layout) := (100*L.K*L.K+1000)*(L.d+1)*(2*L.K)^L.d

def Layout.budget (L : Layout) := L.work+100*L.p+100

structure Fits (L : Layout) (r : ℕ) : Prop where
  hk : 2≤L.K
  hd : 0<L.d
  space : 4*((2*L.K)^L.d)^3+2<r
  room : scale L.K ^ L.d * ((2*L.K)^L.d)^2 < r
  bx : L.b+L.p ≤ L.e
  by' : L.c+L.p ≤ L.e
  mem : L.e+8*L.p ≤ L.a
  tab : L.a+3*(2*L.K)^L.d ≤ L.m
  fit : L.stop < r

def Slot.addr (L : Layout) : Slot → ℕ
  | .x => L.b | .y => L.c | .q => L.e | .rem => L.e+L.p | .zeros => L.e+2*L.p
  | .lo => L.e+3*L.p | .hi => L.e+4*L.p-1 | .tmp => L.e+5*L.p
  | .reci => L.e+6*L.p-1 | .test => L.e+7*L.p

theorem Slot.reg_hi (i : Slot) : 47 < i.reg := by cases i <;> decide

structure Ready (L : Layout) (n : ℕ) (s : Data) : Prop where
  base : Base n s
  a : s.reg 48 = L.a
  m : s.reg 49 = L.m
  d : s.reg 50 = L.d
  p : s.reg 51 = L.p
  slot : ∀ i : Slot, s.reg i.reg=i.addr L

structure Keep (L : Layout) (s z : Data) : Prop where
  reg : Stable s z 47
  mem : Frame s z L.e (L.stop-L.e)

def Write (L : Layout) (s z : Data) (i len : ℕ) :=
  ∀ j, j<L.a → (j < i ∨ i+len≤j) → z.mem j=s.mem j

def Has (L : Layout) (s : Data) (i : Slot) (x : ℕ) := Bits s L.p (i.addr L) x

variable {L : Layout} {r n : ℕ} {s z w : Data} {x i m : ℕ} {j : Slot}
theorem Fits.pos (f : Fits L r) : 0<L.p := Nat.pow_pos (by have := f.hk; omega)

theorem Fits.cap (f : Fits L r) : L.a<r ∧ L.m<r ∧ L.e+8*L.p<r ∧ 3<r := by
  have := f.fit
  have := f.mem
  have := f.tab
  have := f.pos
  unfold Layout.stop at *
  omega

theorem Fits.lim (f : Fits L r) (j : Slot) : j.addr L+L.p ≤ L.a := by
  have := f.bx
  have := f.by'
  have := f.mem
  cases j <;> simp only [Slot.addr] <;> omega

theorem Ready.move (h : Ready L n s) (k : Stable s z 47) : Ready L n z :=
  ⟨FM.base_keep h.base k,(k 48 (by decide)).trans h.a,(k 49 (by decide)).trans h.m,
    (k 50 (by decide)).trans h.d,(k 51 (by decide)).trans h.p,
    fun j => (k j.reg (.inr (.inr j.reg_hi))).trans (h.slot j)⟩

theorem Keep.trans (h : Keep L s w) (g : Keep L w z) : Keep L s z :=
  ⟨fun i hi => (g.reg i hi).trans (h.reg i hi),fun i hi => (g.mem i hi).trans (h.mem i hi)⟩

theorem Has.move (h : Has L s j x) (f : Fits L r) (w : Write L s z i m)
    (sep : Apart (j.addr L) L.p i m) : Has L z j x := by
  intro k hk
  have := f.lim j
  unfold Apart at sep
  rw [w _ (by omega) (by omega),h _ hk]

theorem Has.input (h : Has L s j x) (k : Keep L s z)
    (low : j.addr L+L.p≤L.e) : Has L z j x := by
  intro l hl
  rw [k.mem _ (by omega),h l hl]

theorem shifted {a p x : ℕ} (h : Bits s (2*p) a x) (hp : 0<p) :
    Bits s p (a+p-1) (x/2^(p-1)) := by
  intro i hi
  rw [show a+p-1+i=a+(p-1+i) by omega,h _ (by omega),pow_add,Nat.div_div_eq_div_mul]

theorem low_bits {a p x : ℕ} (h : Bits s (2*p) a x) : Bits s p a x :=
  fun i hi => h i (by omega)

end XYSort.RAM.DV
end

-- Solutions.DivCalls
section
namespace XYSort.RAM.DV
open MS
variable {n x y c : ℕ} {L : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (i j o : Slot)
theorem prod_correct (f : Fits L (radix P n)) (h : Ready L n s)
    (lo : L.e≤o.addr L) (hi : o.addr L+2*L.p≤L.a)
    (hx : x<2^L.p) (hy : y<2^L.p) (vx : Has L s i x) (vy : Has L s j y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape (prod L.K i j o) s t z ∧
      Keep L s z ∧ Write L s z (o.addr L) (2*L.p) ∧ Bits z (2*L.p) (o.addr L) (x*y) := by
  let w := calculate P X Y tape s (mulArgs i j o)
  have ew : Exec P X Y tape (straight (mulArgs i j o)) s 6 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro k hk
    simp only [w,mulArgs,calculate,Prim.eval,Data.write,if_false,show k≠30 by omega,
      show k≠35 by omega,show k≠36 by omega,show k≠39 by omega,show k≠45 by omega,show k≠46 by omega]
  have cap := f.cap
  have tab := f.tab
  have mem := f.mem
  have fit := f.fit
  have limi := f.lim i
  have limj := f.lim j
  have hd := (FM.axis_room f.hk f.space).2.1
  have args : w.reg 30=L.a ∧ w.reg 35=L.d ∧ w.reg 36=L.m ∧ w.reg 39=i.addr L ∧
      w.reg 45=j.addr L ∧ w.reg 46=o.addr L := by
    have ih := i.reg_hi
    have jh := j.reg_hi
    have oh := o.reg_hi
    simp (config := {decide := true}) only [w,mulArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.a,h.m,h.d,h.base.2.2,h.slot,Nat.add_zero,
      show i.reg≠30 by omega,show i.reg≠35 by omega,show i.reg≠36 by omega,
      show j.reg≠30 by omega,show j.reg≠35 by omega,show j.reg≠36 by omega,show j.reg≠39 by omega,
      show o.reg≠30 by omega,show o.reg≠35 by omega,show o.reg≠36 by omega,show o.reg≠39 by omega,
      show o.reg≠45 by omega,Nat.mod_eq_of_lt cap.1,Nat.mod_eq_of_lt cap.2.1,
      Nat.mod_eq_of_lt (show L.d<radix P n by omega),
      Nat.mod_eq_of_lt (show i.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show j.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show o.addr L<radix P n by omega),and_self]
  obtain ⟨wa,wd,wm,wi,wj,wo⟩ := args
  have sep : FM.DisjointMul L.K L.d L.a L.m (i.addr L) (j.addr L) (o.addr L) :=
    ⟨.inl tab,.inr limi,.inr limj,.inr hi,.inr (limi.trans (by omega)),.inr (limj.trans (by omega))⟩
  obtain ⟨t,ht,z,ez,sz,fz,bz⟩ :=
    FM.multiply_correct L.K P X Y (dropTape tape 6) w f.hk f.hd f.space f.room
      (tab.trans_lt cap.2.1) fit (limi.trans_lt cap.1) (limj.trans_lt cap.1) (hi.trans_lt cap.1)
      (FM.base_keep h.base sw) wa wd wm wi wj wo sep hx hy vx vy
  change t ≤ L.work at ht
  change ∀ k, (k<L.a ∨ L.a+3*(2*L.K)^L.d≤k) → (k<L.m ∨ L.stop≤k) →
    (k<o.addr L ∨ o.addr L+2*L.p≤k) → z.mem k=s.mem k at fz
  have st : L.m≤L.stop := Nat.le_add_right _ _
  refine ⟨6+t,by unfold Layout.budget; omega,z,.seq ew ez,
    ⟨fun k hk => (sz k hk).trans (sw k hk),?_⟩,?_,bz⟩
  · exact fun k hk => fz k (by omega) (by omega) (by omega)
  · exact fun k hk g => fz k (.inl hk) (.inl (by omega)) g

theorem minus_correct (f : Fits L (radix P n)) (h : Ready L n s)
    (lo : L.e≤o.addr L) (sep₁ : o.addr L ≤ i.addr L ∨ i.addr L+L.p≤o.addr L)
    (sep₂ : o.addr L ≤ j.addr L ∨ j.addr L+L.p≤o.addr L)
    (hx : x<2^L.p) (hy : y<2^L.p) (hc : c≤1) (vx : Has L s i x) (vy : Has L s j y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape (minus i j o c) s t z ∧
      Keep L s z ∧ Write L s z (o.addr L) L.p ∧ Has L z o (diff L.p x y c) ∧
      z.reg 37=borrow x y c := by
  let w := calculate P X Y tape s (subArgs i j o c)
  have ew : Exec P X Y tape (straight (subArgs i j o c)) s 5 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro k hk
    simp only [w,subArgs,calculate,Prim.eval,Data.write,if_false,
      show k≠35 by omega,show k≠37 by omega,show k≠39 by omega,show k≠45 by omega,show k≠46 by omega]
  have cap := f.cap
  have tab := f.tab
  have mem := f.mem
  have limi := f.lim i
  have limj := f.lim j
  have limo := f.lim o
  have args : w.reg 35=L.p ∧ w.reg 37=c ∧ w.reg 39=i.addr L ∧
      w.reg 45=j.addr L ∧ w.reg 46=o.addr L := by
    have ih := i.reg_hi
    have jh := j.reg_hi
    have oh := o.reg_hi
    simp (config := {decide := true}) only [w,subArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.p,h.base.2.2,h.slot,Nat.add_zero,
      show i.reg≠35 by omega,show i.reg≠37 by omega,
      show j.reg≠35 by omega,show j.reg≠37 by omega,show j.reg≠39 by omega,
      show o.reg≠35 by omega,show o.reg≠37 by omega,show o.reg≠39 by omega,
      show o.reg≠45 by omega,Nat.mod_eq_of_lt (show c<radix P n by omega),
      Nat.mod_eq_of_lt (show L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show i.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show j.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show o.addr L<radix P n by omega),and_self]
  obtain ⟨wp,wc,wi,wj,wo⟩ := args
  obtain ⟨z,ez,sz,fz,bz,cz⟩ := subtract_correct P X Y (dropTape tape 5) w
    f.pos cap.2.2.2 (limi.trans_lt cap.1) (limj.trans_lt cap.1) (limo.trans_lt cap.1)
    (FM.base_keep h.base sw) wp wc wi wj wo sep₁ sep₂ hx hy hc vx vy
  have st : L.m≤L.stop := Nat.le_add_right _ _
  refine ⟨_,by unfold Layout.budget; omega,z,.seq ew ez,
    ⟨fun k hk => (sz k hk).trans (sw k hk),?_⟩,fun k _ => fz k,bz,cz⟩
  exact fun k hk => fz k (by omega)

end XYSort.RAM.DV
end

-- Solutions.DivIter
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
theorem prod_det (K : ℕ) (i j o : Slot) : ClockDeterministic (prod K i j o) := by
  have h := FM.multiply_det K
  have good (v : Slot) : clockOrdinary v.reg=true := by cases v <;> rfl
  unfold ClockDeterministic at *
  rw [prod,Cmd.clockDeterministic,h]
  simp only [mulArgs,straight,Cmd.clockDeterministic,Prim.clockDeterministic,good]
  rfl

theorem update_det (K : ℕ) : ClockDeterministic (update K) := by
  have h := prod_det K .y .reci .lo
  have k := prod_det K .reci .lo .tmp
  unfold ClockDeterministic at *
  rw [update,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

variable {L : Layout} {n y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem update_correct (j : ℕ) (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vy : Has L s .y y) (vz : Has L s .zeros 0) (vr : Has L s .reci (reciprocal L.p y j)) :
    ∃ t ≤ 3*L.budget, ∃ z, Exec P X Y tape (update L.K) s t z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci (reciprocal L.p y (j+1)) := by
  obtain ⟨rf,pos,bd⟩ := rec_bounds hy yf hp j
  have yb := yf.trans_le (Nat.pow_le_pow_right (show 0<2 by decide) (show u≤L.p by omega))
  have mem := f.mem
  have grid := grid_eq f.pos
  have fit : y*reciprocal L.p y j < 2^L.p := by omega
  obtain ⟨t,ht,w,ew,kw,fw,pw⟩ := prod_correct P X Y tape s .y .reci .lo f s₀
    (by simp [Slot.addr]) (by simp only [Slot.addr]; omega) yb rf vy vr
  have wz := vz.move f fw (by simp only [Apart,Slot.addr]; omega)
  have wr := vr.move f fw (by simp only [Apart,Slot.addr]; omega)
  let τ := dropTape tape t
  obtain ⟨l,hl,v,ev,kv,fv,bv,_⟩ := minus_correct P X Y τ w .zeros .lo .lo f
    (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (Or.inl le_rfl) (by positivity) fit (by decide : 0≤1) wz (low_bits pw)
  have d : diff L.p 0 (y*reciprocal L.p y j) 0 = 2^L.p - y*reciprocal L.p y j := by
    simp only [diff,zero_add,add_zero,Nat.mod_eq_of_lt
      (show 2^L.p-y*reciprocal L.p y j<2^L.p by omega)]
  rw [d] at bv
  have vz' := wz.move f fv (by simp only [Apart,Slot.addr]; omega)
  have vr' := wr.move f fv (by simp only [Apart,Slot.addr]; omega)
  obtain ⟨m,hm,z,ez,kz,fz,pz⟩ := prod_correct P X Y (dropTape τ l) v .reci .lo .tmp f
    (s₀.move (kw.trans kv).reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    rf (show 2^L.p-y*reciprocal L.p y j<2^L.p by omega) vr' bv
  refine ⟨t+(l+m),by omega,z,.seq ew (.seq ev ez),kw.trans (kv.trans kz),
    vz'.move f fz (by simp only [Apart,Slot.addr]; omega),?_⟩
  rw [rec_next y hp]
  have a := shifted pz f.pos
  rw [show Slot.tmp.addr L+L.p-1=Slot.reci.addr L by simp only [Slot.addr]; omega] at a
  exact a

theorem iterate_det (K : ℕ) : ClockDeterministic (iterateCmd K) := by
  have h := update_det K
  unfold ClockDeterministic at *
  rw [iterateCmd,rangeLoop,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

theorem iterate_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vy : Has L s .y y) (vz : Has L s .zeros 0) (vr : Has L s .reci (DivNewton.start L.p y))
    (cur : s.reg 62=1) (last : s.reg 63=2+L.K*L.d) (time : 1+(2+L.K*L.d)<radix P n) :
    ∃ t ≤ (3*L.budget+3)*(2+L.K*L.d)+2, ∃ z, Exec P X Y tape (iterateCmd L.K) s t z ∧
      Ready L n z ∧ Stable s z 63 ∧ Frame s z L.e (L.stop-L.e) ∧
      Has L z .zeros 0 ∧ Has L z .reci (reciprocal L.p y (2+L.K*L.d)) := by
  let I := fun (j : ℕ) (w : Data) => Ready L n w ∧ Stable s w 63 ∧ Frame s w L.e (L.stop-L.e) ∧
    Has L w .zeros 0 ∧ Has L w .reci (reciprocal L.p y j)
  have init : I 0 s := ⟨s₀,fun _ _ => rfl,fun _ _ => rfl,vz,vr⟩
  have body (j : ℕ) (_hj : j<2+L.K*L.d) (w : Data) (τ : ℕ → Fin (radix P n))
      (c : w.reg 62=1+j) (l : w.reg 63=1+(2+L.K*L.d)-1) (one : w.reg 1=1) (inv : I j w) :
      ∃ t v, Exec P X Y τ (update L.K) w t v ∧ 0≤t ∧ t≤3*L.budget ∧
        v.reg 62=1+j ∧ v.reg 63=1+(2+L.K*L.d)-1 ∧ v.reg 1=1 ∧
        I (j+1) (v.write (radix P n) 62 (1+j+1)) := by
    obtain ⟨rw',sw,fw,wz,wr⟩ := inv
    have wy : Has L w .y y := Bits.move vy fw (.inl f.by')
    obtain ⟨t,ht,v,ev,kv,zz,rr⟩ := update_correct P X Y τ w j f rw' hy yf hp wy wz wr
    have rv := rw'.move kv.reg
    refine ⟨t,v,ev,Nat.zero_le _,ht,(kv.reg _ (by decide)).trans c,
      (kv.reg _ (by decide)).trans l,(kv.reg _ (by decide)).trans one,⟨rv.base,rv.a,rv.m,rv.d,rv.p,?_⟩,
      ?_,fun i h => (kv.mem i h).trans (fw i h),zz,rr⟩
    · intro i
      have ne : i.reg≠62 := by cases i <;> decide
      simp only [Data.write,if_neg ne,rv.slot]
    · intro i h
      exact (show (v.write (radix P n) 62 (1+j+1)).reg i=v.reg i from if_neg (by omega)).trans
        ((kv.reg _ (by omega)).trans (sw _ h))
  obtain ⟨t,z,ez,_,bound,_,_,_,post⟩ := exec_range_bounds
    (base:=1) (m:=2+L.K*L.d) (cur:=62) (last:=63) (one:=1)
    P X Y tape s (update L.K) I (fun _ => 0) (fun _ => 3*L.budget)
    (by decide) (by decide) (by omega) time cur (by omega) s₀.base.2.1 init body
  rw [rangeCost_const] at bound
  exact ⟨t,bound,z,ez,post⟩

end XYSort.RAM.DV
end

-- Solutions.DivCorrect
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
private theorem reduced {p x y : ℕ} (hx : x<2^p) (h : y≤x) :
    diff p x y 0=x-y := by
  unfold diff
  rw [Nat.add_zero,show x+2^p-y=x-y+2^p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem copied {p x : ℕ} (hx : x<2^p) : diff p x 0 0=x := reduced hx (Nat.zero_le _)

variable {L : Layout} {n x y q u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem correction_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (xf : x<2^L.p) (lo : q*y≤x) (hi : x<(q+2)*y)
    (vz : Has L s .zeros 0) (vq : Has L s .hi q) (vr : Has L s .rem (x-q*y))
    (vt : Has L s .test (diff L.p (x-q*y) y 0)) (cb : s.reg 37=borrow (x-q*y) y 0) :
    ∃ t ≤ 3*L.budget+2, ∃ z, Exec P X Y tape correction s t z ∧
      Keep L s z ∧ Has L z .q (x/y) ∧ Has L z .rem (x%y) := by
  have hp := f.pos
  have qx := (Nat.le_mul_of_pos_right q hy).trans lo
  have qf := qx.trans_lt xf
  have zz : 0<2^L.p := by positivity
  obtain ⟨div,mod⟩ := corrected lo hi
  by_cases h : y≤x-q*y
  · rw [if_pos h] at div mod
    have test : s.reg 37≤s.reg 9 := by rw [cb,s₀.base.2.2,borrow,if_neg (by omega)]
    have qq : q+1<2^L.p := by
      rw [←div]
      exact (Nat.div_le_self _ _).trans_lt xf
    have raw : diff L.p 0 q 1 = 2^L.p-(q+1) := by
      unfold diff
      rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    have flip : diff L.p 0 (diff L.p 0 q 1) 0 = q+1 := by
      rw [raw]
      unfold diff
      rw [Nat.zero_add, Nat.add_zero, Nat.sub_sub_self qq.le,Nat.mod_eq_of_lt qq]
    have fit : x-q*y<2^L.p := by omega
    rw [reduced fit h] at vt
    obtain ⟨t,ht,w,ew,kw,fw,rw',_⟩ := minus_correct P X Y (dropTape tape 1) s
      .test .zeros .rem f s₀ (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) (show x-q*y-y<2^L.p by omega) zz (by decide : 0≤1) vt vz
    rw [copied (show x-q*y-y<2^L.p by omega)] at rw'
    have wz := vz.move f fw (by simp only [Slot.addr,Apart]; omega)
    have wq := vq.move f fw (by simp only [Slot.addr,Apart]; omega)
    let τ := dropTape (dropTape tape 1) t
    obtain ⟨l,hl,v,ev,kv,fv,neg,_⟩ := minus_correct P X Y τ w .zeros .hi .test f
      (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) zz qf (le_rfl : 1≤1) wz wq
    have vr' := rw'.move f fv (by simp only [Slot.addr,Apart]; omega)
    have vz' := wz.move f fv (by simp only [Slot.addr,Apart]; omega)
    obtain ⟨m,hm,z,ez,kz,fz,qz,_⟩ := minus_correct P X Y (dropTape τ l) v .zeros .test .q f
      (s₀.move (kw.trans kv).reg) le_rfl (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) zz (show diff L.p 0 q 1<2^L.p by rw [raw]; omega)
      (by decide : 0≤1) vz' neg
    rw [flip,←div] at qz
    rw [←mod] at vr'
    exact ⟨1+(t+(l+m)),by omega,z,.ifTrue test (.seq ew (.seq ev ez)),kw.trans (kv.trans kz),
      qz,vr'.move f fz (by simp only [Slot.addr,Apart]; omega)⟩
  · rw [if_neg h] at div mod
    have test : ¬s.reg 37≤s.reg 9 := by rw [cb,s₀.base.2.2,borrow,if_pos (by omega)]; decide
    obtain ⟨t,ht,z,ez,kz,fz,qz,_⟩ := minus_correct P X Y (dropTape tape 1) s
      .hi .zeros .q f s₀ le_rfl (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) qf zz (by decide : 0≤1) vq vz
    rw [copied qf,←div] at qz
    rw [←mod] at vr
    exact ⟨1+t+1,by omega,z,.ifFalse test ez,kz,qz,vr.move f fz (by simp only [Slot.addr,Apart]; omega)⟩

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) := by
  have h := prod_det K .x .reci .lo
  have k := prod_det K .hi .y .tmp
  unfold ClockDeterministic at *
  rw [finish,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

set_option maxHeartbeats 800000 in
theorem finish_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vx : Has L s .x x) (vy : Has L s .y y) (vz : Has L s .zeros 0)
    (vr : Has L s .reci (reciprocal L.p y (2+L.K*L.d))) :
    ∃ t ≤ 7*L.budget+2, ∃ z, Exec P X Y tape (finish L.K) s t z ∧
      Keep L s z ∧ Has L z .q (x/y) ∧ Has L z .rem (x%y) := by
  have mem := f.mem
  have c := f.by'
  have b := f.bx
  have le := Nat.pow_le_pow_right (show 0<2 by decide) (show u≤L.p by omega)
  have xb := xf.trans_le le
  have yb := yf.trans_le le
  have rf := (rec_bounds hy yf hp (2+L.K*L.d)).1
  let q := x*reciprocal L.p y (2+L.K*L.d)/2^(L.p-1)
  obtain ⟨lo,hi,_⟩ := XYSort.DivNewton.divide hy xf yf hp (L.K*L.d) (depth hp)
  change q*y≤x at lo
  change x<(q+2)*y at hi
  have qf := (Nat.le_mul_of_pos_right q hy).trans_lt (lo.trans_lt xb)
  obtain ⟨t,ht,w,ew,kw,fw,pw⟩ := prod_correct P X Y tape s .x .reci .lo f s₀
    (by simp [Slot.addr]) (by simp only [Slot.addr]; omega) xb rf vx vr
  have wz := vz.move f fw (by simp only [Apart,Slot.addr]; omega)
  have wq : Has L w .hi q := by
    have a := shifted pw f.pos
    rw [show Slot.lo.addr L+L.p-1=Slot.hi.addr L by simp only [Slot.addr]; omega] at a
    exact a
  let τ := dropTape tape t
  obtain ⟨l,hl,v,ev,kv,fv,pv⟩ := prod_correct P X Y τ w .hi .y .tmp f
    (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    qf yb wq (vy.input kw c)
  have vz' := wz.move f fv (by simp only [Apart,Slot.addr]; omega)
  have vq := wq.move f fv (by simp only [Apart,Slot.addr]; omega)
  let σ := dropTape τ l
  obtain ⟨m,hm,r,er,kr,fr,rr,_⟩ := minus_correct P X Y σ v .x .tmp .rem f
    (s₀.move (kw.trans kv).reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (by simp only [Slot.addr]; omega) xb (lo.trans_lt xb) (by decide : 0≤1)
    (vx.input (kw.trans kv) b) (low_bits pv)
  rw [reduced xb lo] at rr
  have rz := vz'.move f fr (by simp only [Apart,Slot.addr]; omega)
  have rq := vq.move f fr (by simp only [Apart,Slot.addr]; omega)
  have k := (kw.trans kv).trans kr
  let η := dropTape σ m
  obtain ⟨g,hg,a,ea,ka,fa,test,cb⟩ := minus_correct P X Y η r .rem .y .test f
    (s₀.move k.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (by simp only [Slot.addr]; omega) (show x-q*y < 2^L.p by omega) yb (by decide : 0≤1)
    rr (vy.input k c)
  obtain ⟨u,hu,z,ez,kz,out⟩ := correction_correct P X Y (dropTape η g) a f
    (s₀.move (k.trans ka).reg) hy xb lo hi (rz.move f fa (by simp only [Apart,Slot.addr]; omega))
    (rq.move f fa (by simp only [Apart,Slot.addr]; omega))
    (rr.move f fa (by simp only [Apart,Slot.addr]; omega)) test cb
  exact ⟨_,by omega,z,.seq ew (.seq ev (.seq er (.seq ea ez))),k.trans (ka.trans kz),out⟩

end XYSort.RAM.DV
end

-- Solutions.DivInit
section
namespace XYSort.RAM.DV
open MS
structure Input (L : Layout) (n : ℕ) (s : Data) : Prop where
  base : Base n s
  a : s.reg 48=L.a
  m : s.reg 49=L.m
  d : s.reg 50=L.d
  p : s.reg 51=L.p
  x : s.reg 52=L.b
  y : s.reg 53=L.c
  q : s.reg 54=L.e

variable {n : ℕ} {L : Layout}
theorem Fits.kd {r : ℕ} (f : Fits L r) : L.K*L.d≤L.p := by
  have hd := f.hd
  have hk := f.hk
  have t := Nat.lt_two_pow_self (n:=L.d-1)
  have y := Nat.pow_le_pow_left hk (L.d-1)
  have h := Nat.mul_le_mul_left L.K (show L.d≤L.K^(L.d-1) by omega)
  rw [Nat.mul_comm L.K (_^_),← pow_succ,Nat.sub_add_cancel hd] at h
  exact h

set_option maxHeartbeats 800000 in
theorem init_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Input L n s) :
    ∃ z, Exec P X Y tape (straight (initOps L.K)) s 14 z ∧
      Ready L n z ∧ Stable s z 63 ∧ z.mem=s.mem ∧ z.reg 62=1 ∧ z.reg 63=2+L.K*L.d := by
  let z := calculate P X Y tape s (initOps L.K)
  have ez : Exec P X Y tape (straight (initOps L.K)) s 14 z := straight_exec P X Y _ _ _
  have unchanged (i : ℕ) (hi : i<55 ∨ 63 < i) : z.reg i=s.reg i := by
    simp only [z,initOps,calculate,Prim.eval,Data.write,if_false,
      show i≠55 by omega,show i≠56 by omega,show i≠57 by omega,show i≠58 by omega,
      show i≠59 by omega,show i≠60 by omega,show i≠61 by omega,show i≠62 by omega,show i≠63 by omega]
  have cap := f.cap
  have pos := f.pos
  have kd := f.kd
  have kp := (Nat.le_mul_of_pos_right L.K f.hd).trans kd
  have counters : z.reg 62=1 ∧ z.reg 63=2+L.K*L.d := by
    simp (config := {decide := true}) only [z,initOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.d,h.base.2.1,Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d+1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d+1+1<radix P n by omega),true_and]
    omega
  refine ⟨z,ez,⟨h.base,h.a,h.m,h.d,h.p,?_⟩,fun i hi => unchanged i (by omega),rfl,counters⟩
  have h2 : L.e+L.p+L.p=L.e+2*L.p := by omega
  have h3 : L.e+2*L.p+L.p=L.e+3*L.p := by omega
  have h4 : L.e+3*L.p+L.p=L.e+4*L.p := by omega
  have h5 : L.e+4*L.p+L.p=L.e+5*L.p := by omega
  have h6 : L.e+5*L.p+L.p=L.e+6*L.p := by omega
  have h7 : L.e+6*L.p+L.p=L.e+7*L.p := by omega
  have vals : z.reg 55=L.e+L.p ∧ z.reg 56=L.e+2*L.p ∧ z.reg 57=L.e+3*L.p ∧
      z.reg 58=L.e+4*L.p-1 ∧ z.reg 59=L.e+5*L.p ∧ z.reg 60=L.e+6*L.p-1 ∧
      z.reg 61=L.e+7*L.p := by
    simp (config := {decide := true}) only [z,initOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.p,h.q,h.base.2.1,h2,h3,h4,h5,h6,h7,
      Nat.mod_eq_of_lt (show L.e+L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+2*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+3*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+4*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+5*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+7*L.p<radix P n by omega),
      show L.e+4*L.p+radix P n-1=L.e+4*L.p-1+radix P n by omega,
      show L.e+6*L.p+radix P n-1=L.e+6*L.p-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show L.e+4*L.p-1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p-1<radix P n by omega),and_self]
  obtain ⟨r55,r56,r57,r58,r59,r60,r61⟩ := vals
  intro i
  cases i
  · exact h.x
  · exact h.y
  · exact h.q
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61

end XYSort.RAM.DV
end

-- Solutions.DivScan
section
namespace XYSort.RAM.DV
open MS
variable {L : Layout} {n y u : ℕ}
private theorem top_bit (hy : 0<y) : y/2^(Nat.log 2 y)%2=1 := by
  have e : y/2^(Nat.log 2 y)=1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]
      exact Nat.pow_log_le_self _ hy.ne'
    · have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) y
      rw [pow_succ,Nat.mul_comm] at h
      exact h
  rw [e]

private theorem scanTest_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : ℕ)
    (hy : 0<y) (hj : j<radix P n) (h₂ : s.reg 2=j) (h₁ : s.reg 1=1)
    (h₅ : s.reg 5=y/2^j%2) (h₉ : s.reg 9=0)
    (h₄ : Nat.log 2 y < j → s.reg 4=Nat.log 2 y) :
    ∃ z, Exec P X Y tape scanTest s 2 z ∧ z.mem=s.mem ∧ (∀ l, l≠4 → z.reg l=s.reg l) ∧
      (Nat.log 2 y < j+1 → z.reg 4=Nat.log 2 y) := by
  by_cases a : s.reg 1≤s.reg 5
  · refine ⟨_,.ifTrue a (.prim _),rfl,fun _ e => if_neg e,?_⟩
    intro h
    have eq : j=Nat.log 2 y := by
      by_contra g
      have e := Nat.lt_pow_of_log_lt (show 1<2 by decide) (show Nat.log 2 y<j by omega)
      rw [h₁,h₅,Nat.div_eq_of_lt e] at a
      omega
    change (s.reg 2+s.reg 9)%radix P n=_
    rw [h₂,h₉,add_zero,Nat.mod_eq_of_lt hj,eq]
  · refine ⟨s,.ifFalse a .skip,rfl,fun _ _ => rfl,?_⟩
    intro h
    apply h₄
    by_contra g
    rw [h₁,h₅,show j=Nat.log 2 y by omega,top_bit hy] at a
    omega

set_option maxHeartbeats 800000 in
theorem scan_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p) (vy : Has L s .y y) :
    ∃ z, Exec P X Y tape scanCmd s (2+((8+3)*L.p+2)) z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci 0 ∧ z.reg 3=L.p-1 ∧
      z.reg 4=Nat.log 2 y := by
  have cap := f.cap
  have pos := f.pos
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have low := f.by'
  let I := fun (j : ℕ) (w : Data) =>
    Keep L s w ∧ Bits w j (Slot.zeros.addr L) 0 ∧ Bits w j (Slot.reci.addr L) 0 ∧
      (Nat.log 2 y < j → w.reg 4=Nat.log 2 y)
  let z₀ := calculate P X Y tape s scanInit
  have ez₀ : Exec P X Y tape (straight scanInit) s 2 z₀ := straight_exec P X Y _ _ _
  have sz₀ : Stable s z₀ 47 := by
    intro l h
    simp only [z₀,scanInit,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,show l≠3 by omega]
  have z₂ : z₀.reg 2=0 := by simp [z₀,scanInit,calculate,Prim.eval,Data.write]
  have z₃ : z₀.reg 3=0+L.p-1 := by
    simp (config := {decide := true}) only [z₀,scanInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,s₀.p,s₀.base.2.1,show L.p+radix P n-1=L.p-1+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show L.p-1<radix P n by omega),zero_add]
  have start : I 0 z₀ := ⟨⟨sz₀,fun _ _ => rfl⟩,fun _ h => by omega,fun _ h => by omega,fun h => by omega⟩
  have step (j : ℕ) (hj : j<L.p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+L.p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (.seq (straight scanOps) scanTest) w 8 v ∧
        v.reg 2=0+j ∧ v.reg 3=0+L.p-1 ∧ v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨kw,zw,rw',top⟩ := inv
    have ready := s₀.move kw.reg
    have w53 : w.reg 53=L.c := ready.slot .y
    have w56 : w.reg 56=L.e+2*L.p := ready.slot .zeros
    have w60 : w.reg 60=L.e+6*L.p-1 := ready.slot .reci
    have w9 := ready.base.2.2
    have w2 := cur.trans (zero_add j)
    have my : w.mem (L.c+j)=y/2^j%2 := vy.input kw low j hj
    let a := calculate P X Y τ w scanOps
    have ea : Exec P X Y τ (straight scanOps) w 6 a := straight_exec P X Y _ _ _
    have sa (l : ℕ) (h : l≠5) : a.reg l=w.reg l := by
      simp only [a,scanOps,calculate,Prim.eval,Data.write,Data.store,if_false,h]
    have vals : a.reg 5=y/2^j%2 ∧ ∀ l, a.mem l =
        if l=L.e+6*L.p-1+j then 0 else if l=L.e+2*L.p+j then 0 else w.mem l := by
      simp (config := {decide := true}) only [a,scanOps,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,w53,w56,w60,w2,w9,
        Nat.mod_eq_of_lt (show L.e+2*L.p+j<radix P n by omega),
        Nat.mod_eq_of_lt (show L.e+6*L.p-1+j<radix P n by omega),
        Nat.mod_eq_of_lt (show L.c+j<radix P n by omega),
        if_neg (show L.c+j≠L.e+6*L.p-1+j by omega),if_neg (show L.c+j≠L.e+2*L.p+j by omega),
        my,Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),forall_const,and_self]
    obtain ⟨v,ev,mv,sv,hv⟩ := scanTest_correct P X Y (dropTape τ 6) a j hy
      (by omega) w2 unit vals.1 w9 top
    refine ⟨v,.seq ea ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,⟨?_,?_⟩,?_,?_,hv⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans ((sa _ (by omega)).trans (kw.reg _ hl)))
    · intro l hl
      change v.mem l=_
      rw [mv,vals.2,if_neg (by omega),if_neg (by omega),kw.mem _ hl]
    · intro l hl
      change v.mem (L.e+2*L.p+l)=_
      rw [mv,vals.2,if_neg (by omega)]
      split
      · simp
      · exact zw _ (by omega)
    · intro l hl
      change v.mem (L.e+6*L.p-1+l)=_
      rw [mv,vals.2]
      split
      · simp
      · rw [if_neg (by omega)]
        exact rw' _ (by omega)
  obtain ⟨z,ez,_,last,_,kz,zs,rs,top⟩ :=
    exec_range (base:=0) (m:=L.p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 2)
      z₀ (.seq (straight scanOps) scanTest) I 8 (by decide) (by decide) (by omega) (by omega)
      z₂ z₃ ((sz₀ 1 (by decide)).trans s₀.base.2.1) start step
  have := Nat.log_lt_of_lt_pow hy.ne' yf
  exact ⟨z,.seq ez₀ ez,kz,zs,rs,by omega,top (by omega)⟩

end XYSort.RAM.DV
end

-- Solutions.DivSeed
section
namespace XYSort.RAM.DV
open MS
private theorem onehot (i j : ℕ) : 2^j/2^i%2 = if i=j then 1 else 0 := by
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [if_neg lt.ne,show j=i+(j-i-1+1) by omega,pow_add 2 i,
      Nat.mul_div_cancel_left _ (by positivity),pow_succ 2 (j-i-1),Nat.mul_mod_left]
  · rw [eq,if_pos rfl,Nat.div_self (by positivity)]
  · rw [if_neg gt.ne',Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) gt),Nat.zero_mod]

theorem seed_correct {n u y : ℕ} {L : Layout} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p) (vy : Has L s .y y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape seed s t z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci (DivNewton.start L.p y) := by
  obtain ⟨w,ew,kw,zw,rw',w3,w4⟩ := scan_correct P X Y tape s f s₀ hy yf hp vy
  let τ := dropTape tape (2+((8+3)*L.p+2))
  let z := calculate P X Y τ w writeOne
  have ez : Exec P X Y τ (straight writeOne) w 4 z := straight_exec P X Y _ _ _
  have cap := f.cap
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have lg := Nat.log_lt_of_lt_pow hy.ne' yf
  have h₁ := (s₀.move kw.reg).base.2.1
  have h₆₀ : w.reg 60 = L.e+6*L.p-1 := (s₀.move kw.reg).slot .reci
  have write (i : ℕ) :
      z.mem i=if i=L.e+6*L.p-1+(L.p-2-Nat.log 2 y) then 1 else w.mem i := by
    simp (config := {decide := true}) only [z,writeOne,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_false,if_true,w3,w4,h₁,h₆₀,
      show L.p-1+radix P n-Nat.log 2 y=L.p-1-Nat.log 2 y+radix P n by omega,
      show L.p-1-Nat.log 2 y+radix P n-1=L.p-2-Nat.log 2 y+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show L.p-1-Nat.log 2 y<radix P n by omega),
      Nat.mod_eq_of_lt (show L.p-2-Nat.log 2 y<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p-1+(L.p-2-Nat.log 2 y)<radix P n by omega)]
  refine ⟨_,by unfold Layout.budget; omega,z,.seq ew ez,⟨?_,?_⟩,?_,?_⟩
  · intro l h
    simp only [z,writeOne,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠5 by omega,kw.reg l h]
  · intro i hi
    rw [write,if_neg (by omega),kw.mem _ hi]
  · intro i hi
    rw [write,if_neg (by simp only [Slot.addr]; omega),zw _ hi]
  · intro i hi
    rw [DivNewton.start,onehot,write, rw' i hi]
    simp [Slot.addr]

end XYSort.RAM.DV
end

-- Solutions.DivMachine
section
namespace XYSort.RAM.DV
open MS
theorem divide_det (K : ℕ) : ClockDeterministic (divide K) := by
  have r := iterate_det K
  have t := finish_det K
  unfold ClockDeterministic at *
  rw [divide,Cmd.clockDeterministic,Cmd.clockDeterministic,Cmd.clockDeterministic,r,t]
  rfl

theorem div_cost {L : Layout} {r : ℕ} (f : Fits L r) :
    14+(L.budget+((3*L.budget+3)*(2+L.K*L.d)+2+(7*L.budget+2))) ≤
      divCost L.K L.d := by
  let D := (L.d+1)*(2*L.K)^L.d
  let B := (100*L.K*L.K+1300)*D
  have dp : L.p≤D := (Nat.pow_le_pow_left (show L.K≤2*L.K by omega) L.d).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have pos := f.pos.trans_le dp
  have budget : L.budget+20 ≤ B := by
    unfold Layout.budget Layout.work B D at *
    rw [Nat.mul_assoc,Nat.add_mul _ 1000,Nat.add_mul _ 1300]
    omega
  calc
    _ ≤ B*(20+3*(L.K*L.d)) := by
      rw [Nat.mul_add (3*L.budget+3),Nat.mul_add B,← Nat.mul_assoc B]
      have := Nat.mul_le_mul_right (L.K*L.d) (show 3*L.budget+3 ≤ B*3 by omega)
      omega
    _ ≤ B*((20+3*L.K)*(L.d+1)) := Nat.mul_le_mul_left _ (by
      rw [Nat.add_mul,Nat.mul_add (3*L.K),Nat.mul_assoc 3]
      omega)
    _ = _ := by unfold B D divCost; ring

theorem divide_ready {L : Layout} {n u x y : ℕ}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Input L n s)
    (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vx : Bits s L.p L.b x) (vy : Bits s L.p L.c y) :
    ∃ t ≤ divCost L.K L.d, ∃ z, Exec P X Y tape (divide L.K) s t z ∧ Stable s z 63 ∧
      Frame s z L.e (L.stop-L.e) ∧ Ready L n z ∧ Bits z L.p L.e (x/y) ∧ Bits z L.p (L.e+L.p) (x%y) := by
  obtain ⟨w,ew,rw',sw,mw,cur,last⟩ := init_correct P X Y tape s f h
  have xw : Has L w .x x := fun j hj => by rw [mw]; exact vx j hj
  have yw : Has L w .y y := fun j hj => by rw [mw]; exact vy j hj
  let τ := dropTape tape 14
  obtain ⟨t,ht,v,ev,kv,zv,rv⟩ := seed_correct P X Y τ w f rw' hy yf hp yw
  let σ := dropTape τ t
  have cap := f.cap
  have kd := f.kd
  obtain ⟨l,hl,b,eb,rb,sb,mb,zb,rr⟩ := iterate_correct P X Y σ v f (rw'.move kv.reg)
    hy yf hp (yw.input kv f.by') zv rv ((kv.reg _ (by decide)).trans cur)
    ((kv.reg _ (by decide)).trans last) (by omega)
  have xb : Has L b .x x := Bits.move (xw.input kv f.bx) mb (.inl f.bx)
  have yb : Has L b .y y := Bits.move (yw.input kv f.by') mb (.inl f.by')
  obtain ⟨m,hm,z,ez,kz,quot,remain⟩ := finish_correct P X Y (dropTape σ l) b f rb
    hy xf yf hp xb yb zb rr
  refine ⟨14+(t+(l+m)),(le_trans (by omega) (div_cost f)),z,
    .seq ew (.seq ev (.seq eb ez)),?_,?_,rb.move kz.reg,quot,remain⟩
  · intro i hi
    exact (kz.reg _ (by omega)).trans ((sb _ hi).trans ((kv.reg _ (by omega)).trans (sw _ hi)))
  · intro i hi
    rw [kz.mem _ hi,mb _ hi,kv.mem _ hi,mw]

end XYSort.RAM.DV
end

-- Solutions.DivNumerator
section
namespace XYSort.RAM.DV
open MS
variable {L : Layout} {n b p a : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem wipe_correct (r : ℕ) (h : Base n s) (hr : s.reg r=a) (hp : s.reg 51=p)
    (fit : a+p<radix P n) :
    ∃ z, Exec P X Y tape (wipe r) s (2+(5*p+3)) z ∧ Stable s z 47 ∧
      Frame s z a p ∧ Bits z p a 0 := by
  let w := calculate P X Y tape s (wipeOps r)
  have ew : Exec P X Y tape (straight (wipeOps r)) s 2 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro i hi
    simp only [w,wipeOps,calculate,Prim.eval,Data.write,show i≠23 by omega,show i≠29 by omega,if_false]
  have args : w.reg 23=a ∧ w.reg 29=p := by
    simp (config := {decide := true}) only [w,wipeOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,hr,hp,h.2.2,add_zero,Nat.mod_eq_of_lt (show a<radix P n by omega),
      Nat.mod_eq_of_lt (show p<radix P n by omega),and_self]
  obtain ⟨z,ez,sz,fz,bz⟩ := FM.empty_correct P X Y (dropTape tape 2) w (FM.base_keep h sw)
    args.1 args.2 fit
  refine ⟨z,.seq ew ez,fun i hi => (sz i (by omega)).trans (sw i hi),fz,?_⟩
  intro j hj
  rw [bz _ hj,Nat.zero_div,Nat.zero_mod]

private theorem bitpow (i j : ℕ) : 2^j/2^i%2 = if i=j then 1 else 0 := by
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [if_neg lt.ne,show j=i+(j-i-1+1) by omega,pow_add 2 i,
      Nat.mul_div_cancel_left _ (by positivity),pow_succ 2 (j-i-1),Nat.mul_mod_left]
  · rw [eq,if_pos rfl,Nat.div_self (by positivity)]
  · rw [if_neg gt.ne',Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) gt),Nat.zero_mod]

theorem numerator_correct (f : Fits L (radix P n)) (h : Input L n s)
    (rb : s.reg 64=b) (hp : 2*b+1<L.p) :
    ∃ z, Exec P X Y tape numerator s ((2+(5*L.p+3))+4) z ∧ Stable s z 47 ∧
      Frame s z L.b L.p ∧ Bits z L.p L.b (2^(2*b+1)) := by
  have cap := f.cap
  have bx := f.bx
  obtain ⟨w,ew,sw,fw,bw⟩ := wipe_correct P X Y tape s 52 h.base h.x h.p (by omega)
  let τ := dropTape tape (2+(5*L.p+3))
  let z := calculate P X Y τ w powerOps
  have ez : Exec P X Y τ (straight powerOps) w 4 z := straight_exec P X Y _ _ _
  have wb := (sw 64 (by decide)).trans rb
  have wa := (sw 52 (by decide)).trans h.x
  have w1 := (sw 1 (by decide)).trans h.base.2.1
  have write (i : ℕ) : z.mem i=if i=L.b+(2*b+1) then 1 else w.mem i := by
    simp (config := {decide := true}) only [z,powerOps,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_true,if_false,wb,wa,w1,← two_mul,
      Nat.mod_eq_of_lt (show 2*b<radix P n by omega),
      Nat.mod_eq_of_lt (show 2*b+1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.b+(2*b+1)<radix P n by omega)]
  refine ⟨z,.seq ew ez,?_,?_,?_⟩
  · intro i hi
    simp only [z,powerOps,calculate,Prim.eval,Data.store,Data.write,if_false,show i≠2 by omega,
      sw i hi]
  · intro i hi
    rw [write,if_neg (by omega),fw i hi]
  · intro i hi
    rw [write,bw i hi,bitpow]
    simp

end XYSort.RAM.DV
end

-- Solutions.DivAdjust
section
namespace XYSort.RAM.DV
open MS
theorem adjust_correct {L : Layout} {n q : ℕ}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Ready L n s)
    (hq : q+1<2^L.p) (vq : Bits s L.p L.e q) :
    ∃ t ≤ 3*L.budget, ∃ z, Exec P X Y tape adjust s t z ∧
      Keep L s z ∧ Bits z L.p (L.e+1) ((q+1)/2) := by
  have pf := f.pos
  have cap := f.cap
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have r₅₆ : s.reg 56=L.e+2*L.p := h.slot .zeros
  obtain ⟨w,ew,sw,fw,bw⟩ := wipe_correct P X Y tape s 56 h.base r₅₆ h.p (by omega)
  have wq : Has L w .q q := vq.move fw (.inl (by omega))
  have kw : Keep L s w := ⟨sw,fun i hi => fw _ (by omega)⟩
  have wz : Has L w .zeros 0 := bw
  have zz : 0<2^L.p := by positivity
  let τ := dropTape tape (2+(5*L.p+3))
  obtain ⟨t,ht,v,ev,kv,fv,neg,_⟩ := minus_correct P X Y τ w .zeros .q .q f
    (h.move sw) le_rfl (by simp only [Slot.addr]; omega) (.inl le_rfl)
    zz (show q<2^L.p by omega) (le_rfl : 1≤1) wz wq
  have raw : diff L.p 0 q 1 = 2^L.p-(q+1) := by
    unfold diff
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  rw [raw] at neg
  have vz := wz.move f fv (by simp only [Slot.addr,Apart]; omega)
  let σ := dropTape τ t
  obtain ⟨u,hu,a,ea,ka,_,plus,_⟩ := minus_correct P X Y σ v .zeros .q .q f
    (h.move (kw.trans kv).reg) le_rfl (by simp only [Slot.addr]; omega) (.inl le_rfl)
    zz (show 2^L.p-(q+1)<2^L.p by omega) (by decide : 0≤1) vz neg
  have flip : diff L.p 0 (2^L.p-(q+1)) 0 = q+1 := by
    unfold diff
    rw [Nat.zero_add,Nat.add_zero,Nat.sub_sub_self hq.le,Nat.mod_eq_of_lt hq]
  rw [flip] at plus
  have k := kw.trans (kv.trans ka)
  have ha := h.move k.reg
  have a54 : a.reg 54=L.e := ha.slot .q
  let η := dropTape σ u
  let z := calculate P X Y η a highZero
  have ez : Exec P X Y η (straight highZero) a 2 z := straight_exec P X Y _ _ _
  have write (i : ℕ) : z.mem i=if i=L.e+L.p then 0 else a.mem i := by
    simp (config := {decide := true}) only [z,highZero,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_true,if_false,a54,ha.p,ha.base.2.2,
      Nat.mod_eq_of_lt (show L.e+L.p<radix P n by omega)]
  refine ⟨_,by unfold Layout.budget at *; omega,z,.seq ew (.seq ev (.seq ea ez)),⟨?_,?_⟩,?_⟩
  · intro i hi
    simp only [z,highZero,calculate,Prim.eval,Data.store,Data.write,if_false,show i≠2 by omega,
      k.reg i hi]
  · intro i hi
    rw [write,if_neg (by omega),k.mem _ hi]
  · intro i hi
    rw [write,Nat.div_div_eq_div_mul,← pow_succ',show L.e+1+i=L.e+(i+1) by omega]
    split
    next eq => rw [show i+1=L.p by omega,Nat.div_eq_of_lt hq,Nat.zero_mod]
    next ne => exact plus _ (by omega)

end XYSort.RAM.DV
end

-- Solutions.DivRound
section
namespace XYSort.RAM.DV
open Projection
def rounded (b y : ℕ) := (2^(2*b+1)/y+1)/2

theorem rounded_eq (b y : ℕ) :
    roundDyadic b ((y : ℝ)/2^b)⁻¹ = (rounded b y : ℝ)/2^b := by
  have e : (2:ℝ)*(((y:ℝ)/2^b)⁻¹*2^b) = ((2^(2*b+1):ℕ):ℝ)/y := by
    rw [inv_div,Nat.cast_pow,Nat.cast_ofNat,pow_succ,pow_mul',sq,div_eq_mul_inv,div_eq_mul_inv]
    ring
  unfold roundDyadic rounded
  rw [round_eq_div,e,Int.floor_div_natCast,Int.floor_natCast]
  congr 1

theorem scalar_eq (b y : ℕ) {M : Schur.Square 1} (h : M 0 0 = (y:ℝ)/2^b) :
    Schur.scalar b M 0 0 = (rounded b y : ℝ)/2^b := by
  simp only [Schur.scalar,roundMatrix,Matrix.map_apply,Matrix.diagonal_apply_eq,h,rounded_eq]

end XYSort.RAM.DV
end

-- Solutions.DivLeaf
section
namespace XYSort.RAM.DV
open MS
theorem leaf_det (K : ℕ) : ClockDeterministic (leaf K) := by
  have h := divide_det K
  unfold ClockDeterministic at *
  rw [leaf,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

variable {L : Layout} {n b y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem leaf_correct (f : Fits L (radix P n)) (h : Input L n s)
    (rb : s.reg 64=b) (sep : L.c+L.p≤L.b)
    (hy : 0<y) (yf : y<2^u) (hb : 2*b+1<u) (hp : 2*u+5≤L.p)
    (vy : Bits s L.p L.c y) :
    ∃ t ≤ 2*divCost L.K L.d, ∃ z, Exec P X Y tape (leaf L.K) s t z ∧
      Stable s z 63 ∧ Frame s z L.b (L.stop-L.b) ∧ Bits z L.p (L.e+1) (rounded b y) := by
  obtain ⟨w,ew,sw,fw,xw⟩ := numerator_correct P X Y tape s f h rb (by omega)
  have hw : Input L n w :=
    ⟨FM.base_keep h.base sw,(sw _ (by decide)).trans h.a,(sw _ (by decide)).trans h.m,
      (sw _ (by decide)).trans h.d,(sw _ (by decide)).trans h.p,
      (sw _ (by decide)).trans h.x,(sw _ (by decide)).trans h.y,(sw _ (by decide)).trans h.q⟩
  have yw := vy.move fw (.inl sep)
  let τ := dropTape tape ((2+(5*L.p+3))+4)
  have xf := Nat.pow_lt_pow_right (show 1<2 by decide) hb
  obtain ⟨t,ht,v,ev,sv,fv,rv,qv,_⟩ := divide_ready P X Y τ w f hw hy xf yf hp xw yw
  have qf : 2^(2*b+1)/y+1 < 2^L.p := by
    have := Nat.div_le_self (2^(2*b+1)) y
    have := Nat.pow_lt_pow_right (show 1<2 by decide) (show u<L.p by omega)
    omega
  obtain ⟨m,hm,z,ez,kz,qz⟩ := adjust_correct P X Y (dropTape τ t) v f rv qf qv
  have mm := f.mem
  have tab := f.tab
  have bx := f.bx
  have st : L.m≤L.stop := Nat.le_add_right _ _
  refine ⟨_,?_,z,.seq ew (.seq ev ez),?_,?_,qz⟩
  · have cost := div_cost f
    have lb : 5*L.p ≤ L.budget := by unfold Layout.budget; omega
    omega
  · intro i hi
    exact (kz.reg i (by omega)).trans ((sv i hi).trans (sw i (by omega)))
  · intro i hi
    rw [kz.mem _ (by omega),fv _ (by omega),fw _ (by omega)]

end XYSort.RAM.DV
end

-- Solutions.FastMatrix
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matrix_det : ClockDeterministic matrix := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (p : ℕ) (x : ℤ) : res p x < 2^p := by
  have h : (res p x : ℤ) < 2^p := by rw [cast_res]; exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

theorem res_eq (h : x ≡ y [ZMOD (2:ℤ)^p]) : res p x = res p y := by
  simp only [res,h.eq]

theorem res_mod (p : ℕ) (x : ℤ) : (res p x : ℤ) ≡ x [ZMOD (2:ℤ)^p] := by
  rw [cast_res]
  exact Int.emod_emod _ _

theorem code_move (h : Code s p a x) {d l : ℕ} (fr : Frame s z d l) (sep : Apart a p d l) :
    Code z p a x := Bits.move h fr sep

theorem res_sum (p : ℕ) (x y : ℤ) (c : ℕ) :
    res p (x+y+c) = (res p x+res p y+c)%2^p := by
  rw [←res_cast, Nat.cast_add,Nat.cast_add]
  exact res_eq (((res_mod p x).add (res_mod p y)).add (Int.ModEq.refl _)).symm

theorem res_diff (p : ℕ) (x y : ℤ) (hc : c≤1) :
    res p (x-y-c) = diff p (res p x) (res p y) c := by
  have hy := res_lt p y
  unfold diff
  rw [←res_cast, Nat.cast_sub (by omega : res p y+c ≤ res p x+2^p),Nat.cast_add,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have key : (2:ℤ)^p ≡ 0 [ZMOD (2:ℤ)^p] := by simp [Int.ModEq]
  have h := ((res_mod p x).add key).sub ((res_mod p y).add (Int.ModEq.refl (↑c : ℤ)))
  rw [add_zero,←sub_sub x y] at h
  exact res_eq h.symm

theorem div_mod (x : ℤ) (k p : ℕ) :
    (x/2^k) ≡ (res (k+p) x : ℤ)/2^k [ZMOD (2:ℤ)^p] := by
  let a : ℤ := 2^k
  let b : ℤ := 2^p
  have ha : a ≠ 0 := by unfold a; positivity
  rw [cast_res,pow_add]
  have split : x / a = x%(a*b) / a + b*(x/(a*b)) := by
    conv_lhs => rw [←Int.emod_add_mul_ediv x (a*b)]
    rw [mul_assoc a b,Int.add_mul_ediv_left _ _ ha]
  change x / a ≡ _ [ZMOD b]
  rw [split]
  exact Int.add_mul_emod_self_left _ _ _

theorem res_shift (x : ℤ) (k p : ℕ) :
    res (k+p) x / 2^k = res p (x/2^k) := by
  have b := res_lt (k+p) x
  rw [pow_add,mul_comm] at b
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr b
  rw [res_eq (div_mod x k p),show (2:ℤ)^k = ↑((2:ℕ)^k) by simp,←Int.natCast_ediv,res_cast,Nat.mod_eq_of_lt h]

theorem res_prefix (x : ℤ) {p q : ℕ} (lower : p ≤ q) :
    res q x % 2^p = res p x := by
  rw [←res_cast]
  exact res_eq (Int.ModEq.of_dvd (pow_dvd_pow 2 lower) (res_mod q x))

theorem Code.low {q : ℕ} (h : Code s q a x) (hp : p ≤ q) : Code s p a x := by
  intro j hj
  have b := h j (hj.trans_le hp)
  change s.mem (a+j) = _
  rw [b,←res_prefix x hp]
  have ht : 2^j*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hj
  have eq (u : ℕ) : (u % 2^p) / 2^j % 2 = u / 2^j % 2 := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  exact (eq _).symm

theorem Code.shift {k : ℕ} (h : Code s (k+p) a x) : Code s p (a+k) (x/2^k) := by
  intro j hj
  rw [Nat.add_assoc,h _ (by omega),pow_add,←Nat.div_div_eq_div_mul,res_shift]

theorem roundShift_eq (x : ℤ) (k : ℕ) :
    roundShift k x = x / 2^(k+1) + x / 2^k % 2 := by
  rw [roundShift,pow_succ,← Int.ediv_ediv_of_nonneg (by positivity)]
  omega

theorem round_dyadic (b k : ℕ) (x : ℤ) :
    roundDyadic b ((x:ℝ)/2^(b+(k+1))) = (roundShift k x : ℝ)/2^b := by
  have e : 2*((x:ℝ)/2^(b+(k+1))*2^b) = (x:ℝ)/↑((2:ℕ)^k) := by
    push_cast; rw [pow_add,pow_succ]; field_simp
  unfold roundDyadic roundShift
  rw [round_eq_div,e,Int.floor_div_natCast,Int.floor_intCast]
  simp

end XYSort.RAM.FP
end

-- Solutions.SignedAdd
section
namespace XYSort.RAM.FP
open MS DV
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
def sumBits (p x y c : ℕ) := (x+y+c)%2^p

def carry (p x y c : ℕ) := (x+y+c)/2^p

def CarryAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j + y/2^j + k = sumBits p x y c/2^j + 2^(p-j)*carry p x y c

theorem carry_next {j k : ℕ} (hj : j<p) (h : CarryAt p x y c j k) :
    let t := x/2^j%2+y/2^j%2+k
    t%2=sumBits p x y c/2^j%2 ∧ CarryAt p x y c (j+1) (t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [CarryAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem carry_last {k : ℕ} (hx : x<2^p) (hy : y<2^p) (h : CarryAt p x y c p k) :
    k=carry p x y c := by
  have hd : sumBits p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2

set_option maxHeartbeats 800000 in
theorem addition_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape addition s (3+((10+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (sumBits p x y c) ∧ z.reg 37=carry p x y c ∧
      z.reg 35=p ∧ z.reg 36=s.reg 36 ∧ z.reg 46=e := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (sumBits p x y c) ∧ CarryAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s addInit
  have ez₀ : Exec P X Y tape (straight addInit) s 3 z₀ := straight_exec P X Y addInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,addInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,addInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,addInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [CarryAt,hc,sumBits,carry] using (Nat.mod_add_div (x+y+c) (2^p)).symm
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight addOps) w 10 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w addOps
    have ev : Exec P X Y τ (straight addOps) w 10 v := straight_exec P X Y addOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,addOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := x/2^j%2+y/2^j%2+w.reg 37
    have hc' := cw.1
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      unfold t at t₂ ⊢
      simp (config := {decide := true}) only [v,addOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2+w.reg 37<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)/2<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)%2<radix P n by omega),
        forall_const,and_self]
    have more := carry_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change CarryAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight addOps) I 10 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,carry_last hx hy cz,
    (sz _ (by decide)).trans rp,sz _ (by decide),(sz _ (by decide)).trans re⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRound
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {n p a b e c k : ℕ} {s : Data} {x y : ℤ}
theorem Code.bit {q : ℕ} (h : Code s q a x) (hk : k<q) :
    (s.mem (a+k):ℤ) = x / 2^k % 2 := by
  have m := (h.low (show k+1≤q from hk)) k (by omega)
  rw [m,res_shift]
  have b : res 1 (x/2^k)<2 := res_lt 1 _
  rw [Nat.mod_eq_of_lt b,cast_res,pow_one]

theorem Code.nat {q : ℕ} (h : Code s q a x) (hk : k<q) :
    s.mem (a+k)≤1 := by rw [h k hk]; omega

variable (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
theorem arith_correct (sub : Bool) (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s p a x) (vy : Code s p b y) :
    ∃ t ≤ 15*p+6, ∃ z, Exec P X Y tape (arith sub) s t z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Code z p e (if sub then x-y else x+y) := by
  let w := s.write (radix P n) 37 0
  have ew : Exec P X Y tape (.const 37 0) s 1 w := .prim _
  have sw : Stable s w 47 := by
    intro i hi; simp only [w,Data.write,if_neg (show i≠37 by omega)]
  have bw : Base n w := FM.base_keep base sw
  have cw : w.reg 37=0 := Nat.zero_mod _
  cases sub
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := addition_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((10+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x+y))
    have eq := res_sum p x y 0
    simp only [Nat.cast_zero,add_zero] at eq
    rw [eq]; exact vz
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := subtract_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((12+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x-y))
    have eq := res_diff p x y (show 0≤1 by decide)
    simp only [Nat.cast_zero,sub_zero] at eq
    rw [eq]; exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedExtend
section
namespace XYSort.RAM.FP
open MS DV
variable {n e p k j : ℕ} {x : ℤ} {s z : Data}
theorem high_bits (f : Fits p x) (ge : p-1≤j) :
    x / (2:ℤ)^j = if x<0 then -1 else 0 := by
  have h := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) ge
  have pos : 0<(2:ℤ)^j := by positivity
  unfold Fits at f
  have up : x / 2^j < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [one_mul]; omega)
  have lo : -1 ≤ x / 2^j := (Int.le_ediv_iff_mul_le pos).mpr (by rw [neg_one_mul]; omega)
  have sg : x / 2^j < 0 ↔ x<0 := by rw [Int.ediv_lt_iff_lt_mul pos,zero_mul]
  split <;> omega

theorem Code.extend (f : Fits p x) (hp : 0<p) (v : Code s p e x)
    (frame : Frame s z (e+p) k) (writes : ∀ i<k, z.mem (e+p+i)=s.mem (e+p-1)) :
    Code z (p+k) e x := by
  intro i hi
  by_cases low : i<p
  · have b := v i low
    rw [frame _ (by omega),b,←res_prefix x (Nat.le_add_right p k)]
    have ht : 2^i*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ low
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  · let r := res (p+k) x
    let v' : Data := ⟨fun _ => 0, fun t => r / 2^t % 2⟩
    have test : Code v' (p+k) 0 x := by intro u hu; rw [zero_add]
    have bit := test.bit hi
    rw [zero_add,high_bits f (by omega)] at bit
    have sign := v.bit (show p-1<p by omega)
    rw [high_bits f le_rfl,show e+(p-1)=e+p-1 by omega] at sign
    rw [show e+i=e+p+(i-p) by omega,writes _ (by omega)]
    exact Int.ofNat_inj.mp (sign.trans bit.symm)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem sub_one {x b : ℕ} (h : 0<x) (f : x<b) : (x+b-1)%b = x-1 := by
  rw [show x+b-1=x-1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem sign_correct (base : Base n s) (hp : 0<p) (lim : e+p+k < radix P n)
    (rp : s.reg 35=p) (rk : s.reg 36=k) (re : s.reg 46=e)
    (f : Fits p x) (v : Code s p e x) :
    ∃ z, Exec P X Y tape sign s (5+((1+3)*k+2)) z ∧ Stable s z 5 ∧
      Frame s z (e+p) k ∧ Code z (p+k) e x := by
  let w := calculate P X Y tape s signOps
  have run : Exec P X Y tape (straight signOps) s 5 w := straight_exec P X Y _ _ _
  have sw : Stable s w 5 := by
    intro j hj
    simp only [w,signOps,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 5 by omega,if_false]
  have h₁ : e+p<radix P n := by omega
  have digit := v.nat (show p-1<p by omega)
  rw [show e+(p-1)=e+p-1 by omega] at digit
  have regs : w.reg 5=e+p ∧ w.reg 3=e+p+k-1 ∧ w.reg 4=s.mem (e+p-1) := by
    simp (config := {decide := true}) only [w,signOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,rp,rk,re,base.2.1,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt lim,
      sub_one (by omega) h₁,sub_one (by omega) lim,
      Nat.mod_eq_of_lt (show s.mem (e+p-1)<radix P n by omega),and_self]
  let I (i : ℕ) (u : Data) := Stable s u 5 ∧ Frame s u (e+p) i ∧
    u.reg 4=s.mem (e+p-1) ∧ ∀ j < i, u.mem (e+p+j)=s.mem (e+p-1)
  have init : I 0 w := ⟨sw,fun _ _ => rfl,regs.2.2,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  have body (i : ℕ) (_hi : i<k) (u : Data) (τ : ℕ → Fin (radix P n))
      (cur : u.reg 5=e+p+i) (stop : u.reg 3=e+p+k-1) (one : u.reg 1=1) (inv : I i u) :
      ∃ z, Exec P X Y τ (.store 5 4) u 1 z ∧
        z.reg 5=e+p+i ∧ z.reg 3=e+p+k-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 5 (e+p+i+1)) := by
    obtain ⟨st,fr,bit,h⟩ := inv
    refine ⟨_,.prim _,cur,stop,one,?_,?_,bit,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,if_neg (show j≠5 by omega),st _ hj]
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,cur,if_neg (show j≠e+p+i by omega)]
      exact fr j (by omega)
    · intro j hj
      simp only [Prim.eval,Data.store,Data.write,cur,bit]
      split
      · rfl
      · exact h j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,_,out⟩ :=
    exec_range (cur:=5) (last:=3) (one:=1) P X Y (dropTape tape 5) w (.store 5 4)
      I 1 (by decide) (by decide) (by omega) lim regs.1 regs.2.1 base.2.1 init body
  exact ⟨z,.seq run ez,sz,fz,v.extend f hp fz out⟩

end XYSort.RAM.FP
end

-- Solutions.SignedAccumulate
section
namespace XYSort.RAM.FP
open MS DV
variable {n p a b e k : ℕ} {x y : ℤ}
def fusedSteps (p k : ℕ) := (3+(3+((10+3)*p+2)))+(1+(5+((1+3)*(k+1)+2)))

theorem fused_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+(k+1)+p < radix P n) (hb : b+p < radix P n) (he : e+(k+1)+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rk : s.reg 36=k)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a+k+1 ∨ a+k+1+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s (k+1+p) a x) (vy : Code s p b y) (fit : Fits p (y+roundShift k x)) :
    ∃ z, Exec P X Y tape fused s (fusedSteps p k) z ∧ Stable s z 47 ∧
      Frame s z e (k+1+p) ∧ Code z (k+1+p) e (y+roundShift k x) := by
  let w := calculate P X Y tape s truncateOps
  have ew : Exec P X Y tape (straight truncateOps) s 3 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro i hi
    simp only [w,truncateOps,calculate,Prim.eval,Data.write,
      if_neg (show i≠39 by omega),if_neg (show i≠37 by omega)]
  have hc := vx.nat (show k<k+1+p by omega)
  have values : w.reg 39=a+(k+1) ∧ w.reg 37=s.mem (a+k) := by
    simp (config := {decide := true}) only [w,truncateOps,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,ra,rk,base.2.1,
      Nat.mod_eq_of_lt (show a+k<radix P n by omega),
      Nat.mod_eq_of_lt (show s.mem (a+k)<radix P n by omega),
      Nat.mod_eq_of_lt (show a+(k+1)<radix P n by omega),Nat.add_assoc,and_self]
  obtain ⟨u,eu,su,fu,vu,_,up,uk,ue⟩ := addition_correct P X Y (dropTape tape 3) w hp big ha hb
    (show e+p<radix P n by omega) (FM.base_keep base sw) rp values.2 values.1 rb re
    (by omega) sep₂ (res_lt p (x/2^(k+1))) (res_lt p y) hc vx.shift vy
  have eq := res_sum p (x/2^(k+1)) y (s.mem (a+k))
  rw [vx.bit (by omega),add_comm (x/2^(k+1)) y,add_assoc,←roundShift_eq] at eq
  have code : Code u p e (y+roundShift k x) := by
    unfold Code
    rw [eq]
    exact vu
  have baseu := FM.base_keep (FM.base_keep base sw) su
  let τ := dropTape tape (3+(3+((10+3)*p+2)))
  let v := u.write (radix P n) 36 (u.reg 36 + u.reg 1)
  have ev : Exec P X Y τ (.bin 36 .add 36 1) u 1 v := .prim _
  have sv : Stable u v 47 := by
    intro i hi
    simp only [v,Data.write,if_neg (show i≠36 by omega)]
  have vk : v.reg 36=k+1 := by
    have h : u.reg 36=k := uk.trans rk
    simp [v,Data.write,h,baseu.2.1,Nat.mod_eq_of_lt (show k+1<radix P n by omega)]
  obtain ⟨z,ez,sz,fz,vz⟩ := sign_correct P X Y (dropTape τ 1) v
    (FM.base_keep baseu sv) hp (show e+p+(k+1)<radix P n by omega) up vk ue fit code
  refine ⟨z,.seq (.seq ew eu) (.seq ev ez),fun i hi =>
    (sz i (by omega)).trans ((sv i hi).trans ((su i hi).trans (sw i hi))),?_,?_⟩
  · intro i hi
    exact (fz i (by omega)).trans (fu i (by omega))
  · rw [Nat.add_comm (k+1) p]
    exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedUpdate
section
namespace XYSort.RAM.FP
open MS
namespace Update
def value (u : Update) (k : ℕ) (x y : ℤ) : ℤ :=
  match u with
  | .add => x+y
  | .sub => x-y
  | .shift => y+roundShift k x

def valid (u : Update) (q p k : ℕ) : Prop :=
  0<p ∧ (match u with
    | .shift => q=k+1+p
    | _ => q=p)

variable {n p q a b e k : ℕ} {x y : ℤ}
theorem valid.le {u : Update} (h : u.valid q p k) : p≤q := by
  cases u <;> simp [valid] at h <;> omega

theorem correct (u : Update) (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : u.valid q p k) (big : 3<radix P n)
    (ha : a+q < radix P n) (hb : b+q < radix P n) (he : e+q < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rk : s.reg 36=k)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : Apart a q e q) (sep₂ : Apart b q e q)
    (vx : Code s q a x) (vy : Code s q b y) (fit : u=.shift → Fits p (u.value k x y)) :
    ∃ t ≤ 15*q+16, ∃ z, Exec P X Y tape u.op s t z ∧ Stable s z 47 ∧
      Frame s z e q ∧ Code z q e (u.value k x y) := by
  unfold Apart at sep₁ sep₂
  cases u with
  | add =>
    obtain ⟨hp,h⟩ := hp
    change q=p at h
    subst q
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := arith_correct P X Y tape s false hp big ha hb he
      base rp ra rb re (by omega) (by omega) vx vy
    exact ⟨t,by omega,z,ez,sz,fz,vz⟩
  | sub =>
    obtain ⟨hp,h⟩ := hp
    change q=p at h
    subst q
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := arith_correct P X Y tape s true hp big ha hb he
      base rp ra rb re (by omega) (by omega) vx vy
    exact ⟨t,by omega,z,ez,sz,fz,vz⟩
  | shift =>
    obtain ⟨hp,h⟩ := hp
    change q=k+1+p at h
    subst q
    obtain ⟨z,ez,sz,fz,vz⟩ := fused_correct P X Y tape s hp big (by omega) (by omega)
      (by omega) base rp rk ra rb re (by omega) (by omega) vx (vy.low (by omega)) (fit rfl)
    exact ⟨_,by unfold fusedSteps; omega,z,ez,sz,fz,vz⟩

end Update
end XYSort.RAM.FP
end

-- Solutions.SignedPack
section
namespace XYSort.RAM.FP
open MS DV
variable {n a p m i : ℕ} {s z : Data}
theorem pack_det : ClockDeterministic pack := by rfl

end XYSort.RAM.FP
end

-- Solutions.SignedMatrix
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM.Multi Finset
variable {S : Scheme} {d p m a b o u K n : ℕ} {s z : Data} {A B : MatZ S d}
theorem product_det {cmd : Cmd} (det : ClockDeterministic cmd) : ClockDeterministic (product cmd) :=
  Bool.and_eq_true_iff.mpr ⟨det,pack_det⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRect
section
namespace XYSort.RAM.FP
open XYSort.Fast MS
def RectFits (x y p a r c N : ℕ) :=
  ∀ (i : Fin x) (j : Fin y), a+i.val*r+j.val*c+p<N

def RectFrame (s z : Data) (x y p a r c : ℕ) :=
  ∀ k, (∀ (i : Fin x) (j : Fin y), k<a+i.val*r+j.val*c ∨ a+i.val*r+j.val*c+p≤k) →
    z.mem k=s.mem k

end XYSort.RAM.FP
end

-- Solutions.SignedGrid
section
namespace XYSort.RAM.FP
open MS
namespace Grid
variable {x y n : ℕ} {s z : Data}
abbrev Room (g : Grid) (x y p N : ℕ) := RectFits x y p g.a g.r g.c N

abbrev Frame (g : Grid) (s z : Data) (x y p : ℕ) := RectFrame s z x y p g.a g.r g.c

def Separate (g h : Grid) (x y p : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin x) (j' : Fin y),
    Apart (g.atCell i j) p (h.atCell i' j') p

theorem Args.keep {g : Grid} {b : ℕ} (h : g.Args s b) (st : Stable s z 49) (hb : 49<b) :
    g.Args z b :=
  ⟨(st _ (by omega)).trans h.1,(st _ (by omega)).trans h.2.1,(st _ (by omega)).trans h.2.2⟩

theorem fetch_correct {g : Grid} {d r : ℕ} {i : Fin x} {j : Fin y}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (hd : 35≤d) (hr : d<r) (args : g.Args s r)
    (ri : s.reg 32=i.val) (rj : s.reg 33=j.val) (fit : g.atCell i j<radix P n) :
    ∃ z, Exec P X Y tape (straight (fetch d r)) s 4 z ∧
      (∀ k, k ≠ d → k ≠ 34 → z.reg k=s.reg k) ∧ z.mem=s.mem ∧ z.reg d=g.atCell i j := by
  let z := calculate P X Y tape s (fetch d r)
  have ez : Exec P X Y tape (straight (fetch d r)) s 4 z := straight_exec P X Y _ _ _
  refine ⟨z,ez,?_,rfl,?_⟩
  · intro k hk h
    simp only [z,fetch,calculate,Prim.eval,Data.write,if_neg hk,if_neg h]
  · unfold atCell at fit ⊢
    simp (config := {decide := true}) only [z,fetch,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_neg (show 33 ≠ d by omega),if_neg (show r+2 ≠ d by omega),
      if_neg (show r ≠ d by omega),if_neg (show d ≠ 34 by omega),ri,rj,
      args.1,args.2.1,args.2.2,Nat.mod_eq_of_lt (show i.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show g.a+i.val*g.r<radix P n by omega),
      Nat.mod_eq_of_lt (show j.val*g.c<radix P n by omega),Nat.mod_eq_of_lt fit]

end Grid
namespace Update
structure Args (s : Data) (x y p k : ℕ) (a b e : Grid) : Prop where
  rp : s.reg 50=p
  rk : s.reg 51=k
  rx : s.reg 54=x
  ry : s.reg 55=y
  ra : a.Args s 56
  rb : b.Args s 59
  re : e.Args s 62

structure Room (u : Update) (x y q p k : ℕ) (a b e : Grid) (N : ℕ) : Prop where
  hx : 0<x
  hy : 0<y
  valid : u.valid q p k
  count : x*y<N
  hk : k<N
  big : 3<N
  ha : a.Room x y q N
  hb : b.Room x y q N
  he : e.Room x y q N
  free : e.Free x y q
  sepA : a.Separate e x y q
  sepB : b.Separate e x y q

variable {x y q p k : ℕ} {a b e : Grid} {s z : Data}
theorem Args.keep (args : Args s x y p k a b e) (st : Stable s z 49) :
    Args z x y p k a b e :=
  ⟨(st _ (by decide)).trans args.rp,(st _ (by decide)).trans args.rk,
    (st _ (by decide)).trans args.rx,(st _ (by decide)).trans args.ry,
    args.ra.keep st (by decide),args.rb.keep st (by decide),args.re.keep st (by decide)⟩

end Update
end XYSort.RAM.FP
end

-- Solutions.SchurIntegral
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
variable {ι κ ρ : Type}
theorem decode_mul [Fintype κ] (a b : ℕ) (A : Matrix ι κ ℤ) (B : Matrix κ ρ ℤ) :
    decode (a+b) (A*B) = decode a A * decode b B := by
  ext i j
  simp only [decode,map_apply,mul_apply,Int.cast_sum,Int.cast_mul,pow_add,Finset.sum_div,
    div_mul_div_comm]

theorem decode_neg (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b (-A) = -decode b A := by
  ext i j
  simp [decode,neg_div]

theorem decode_transpose (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b Aᵀ = (decode b A)ᵀ := rfl

theorem decode_accumulate (b k : ℕ) (A M : Matrix ι κ ℤ) :
    decode b (accumulate k A M) =
    roundMatrix b (decode b A + decode (b+(k+1)) M) := by
  ext i j
  simp only [decode,accumulate,map_apply,Matrix.add_apply,Int.cast_add,roundMatrix,roundDyadic,
    add_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast_add]
  rw [add_div,add_div]
  exact congrArg (_ + ·) (round_dyadic b k (M i j)).symm

theorem decode_shift (b k : ℕ) (M : Matrix ι κ ℤ) :
    decode b (M.map (roundShift k)) = roundMatrix b (decode (b+(k+1)) M) := by
  ext i j
  exact (round_dyadic b k (M i j)).symm

theorem decode_idempotent (b : ℕ) (M : Matrix ι κ ℤ) :
    roundMatrix b (decode b M) = decode b M := by
  ext i j
  simp only [decode,map_apply,roundMatrix,roundDyadic,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast]

variable [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem decode_complement {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (J : Matrix κ κ ℤ) (U : Matrix ι ι ℤ) :
    decode b (complementZ b C J U) =
      roundMatrix b (Y (decode b C) (decode b J) (decode b U)) := by
  rw [complementZ,decode_accumulate,show b+(2*b-1+1) = b+(b+b) by omega,decode_neg,
    decode_mul,decode_mul,decode_transpose,Y,Matrix.mul_assoc,sub_eq_add_neg]

variable [DecidableEq ι] [DecidableEq κ]
theorem combine_blocks (C : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    combine C U V = fromBlocks (U + U*C*V*(U*C)ᵀ) (-(U*C*V)) (-(V*(U*C)ᵀ)) V := by
  simp [combine,L,middle,fromBlocks_transpose,fromBlocks_multiply]

theorem decode_combine {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (U : Matrix ι ι ℤ) (V : Matrix κ κ ℤ) :
    decode b (combineZ b C U V) =
      roundMatrix b (combine (decode b C) (decode b U) (decode b V)) := by
  rw [combine_blocks,combineZ]
  have e : b+(2*b-1+1) = b+(b+b) := by omega
  have f : b+(2*b-1+1) = (b+b)+b := by omega
  have g : b+(4*b-1+1) = (b+b+b)+(b+b) := by omega
  ext (i|i) (j|j)
  · change decode b (accumulate _ _ _) i j = roundMatrix _ (_ + _) i j
    rw [decode_accumulate,g,decode_mul,decode_mul,decode_mul,decode_transpose,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,f,decode_neg,decode_mul,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,e,decode_neg,decode_mul,decode_transpose,decode_mul]
  · exact congrArg (fun M => M i j) (decode_idempotent b V).symm

end
end XYSort.RAM.FP
end

-- Solutions.SchurNumerators
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
theorem decode_scalar (b : ℕ) {n : ℕ} (A : SquareZ n) :
    decode b (scalarZ b A) = scalar b (decode b A) := rfl

theorem scalarZ_of_nonneg (b : ℕ) (M : SquareZ 1) (hy : 0 ≤ M 0 0) :
    scalarZ b M 0 0 = (DV.rounded b (M 0 0).toNat : ℤ) := by
  have h : decode b M 0 0 = ((M 0 0).toNat:ℝ)/2^b := by
    rw [decode,map_apply,←Int.cast_natCast,Int.toNat_of_nonneg hy]
  have d := DV.scalar_eq b _ h
  rw [← decode_scalar,decode,map_apply] at d
  have f := (div_left_inj' (by positivity : (2:ℝ)^b ≠ 0)).mp d
  exact_mod_cast f

theorem decode_recurse {b : ℕ} (hb : 0<b) (r n : ℕ) (M : SquareZ n) :
    decode b (recurseZ b r n M) = recurse b r n (decode b M) := by
  induction r generalizing n with
  | zero => rw [recurseZ,recurse,decode_scalar]
  | succ r ih =>
    rw [recurseZ,recurse]
    by_cases hn : n≤1
    · rw [if_pos hn,if_pos hn,decode_scalar]
    simp only [if_neg hn,Schur.step]
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    let U := recurseZ b r (n/2) A
    let V := recurseZ b r (n-n/2) (complementZ b C J U)
    change reindex e.symm e.symm (decode b (combineZ b C U V)) = _
    rw [decode_combine hb]
    unfold V U
    rw [ih (n-n/2),decode_complement hb,ih (n/2)]
    rfl

end
end XYSort.RAM.FP
end

-- Solutions.SchurWindow
section
namespace XYSort.RAM.FP
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g n r p : ℕ} {Λ s : ℝ} {M : SquareZ n}
def Small (b : ℕ) {ι κ : Type} (M : Matrix ι κ ℤ) := ∀ i j, Fits (2*b+3) (M i j)

theorem Fits.widen {p q : ℕ} {x : ℤ} (f : Fits p x) (le : p≤q) : Fits q x := by
  have h := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show p-1≤q-1 by omega)
  exact ⟨(neg_le_neg h).trans f.1,f.2.trans_le h⟩

theorem entry_bound (M : Square n) (i j : Fin n) : |M i j| ≤ ‖M‖ := by
  let e := fun _ : Unit => i
  let f := fun _ : Unit => j
  have h := norm_submatrix_le M (Function.injective_of_subsingleton e)
    (Function.injective_of_subsingleton f)
  have eq : M.submatrix e f = diagonal (fun _ : Unit => M i j) := by
    ext u v
    cases u; cases v
    exact (diagonal_apply_eq _ _).symm
  rwa [eq,l2_opNorm_diagonal,pi_norm_const,Real.norm_eq_abs] at h

theorem small_of_norm (h : ‖decode b M‖ ≤ (2:ℝ)^b+1) : Small b M := by
  intro i j
  have le := (entry_bound (decode b M) i j).trans h
  rw [decode,map_apply,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^b),
    div_le_iff₀ (by positivity : (0:ℝ)<2^b)] at le
  have up : |(M i j:ℝ)| < 2^(2*b+3-1) := by
    apply le.trans_lt
    rw [show 2*b+3-1=b+b+2 by omega,pow_add _ _ 2,pow_add]
    have h₂ := one_le_pow₀ (n:=b) (by norm_num : (1:ℝ)≤2)
    nlinarith
  have hv : |M i j| < (2:ℤ)^(2*b+3-1) := by exact_mod_cast up
  exact ⟨(abs_lt.mp hv).1.le,(abs_lt.mp hv).2⟩

theorem Window.bounds (w : Window b r M) : Small b M ∧ Small b (recurseZ b r n M) := by
  obtain ⟨hb,_,size,pd,a,d,g,Λ,s,safe,hr,hd,hs,room,cap,norm,inv⟩ := w
  have up : s≤(2:ℝ)^b := by
    have one := one_le_pow₀ (n:=r) (by norm_num : (1:ℝ)≤2)
    exact (le_mul_of_one_le_left (by linarith : 0≤s) one).trans (room.trans cap)
  refine ⟨small_of_norm (norm.trans (up.trans (le_add_of_nonneg_right zero_le_one))),
    small_of_norm ?_⟩
  rw [decode_recurse hb]
  have err := (recurse_bound safe hr hd size hs room _ pd norm inv).2
  have bm := budget_mono safe.one safe.nonneg hr
  have bo : Schur.budget Λ (gamma d b) g ≤ 1 := (root_bound safe).trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (n:=a) (by norm_num : (1:ℝ)≤2)) |>.trans (by norm_num))
  exact (norm_le_norm_sub_add _ (decode b M)⁻¹).trans (by linarith)

theorem Window.pivot {M : SquareZ 1} (w : Window b r M) :
    0 < M 0 0 ∧ (M 0 0).toNat < 2^(2*b+2) := by
  have pos : 0<(M 0 0:ℝ)/2^b := w.2.2.2.1.diag_pos (i:=0)
  have hp : 0 < M 0 0 := by
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<2^b)).mp pos
  have h := (w.bounds.1 0 0).2
  rw [show 2*b+3-1=2*b+2 by omega] at h
  refine ⟨hp,?_⟩
  have h' : ((M 0 0).toNat:ℤ) < 2^(2*b+2) := by rwa [Int.toNat_of_nonneg hp.le]
  exact_mod_cast h'

end
end XYSort.RAM.FP
end

-- Solutions.SignedLeaf
section
namespace XYSort.RAM.FP
open MS Schur
variable {n b r : ℕ} {L : DV.Layout} {M : SquareZ 1}
theorem recurseZ_one (b r : ℕ) (M : SquareZ 1) :
    recurseZ b r 1 M = scalarZ b M := by
  cases r <;> simp [recurseZ]

theorem leaf_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : DV.Fits L (radix P n)) (h : DV.Input L n s)
    (rb : s.reg 64=b) (sep : L.c+L.p≤L.b)
    (w : Window b r M) (width : 8*b+16≤L.p)
    (v : Code s L.p L.c (M 0 0)) :
    ∃ t ≤ 2*DV.divCost L.K L.d, ∃ z, Exec P X Y tape (DV.leaf L.K) s t z ∧
      Stable s z 63 ∧ Frame s z L.b (L.stop-L.b) ∧
      Code z L.p (L.e+1) (recurseZ b r 1 M 0 0) := by
  obtain ⟨pos,fit⟩ := w.pivot
  let y := (M 0 0).toNat
  have hy : 0<y := by unfold y; omega
  have eq : (y:ℤ)=M 0 0 := Int.toNat_of_nonneg pos.le
  have vy : DV.Bits s L.p L.c y := by
    unfold Code at v
    have bit : y<2^L.p := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [←eq,res_cast,Nat.mod_eq_of_lt bit] at v
    exact v
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := DV.leaf_correct P X Y tape s f h rb sep hy fit
    (by omega) (by omega) vy
  refine ⟨t,ht,z,ez,sz,fz,?_⟩
  have hv : DV.rounded b y < 2^L.p := by
    unfold DV.rounded
    have := Nat.div_le_self (2^(2*b+1)) y
    have := Nat.pow_lt_pow_right (show 1<2 by decide) (show 2*b+1<L.p by omega)
    have : 0 < 2^(2*b) := by positivity
    omega
  rw [recurseZ_one,scalarZ_of_nonneg _ _ pos.le,Code,res_cast,Nat.mod_eq_of_lt hv]
  exact out

end XYSort.RAM.FP
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
theorem timed_of {τ : ℕ → Fin (radix P n)} (det : ClockDeterministic c)
    (h : Exec P X Y τ c s t z) (bound : t≤u) : Timed P X Y c s z u :=
  ⟨t,bound,h.deterministic_replay det⟩

theorem Timed.seq (a : Timed P X Y c s z t) (b : Timed P X Y d z w u) :
    Timed P X Y (.seq c d) s w (t+u) := by
  obtain ⟨t,ht,et⟩ := a
  obtain ⟨u,hu,eu⟩ := b
  exact ⟨_,Nat.add_le_add ht hu,fun τ => .seq (et τ) (eu _)⟩

theorem Timed.weaken (a : Timed P X Y c s z t) (le : t≤u) : Timed P X Y c s z u := by
  obtain ⟨r,h,e⟩ := a
  exact ⟨r,h.trans le,e⟩

theorem Timed.yes {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_left hr _,fun _ => .ifTrue h (er _)⟩

theorem Timed.no {x y : ℕ} (a : Timed P X Y d s z t) (h : ¬ s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t+1) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_left hr _) _,fun _ => .ifFalse h (er _)⟩

def Advance {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s z : Data) (b : ℕ) :=
  ∀ w t, Timed P X Y c z w t → Timed P X Y c s w (b+t)

theorem Advance.trans (a : Advance P X Y c s z t) (b : Advance P X Y c z w u) :
    Advance P X Y c s w (t+u) := by
  intro y v h
  rw [add_assoc]
  exact a _ _ (b _ _ h)

theorem Advance.weaken (a : Advance P X Y c s z t) (le : t≤u) :
    Advance P X Y c s z u :=
  fun _ _ h => (a _ _ h).weaken (Nat.add_le_add_right le _)

theorem Timed.advance {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Advance P X Y (.whileLE x y c) s z (1+t+1) := by
  intro w u b
  obtain ⟨r,hr,er⟩ := a
  obtain ⟨m,hm,em⟩ := b
  exact ⟨1+r+1+m,by omega,fun _ => .whileTrue h (er _) (em _)⟩

namespace Branches
theorem det (B : Branches) (hf : ClockDeterministic B.leaf) (hp : ClockDeterministic B.push)
    (hr : ClockDeterministic B.right) (hj : ClockDeterministic B.join) :
    ClockDeterministic B.loop := by
  simp only [ClockDeterministic,loop,Cmd.clockDeterministic,Bool.and_eq_true] at *
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,hf,hp⟩,⟨rfl,rfl⟩,hr,hj⟩

structure At (s : Data) (tag : ℕ) : Prop where
  r1 : s.reg 1=1
  r9 : s.reg 9=0
  r120 : s.reg 120=tag
  r123 : s.reg 123=2

variable (B : Branches)
theorem leaf_step (h : At s 0) (hn : s.reg 122=1) (a : Timed P X Y B.leaf s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.yes (x:=122) (y:=1) (by omega)).yes (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem push_step (h : At s 0) (hn : 1<s.reg 122) (a : Timed P X Y B.push s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.no (x:=122) (y:=1) (by omega)).yes (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem right_step (h : At s 1) (a : Timed P X Y B.right s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.yes (x:=120) (y:=1) (by omega)).no (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem join_step (h : At s 2) (a : Timed P X Y B.join s z t) :
    Advance P X Y B.loop s z (t+6) := by
  obtain ⟨h₁,h₉,tag,two⟩ := h
  unfold loop
  exact (((a.no (x:=120) (y:=1) (by omega)).no (x:=120) (y:=9)
    (by omega)).advance (x:=120) (y:=123) (by omega)).weaken (by omega)

theorem halt (h : At s 3) : Timed P X Y B.loop s s 2 := by
  obtain ⟨_,_,tag,two⟩ := h
  exact ⟨2,le_rfl,fun _ => .whileFalse (by omega)⟩

end Branches
end XYSort.RAM.FP
end

-- Solutions.SchurStack
section
namespace XYSort.RAM.FP.Stack
open MS
def Saved (s : Data) (a : ℕ) (l : Link) :=
  s.mem a=l.tag ∧ s.mem (a+1)=l.base ∧ s.mem (a+2)=l.order

def Link.fits (l : Link) (N : ℕ) := l.tag<N ∧ l.base<N ∧ l.order<N

theorem pop_det : ClockDeterministic pop := by rfl

variable {a n l d : ℕ} {B : Link}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem pop_correct (base : Base n s) (addr : s.reg 121=a) (fit : a+2<radix P n)
    (saved : Saved s a B) (hb : B.fits (radix P n)) :
    ∃ z, Timed P X Y pop s z 5 ∧ Stable s z 122 ∧ z.mem=s.mem ∧ Cursor z B := by
  let z := calculate P X Y tape s returnOps
  have ez : Exec P X Y tape pop s 5 z := straight_exec P X Y _ _ _
  refine ⟨z,timed_of pop_det ez le_rfl,?_,rfl,?_⟩
  · intro i hi
    simp only [z,returnOps,calculate,Prim.eval,Data.write,if_neg (show i ≠ 2 by omega),
      if_neg (show i ≠ 3 by omega),if_neg (show i ≠ 120 by omega),
      if_neg (show i ≠ 121 by omega),if_neg (show i ≠ 122 by omega)]
  · simp (config := {decide := true}) only [Cursor,z,returnOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,addr,Nat.mod_eq_of_lt (show a+1<radix P n by omega),
      show a+1+1=a+2 by omega,Nat.mod_eq_of_lt fit,saved.1,saved.2.1,saved.2.2,
      Nat.mod_eq_of_lt hb.1,Nat.mod_eq_of_lt hb.2.1,Nat.mod_eq_of_lt hb.2.2,and_self]

include tape in
theorem save_correct {tag pos : ℕ} (base : Base n s) (addr : s.reg 121=a)
    (ord : s.reg 122=l) (dest : s.reg 2=pos) (fit : pos+2<radix P n)
    (ht : tag<radix P n) :
    ∃ z, Timed P X Y (straight (saveOps tag)) s z 6 ∧ Stable s z 4 ∧ z.reg 2=pos ∧
      Frame s z pos 3 ∧ Saved z pos ⟨tag,a,l⟩ := by
  let z := calculate P X Y tape s (saveOps tag)
  have ez : Exec P X Y tape (straight (saveOps tag)) s 6 z := straight_exec P X Y _ _ _
  have mem (i : ℕ) : z.mem i=if i=pos+2 then l else if i=pos+1 then a else
      if i=pos then tag else s.mem i := by
    simp (config := {decide := true}) only [z,saveOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_false,if_true,base.2.1,addr,ord,dest,Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show pos+1<radix P n by omega),
      show pos+1+1=pos+2 by omega,Nat.mod_eq_of_lt fit]
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,dest,?_,?_⟩
  · intro i hi
    simp only [z,saveOps,calculate,Prim.eval,Data.write,Data.store,
      if_neg (show i≠3 by omega),if_neg (show i≠4 by omega)]
  · intro i hi
    rw [mem,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · simp [Saved,mem]

def order (right : Bool) (l : ℕ) := if right then l-l/2 else l/2

theorem descend_det (right : Bool) : ClockDeterministic (descend right) := by cases right <;> rfl

private theorem subtract_xySchurStack {x y R : ℕ} (h : y≤x) (cap : x<R) :
    (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

include tape in
theorem descend_correct (right : Bool) (base : Base n s) (addr : s.reg 121=a)
    (ord : s.reg 122=l) (two : s.reg 123=2) (step : s.reg 127=d)
    (fit : a+offset right*d+2<radix P n) (big : 4<radix P n) (hl : l<radix P n) :
    let pos := a+offset right*d
    ∃ z, Timed P X Y (descend right) s z 13 ∧ Stable s z 122 ∧ Frame s z pos 3 ∧
      Saved z pos ⟨tag right,a,l⟩ ∧ Cursor z ⟨0,pos,order right l⟩ := by
  let pos := a+offset right*d
  have off : offset right<radix P n := by unfold offset;split <;> omega
  have tg : tag right<radix P n := by unfold tag;split <;> omega
  have hf : l/2<radix P n := by omega
  let w := calculate P X Y tape s (descendStart right)
  have ew : Exec P X Y tape (straight (descendStart right)) s 4 w := straight_exec P X Y _ _ _
  have sw : Stable s w 5 := by
    intro i hi
    simp only [w,descendStart,calculate,Prim.eval,Data.write,
      if_neg (show i≠2 by omega),if_neg (show i≠5 by omega)]
  have vals : w.reg 2=pos ∧ w.reg 5=l/2 := by
    simp (config := {decide := true}) only [w,pos,descendStart,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,addr,step,ord,two,Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt hf,
      Nat.mod_eq_of_lt (show offset right*d<radix P n by omega),
      Nat.mod_eq_of_lt (show a+offset right*d<radix P n by omega),and_self]
  obtain ⟨v,ev,sv,v2,fv,link⟩ := save_correct P X Y tape w (FM.base_keep base sw)
    ((sw _ (by decide)).trans addr) ((sw _ (by decide)).trans ord) vals.1 fit tg
  let z := calculate P X Y tape v (descendEnd right)
  have ez : Exec P X Y tape (straight (descendEnd right)) v 3 z := straight_exec P X Y _ _ _
  refine ⟨z,(timed_of (by rfl) ew le_rfl).seq (ev.seq (timed_of ?_ ez le_rfl)),?_,?_,?_,?_⟩
  · cases right <;> rfl
  · intro i hi
    cases right <;>
      simp only [z,descendEnd,calculate,Prim.eval,Data.write,Bool.false_eq_true,if_false,if_true,
        if_neg (show i≠120 by omega),if_neg (show i≠121 by omega),if_neg (show i≠122 by omega),
        sv _ (by omega : i < 2 ∨ i=9 ∨ 4 < i),sw _ (by omega : i < 2 ∨ i=9 ∨ 5 < i)]
  · cases right <;> exact fv
  · cases right <;> exact link
  · have zero := (sv 9 (by decide)).trans ((sw _ (by decide)).trans base.2.2)
    have five := (sv 5 (by decide)).trans vals.2
    have num := (sv 122 (by decide)).trans ((sw _ (by decide)).trans ord)
    have hp : pos<radix P n := by unfold pos;omega
    change Cursor z ⟨0,pos,order right l⟩
    cases right <;>
      simp (config := {decide := true}) only [Cursor,z,descendEnd,calculate,Prim.eval,Data.write,
        Op.eval,order,if_true,if_false,v2,zero,five,num,add_zero,Nat.zero_mod,
        Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hf,subtract_xySchurStack (by omega : l/2≤l) hl,and_self]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurChildren
section
namespace XYSort.RAM.FP
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {b n r : ℕ} {M : SquareZ n}
namespace Block
def split (M : SquareZ n) := reindex (splitIndex n) (splitIndex n) M

def A (M : SquareZ n) := (split M).toBlocks₁₁

def C (M : SquareZ n) := (split M).toBlocks₁₂

def J (M : SquareZ n) := (split M).toBlocks₂₂

def U (b r : ℕ) (M : SquareZ n) := recurseZ b r (n/2) (A M)

def W (b r : ℕ) (M : SquareZ n) := complementZ b (C M) (J M) (U b r M)

def V (b r : ℕ) (M : SquareZ n) := recurseZ b r (n-n/2) (W b r M)

def joined (b r : ℕ) (M : SquareZ n) := combineZ b (C M) (U b r M) (V b r M)

theorem assemble (hn : 1<n) :
    recurseZ b (r+1) n M = reindex (splitIndex n).symm (splitIndex n).symm (joined b r M) := by
  rw [recurseZ,if_neg hn.not_ge]
  rfl

end Block
theorem Window.joined (w : Window b (r+1) M) (hn : 1<n) : Small b (Block.joined b r M) := by
  intro i j
  have f := w.bounds.2 ((splitIndex n).symm i) ((splitIndex n).symm j)
  rw [Block.assemble hn] at f
  simpa only [reindex_apply,submatrix_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using f

theorem Window.children (w : Window b (r+1) M) (hn : 1<n) :
    Window b r (Block.A M) ∧ Window b r (Block.W b r M) := by
  obtain ⟨hb,_,size,pd,a,d,g,Λ,s,safe,hr,hd,hs,room,cap,norm,inv⟩ := w
  let e := splitIndex n
  let Z := reindex e e (decode b M)
  let A := decode b (Block.A M)
  let C := decode b (Block.C M)
  let J := decode b (Block.J M)
  have pdZ : Z.PosDef := reindex_pos e _ pd
  have eq : X A C J = Z := split_symm pdZ
  have pn : (X A C J).PosDef := eq.symm ▸ pdZ
  have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e _).trans_le norm
  have ni : ‖(X A C J)⁻¹‖ ≤ s := by
    rw [eq]
    unfold Z
    rw [reindex_inv,reindex_norm]
    exact inv
  have two : (2:ℝ) ≤ 2^(r+1) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
  have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
  have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
  rw [pow_succ] at size
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds pn nn ni
  have sle : s ≤ 2*s := by linarith
  have hr' : r≤g := by omega
  have hs' : 1≤2*s := hs.trans sle
  refine ⟨⟨hb,by omega,by omega,pa,a,d,g,Λ,2*s,safe,hr',by omega,hs',room',cap,
    na.trans sle,ia.trans sle⟩,?_⟩
  obtain ⟨su,eu⟩ := recurse_bound safe hr' (show n/2≤d by omega) (by omega)
    hs' room' A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J pn).isHermitian.eq
  have hk : Fintype.card (Fin (n-n/2)) ≤ d := by rw [Fintype.card_fin];omega
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans (sle.trans hl)) eu
  obtain ⟨pw,nw,iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  have eqW : decode b (Block.W b r M) =
      Projection.roundMatrix b (Y C J (recurse b r (n/2) A)) := by
    rw [Block.W,decode_complement hb,Block.U,decode_recurse hb]
  rw [←eqW] at pw nw iw
  exact ⟨hb,by omega,by omega,pw,a,d,g,Λ,2*s,safe,hr',by omega,hs',room',cap,nw,iw⟩

end
end XYSort.RAM.FP
end

-- Solutions.SignedPrepare
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k : ℕ} {a b e : Grid}
def index (i : Fin x) (j : Fin y) := i.val*y+j.val

theorem index_parts (i : Fin x) (j : Fin y) : index i j / y = i.val ∧ index i j % y = j.val := by
  have hy : 0<y := Nat.zero_lt_of_lt j.isLt
  rw [index,add_comm,Nat.add_mul_div_right _ _ hy,Nat.div_eq_of_lt j.isLt,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem index_lt (i : Fin x) (j : Fin y) : index i j < x*y := by
  have h := Nat.mul_le_mul_right y i.isLt
  rw [Nat.succ_mul] at h
  unfold index
  omega

theorem index_inj {i i' : Fin x} {j j' : Fin y} (h : index i j=index i' j') :
    (i,j)=(i',j') := by
  have eq := index_parts i j
  rw [h] at eq
  have eq' := index_parts i' j'
  exact Prod.ext (Fin.ext (eq.1.symm.trans eq'.1)) (Fin.ext (eq.2.symm.trans eq'.2))

theorem index_exists (hy : 0<y) (t : ℕ) (ht : t<x*y) :
    ∃ (i : Fin x) (j : Fin y), index i j=t := by
  refine ⟨⟨t/y,(Nat.div_lt_iff_lt_mul hy).mpr ht⟩,⟨t%y,Nat.mod_lt _ hy⟩,?_⟩
  exact (Nat.div_add_mod' t y)

theorem prepare_correct {u : Update} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Fin x) (j : Fin y)
    (base : Base n s) (h : u.Room x y q p k a b e (radix P n))
    (args : Args s x y p k a b e) (cur : s.reg 48=index i j) :
    ∃ z, Exec P X Y tape prepare s 16 z ∧ Stable s z 47 ∧ z.mem=s.mem ∧
      z.reg 35=p ∧ z.reg 36=k ∧ z.reg 39=a.atCell i j ∧
      z.reg 45=b.atCell i j ∧ z.reg 46=e.atCell i j := by
  let w := calculate P X Y tape s indexOps
  have ew : Exec P X Y tape (straight indexOps) s 4 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro t ht
    simp only [w,indexOps,calculate,Prim.eval,Data.write,
      if_neg (show t ≠ 36 by omega),if_neg (show t ≠ 35 by omega),
      if_neg (show t ≠ 32 by omega),if_neg (show t ≠ 33 by omega)]
  have ha : a.atCell i j+q<radix P n := h.ha i j
  have hb : b.atCell i j+q<radix P n := h.hb i j
  have he : e.atCell i j+q<radix P n := h.he i j
  have count := h.count
  have hl := h.valid.le
  have xi : x ≤ x*y := Nat.le_mul_of_pos_right x h.hy
  have yj : y ≤ x*y := Nat.le_mul_of_pos_left y h.hx
  have regs : w.reg 32=i.val ∧ w.reg 33=j.val ∧ w.reg 35=p ∧ w.reg 36=k := by
    simp (config := {decide := true}) only [w,indexOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,cur,args.ry,args.rp,args.rk,base.2.2,add_zero,
      (index_parts i j).1,(index_parts i j).2,Nat.mod_eq_of_lt (show i.val<radix P n by omega),
      Nat.mod_eq_of_lt (show j.val<radix P n by omega),Nat.mod_eq_of_lt (show p<radix P n by omega),
      Nat.mod_eq_of_lt h.hk,and_self]
  let τ₁ := dropTape tape 4
  have argw := args.keep (z:=w) (fun l hl => sw l (by omega))
  obtain ⟨w₁,ew₁,sw₁,m₁,w₁a⟩ := Grid.fetch_correct (d:=39) P X Y τ₁ w (by decide)
    (by decide) argw.ra regs.1 regs.2.1 (by omega)
  have st₁ : Stable w w₁ 47 := fun _ _ => sw₁ _ (by omega) (by omega)
  let τ₂ := dropTape τ₁ 4
  have arg₁ := argw.keep (z:=w₁) (fun l hl => st₁ l (by omega))
  obtain ⟨w₂,ew₂,sw₂,m₂,w₂b⟩ := Grid.fetch_correct (d:=45) P X Y τ₂ w₁ (by decide)
    (by decide) arg₁.rb ((sw₁ _ (by decide) (by decide)).trans regs.1)
    ((sw₁ _ (by decide) (by decide)).trans regs.2.1) (by omega)
  have st₂ : Stable w₁ w₂ 47 := fun _ _ => sw₂ _ (by omega) (by omega)
  let τ₃ := dropTape τ₂ 4
  have arg₂ := arg₁.keep (z:=w₂) (fun l hl => st₂ l (by omega))
  obtain ⟨z,ez,sz,m₃,ze⟩ := Grid.fetch_correct (d:=46) P X Y τ₃ w₂ (by decide)
    (by decide) arg₂.re ((sw₂ _ (by decide) (by decide)).trans ((sw₁ _ (by decide) (by decide)).trans regs.1))
    ((sw₂ _ (by decide) (by decide)).trans ((sw₁ _ (by decide) (by decide)).trans regs.2.1)) (by omega)
  exact ⟨z,.seq ew (.seq ew₁ (.seq ew₂ ez)),fun t ht => (sz t (by omega) (by omega)).trans
    ((st₂ t ht).trans ((st₁ t ht).trans (sw t ht))),m₃.trans (m₂.trans m₁),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans
      ((sw₁ _ (by decide) (by decide)).trans regs.2.2.1)),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans
      ((sw₁ _ (by decide) (by decide)).trans regs.2.2.2)),
    (sz _ (by decide) (by decide)).trans ((sw₂ _ (by decide) (by decide)).trans w₁a),
    (sz _ (by decide) (by decide)).trans w₂b,ze⟩

end XYSort.RAM.FP.Update
end

-- Solutions.SignedRectMap
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k l : ℕ} {a b e : Grid} {s z : Data} {u : Update}
variable {A B C : Matrix (Fin x) (Fin y) ℤ}
theorem run_det (u : Update) : ClockDeterministic u.run := by cases u <;> rfl

def Computes (u : Update) (p k : ℕ) (A B C : Matrix (Fin x) (Fin y) ℤ) :=
  ∀ i j, C i j=u.value k (A i j) (B i j) ∧ (u=.shift → Fits p (C i j))

structure Loop (s z : Data) (q : ℕ) (e : Grid) (C : Matrix (Fin x) (Fin y) ℤ) (l : ℕ) : Prop where
  stable : Stable s z 49
  frame : e.Frame s z x y q
  code : ∀ i j, index i j<l → Code z q (e.atCell i j) (C i j)

theorem Loop.read (h : Loop s z q e C l) (sep : a.Separate e x y q)
    (arr : a.Holds s q A) (i : Fin x) (j : Fin y) : Code z q (a.atCell i j) (A i j) := by
  intro t ht
  have ht' : z.mem (a.atCell i j+t)=s.mem (a.atCell i j+t) := by
    apply h.frame
    intro i' j'
    have out := sep i j i' j'
    unfold Apart Grid.atCell at out
    unfold Grid.atCell
    omega
  rw [ht']
  exact arr i j t ht

theorem Loop.next {w : Data} {i : Fin x} {j : Fin y} {N : ℕ}
    (h : Loop s z q e C l) (eq : index i j=l) (free : e.Free x y q)
    (st : Stable z w 47) (fw : Frame z w (e.atCell i j) q)
    (cw : Code w q (e.atCell i j) (C i j)) :
    Loop s (w.write N 48 (0+l+1)) q e C (l+1) := by
  constructor
  · intro t ht
    exact (show (w.write N 48 (0+l+1)).reg t=w.reg t from if_neg (by omega)).trans
      ((st _ (by omega)).trans (h.stable _ ht))
  · intro t ht
    exact (fw t (ht i j)).trans (h.frame _ ht)
  · intro i' j' lt
    by_cases heq : index i' j'=index i j
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (index_inj heq)
      exact cw
    · have ne : (i',j') ≠ (i,j) := by
        intro eq'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
        exact heq rfl
      exact code_move (h.code _ _ (by omega)) fw (free _ _ _ _ ne)

private theorem sub_one {r v : ℕ} (hv : 0<v) (hr : v<r) : (v+r-1)%r=v-1 := by
  rw [show v+r-1=v-1+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem run_correct (base : Base n s) (args : Args s x y p k a b e)
    (h : u.Room x y q p k a b e (radix P n))
    (arrA : a.Holds s q A) (arrB : b.Holds s q B) (spec : u.Computes p k A B C) :
    ∃ t ≤ cost x y q, ∃ z, Exec P X Y tape u.run s t z ∧ Stable s z 49 ∧
      e.Frame s z x y q ∧ e.Holds z q C := by
  have hxy := Nat.mul_pos h.hx h.hy
  let w := calculate P X Y tape s init
  have ew : Exec P X Y tape (straight init) s 3 w := straight_exec P X Y _ _ _
  have sw : Stable s w 49 := by
    intro i hi
    simp only [w,init,calculate,Prim.eval,Data.write,
      if_neg (show i≠48 by omega),if_neg (show i≠49 by omega)]
  have regs : w.reg 48=0 ∧ w.reg 49=0+x*y-1 := by
    simp (config := {decide := true}) only [w,init,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,args.rx,args.ry,base.2.1,zero_add,Nat.zero_mod,
      Nat.mod_eq_of_lt h.count,sub_one hxy h.count,and_self]
  let I (l : ℕ) (v : Data) := Loop s v q e C l
  have h₀ : I 0 w := ⟨sw,fun _ _ => rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  have body (l : ℕ) (hl : l<x*y) (v : Data) (τ : ℕ → Fin (radix P n))
      (cur : v.reg 48=0+l) (stop : v.reg 49=0+x*y-1) (one : v.reg 1=1) (inv : I l v) :
      ∃ t z, Exec P X Y τ (.seq prepare u.op) v t z ∧ 0≤t ∧ t ≤ 16+(15*q+16) ∧
        z.reg 48=0+l ∧ z.reg 49=0+x*y-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix P n) 48 (0+l+1)) := by
    obtain ⟨i,j,ij⟩ := index_exists h.hy l hl
    have bv := FM.base_keep base inv.stable
    obtain ⟨d,ed,sd,md,dp,dk,da,db,de⟩ :=
      prepare_correct P X Y τ v i j bv h (args.keep inv.stable) (by omega)
    have move (g : Grid) (M : Matrix (Fin x) (Fin y) ℤ) (sep : g.Separate e x y q)
        (arr : g.Holds s q M) : Code d q (g.atCell i j) (M i j) := by
      intro t ht
      rw [md]
      exact inv.read sep arr i j t ht
    obtain ⟨eq,fit⟩ := spec i j
    rw [eq] at fit
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := correct u P X Y (dropTape τ 16) d
      h.valid h.big (h.ha i j) (h.hb i j) (h.he i j) (FM.base_keep bv sd)
      dp dk da db de (h.sepA i j i j) (h.sepB i j i j)
      (move a A h.sepA arrA) (move b B h.sepB arrB) fit
    have st : Stable v z 47 := fun i hi => (sz _ hi).trans (sd _ hi)
    have frame : Frame v z (e.atCell i j) q := fun t ht => (fz t ht).trans (congrFun md _)
    rw [←eq] at vz
    exact ⟨_,z,.seq ed ez,Nat.zero_le _,Nat.add_le_add_left ht _,
      (st _ (by decide)).trans cur,(st _ (by decide)).trans stop,(st _ (by decide)).trans one,
      inv.next ij h.free st frame vz⟩
  obtain ⟨t,z,ez,_,ht,_,_,_,inv⟩ := exec_range_bounds (base:=0) (m:=x*y)
    (cur:=48) (last:=49) (one:=1) P X Y (dropTape tape 3) w (.seq prepare u.op)
    I (fun _ => 0) (fun _ => 16+(15*q+16)) (by decide) (by decide)
    (by simpa only [zero_add] using hxy) (by simpa only [zero_add] using h.count)
    regs.1 regs.2 ((sw _ (by decide)).trans base.2.1) h₀ body
  rw [rangeCost_const] at ht
  exact ⟨_,Nat.add_le_add_left ht _,z,.seq ew ez,inv.stable,inv.frame,
    fun i j => inv.code i j (index_lt _ _)⟩

end XYSort.RAM.FP.Update
end

-- Solutions.SchurUpdates
section
namespace XYSort.RAM.FP
open Matrix Schur
noncomputable section
variable {b r n q x y : ℕ} {M : SquareZ n}
theorem copy_update (q : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) :
    Update.add.Computes q 0 A 0 A := by
  intro i j
  simp [Update.value]

theorem negate_update (q : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) :
    Update.sub.Computes q 0 0 A (-A) := by
  intro i j
  simp [Update.value]

namespace Block
def T (b r : ℕ) (M : SquareZ n) := U b r M * C M

def N (b r : ℕ) (M : SquareZ n) := -T b r M

def D (b r : ℕ) (M : SquareZ n) := (C M)ᵀ * N b r M

def F (b r : ℕ) (M : SquareZ n) := N b r M * V b r M

def G (b r : ℕ) (M : SquareZ n) := V b r M * (N b r M)ᵀ

def H (b r : ℕ) (M : SquareZ n) := F b r M * (N b r M)ᵀ

theorem D_eq : D b r M = -((C M)ᵀ * (U b r M*C M)) := by
  rw [D,N,T,Matrix.mul_neg]

theorem F_eq : F b r M = -(U b r M*C M * V b r M) := by
  rw [F,N,T,Matrix.neg_mul]

theorem G_eq : G b r M = -(V b r M * (U b r M*C M)ᵀ) := by
  rw [G,N,T,transpose_neg,Matrix.mul_neg]

theorem H_eq : H b r M = U b r M*C M * V b r M * (U b r M*C M)ᵀ := by
  rw [H,F_eq,N,T,transpose_neg,Matrix.mul_neg,Matrix.neg_mul,neg_neg]

theorem update_valid (hb : 0<b) (hq : 8*b+16≤q) :
    Update.shift.valid q (q-2*b) (2*b-1) ∧ Update.shift.valid q (q-4*b) (4*b-1) := by
  simp only [Update.valid]
  omega

theorem W_update (w : Window b (r+1) M) (hn : 1<n) (hq : 8*b+16≤q) :
    Update.shift.Computes (q-2*b) (2*b-1) (D b r M) (J M) (W b r M) := by
  intro i j
  refine ⟨?_,fun _ => ((w.children hn).2.bounds.1 i j).widen (by omega)⟩
  rw [D_eq]
  rfl

theorem TL_update (w : Window b (r+1) M) (hn : 1<n) (hq : 8*b+16≤q) :
    Update.shift.Computes (q-4*b) (4*b-1) (H b r M) (U b r M) (joined b r M).toBlocks₁₁ := by
  intro i j
  refine ⟨?_,fun _ => (w.joined hn (Sum.inl i) (Sum.inl j)).widen (by omega)⟩
  rw [H_eq]
  rfl

theorem TR_update (w : Window b (r+1) M) (hn : 1<n) (hq : 8*b+16≤q) :
    Update.shift.Computes (q-2*b) (2*b-1) (F b r M) 0 (joined b r M).toBlocks₁₂ := by
  intro i j
  refine ⟨?_,fun _ => (w.joined hn (Sum.inl i) (Sum.inr j)).widen (by omega)⟩
  rw [F_eq,Update.value,Matrix.zero_apply,zero_add]
  rfl

theorem BL_update (w : Window b (r+1) M) (hn : 1<n) (hq : 8*b+16≤q) :
    Update.shift.Computes (q-2*b) (2*b-1) (G b r M) 0 (joined b r M).toBlocks₂₁ := by
  intro i j
  refine ⟨?_,fun _ => (w.joined hn (Sum.inr i) (Sum.inl j)).widen (by omega)⟩
  rw [G_eq,Update.value,Matrix.zero_apply,zero_add]
  rfl

theorem BR_update (q : ℕ) :
    Update.add.Computes q 0 (V b r M) 0 (joined b r M).toBlocks₂₂ :=
  copy_update q (V b r M)

end Block
end
end XYSort.RAM.FP
end

-- Solutions.FastMatStart
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem matStart_det (S : Scheme) (K : ℕ) : ClockDeterministic (matStart S K) := rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatTables
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem loadTables_det (S : Scheme) (K : ℕ) : ClockDeterministic (loadTables S K) := by
  have ok {R : ℕ} (M : Mat R ℤ) : (install M).clockDeterministic=true := install_det _
  unfold ClockDeterministic loadTables put
  simp only [Cmd.clockDeterministic,ok]
  rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatProduct
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
theorem product_det (S : Scheme) (K : ℕ) : ClockDeterministic (product S K) :=
  Bool.and_eq_true_iff.mpr ⟨matStart_det _ _,Bool.and_eq_true_iff.mpr ⟨loadTables_det _ _,matrix_det⟩⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastSlack
section
namespace XYSort.Fast
theorem depth_bounds {K l : ℕ} (hk : 2≤K) (hl : 0<l) :
    0<depth K l ∧ l≤K^depth K l ∧ K^depth K l≤K*l := by
  unfold depth
  refine ⟨by omega,(Nat.le_pow_clog hk _).trans (Nat.pow_le_pow_right (by omega)
    (le_max_right _ _)),?_⟩
  by_cases h : 1<l
  · have pos := Nat.clog_pos hk h
    rw [max_eq_right pos,← Nat.succ_pred_eq_of_pos pos,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hk h).le
  · have e : Nat.clog K l≤0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [max_eq_left (by omega),pow_one]
    exact Nat.le_mul_of_pos_right _ hl

end XYSort.Fast
end

-- Solutions.SignedGridMul
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
theorem mul_det (S : Scheme) (K : ℕ) : ClockDeterministic (mul S K) := by
  have k : ClockDeterministic (kernel S K) :=
    Bool.and_eq_true_iff.mpr ⟨rfl,FP.product_det (FM.Multi.product_det _ _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨k,rfl⟩⟩⟩

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurViews
section
namespace XYSort.RAM.FP.Grid
open MS Schur Matrix
variable {n x y p l : ℕ} {g : Grid} {s : Data} {A : Matrix (Fin x) (Fin y) ℤ} {M : SquareZ n}
def transpose (g : Grid) : Grid := ⟨g.a,g.c,g.r⟩

theorem Holds.transpose (h : g.Holds s p A) : g.transpose.Holds s p Aᵀ := by
  intro i j
  rw [Grid.transpose,transpose_apply]
  dsimp
  rw [add_right_comm]
  exact h j i

theorem left_index (i : Fin (n/2)) : ((splitIndex n).symm (Sum.inl i)).val=i.val := by
  simp [splitIndex,finSumFinEquiv_apply_left]

theorem right_index (i : Fin (n-n/2)) : ((splitIndex n).symm (Sum.inr i)).val=n/2+i.val := by
  simp [splitIndex,finSumFinEquiv_apply_right]

theorem Holds.leading (h : g.Holds s p M) : g.Holds s p (Block.A M) := by
  intro i j
  have a := h ((splitIndex n).symm (.inl i)) ((splitIndex n).symm (.inl j))
  rw [left_index,left_index] at a
  exact a

theorem Holds.cross (h : g.Holds s p M) : (g.right (n/2)).Holds s p (Block.C M) := by
  intro i j
  have a := h ((splitIndex n).symm (.inl i)) ((splitIndex n).symm (.inr j))
  rw [left_index,right_index,add_mul,←add_assoc,add_right_comm g.a] at a
  exact a

theorem Holds.trailing (h : g.Holds s p M) : (g.corner (n/2)).Holds s p (Block.J M) := by
  intro i j
  have a := h ((splitIndex n).symm (.inr i)) ((splitIndex n).symm (.inr j))
  rw [right_index,right_index,add_mul,add_mul,←add_assoc,←add_assoc,add_right_comm (g.a+n/2*g.r)] at a
  exact a

theorem holds_join {W : Matrix (Halves n) (Halves n) ℤ}
    (tl : g.Holds s p W.toBlocks₁₁) (tr : (g.right (n/2)).Holds s p W.toBlocks₁₂)
    (bl : (g.bottom (n/2)).Holds s p W.toBlocks₂₁)
    (br : (g.corner (n/2)).Holds s p W.toBlocks₂₂) :
    g.Holds s p (reindex (splitIndex n).symm (splitIndex n).symm W) := by
  intro i j
  obtain ⟨i,rfl⟩ := (splitIndex n).symm.surjective i
  obtain ⟨j,rfl⟩ := (splitIndex n).symm.surjective j
  rw [reindex_apply,submatrix_apply,Equiv.symm_symm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [left_index,left_index];exact tl i j
    | inr j =>
      rw [left_index,right_index,add_mul,←add_assoc,add_right_comm g.a]
      exact tr i j
  | inr i =>
    cases j with
    | inl j =>
      rw [right_index,left_index,add_mul,←add_assoc]
      exact bl i j
    | inr j =>
      rw [right_index,right_index,add_mul,add_mul,←add_assoc,←add_assoc,add_right_comm (g.a+n/2*g.r)]
      exact br i j

theorem at_row (a D p : ℕ) (i : Fin x) (j : Fin y) :
    (row a D p).atCell i j=a+(i.val*D+j.val)*p := by
  simp only [row,atCell,add_mul,mul_assoc,add_assoc]

theorem row_free {D : ℕ} (a p x : ℕ) (h : y≤D) : (row a D p).Free x y p := by
  intro i j i' j' ne
  change Apart ((row a D p).atCell i j) p ((row a D p).atCell i' j') p
  rw [at_row,at_row]
  have diff : i.val*D+j.val≠i'.val*D+j'.val := by
    intro eq
    have dij : Update.index i (j.castLE h) = Update.index i' (j'.castLE h) := eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Update.index_inj dij)
    have val := congrArg Fin.val h₂
    exact ne (Prod.ext h₁ (Fin.ext val))
  rcases lt_or_gt_of_ne diff with hlt|hlt
  · left
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega

end XYSort.RAM.FP.Grid
end

-- Solutions.SignedGridDepth
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS
theorem measure_det (S : Scheme) : ClockDeterministic (measure S) := rfl

variable {n order p : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem measureLoop_correct (S : Scheme) (ho : 0<order) (hp : 0<p)
    (fit : S.R^depth S.n order*p<radix P n)
    (left i : ℕ) (eq : i+left=depth S.n order) (pi : 0< i)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (r2 : s.reg 2=S.n^i) (r3 : s.reg 3=S.n) (r4 : s.reg 4=S.R) (r5 : s.reg 5=order-1)
    (rd : s.reg 100=i) (rl : s.reg 101=S.R^i*p) :
    ∃ v, Exec P X Y tape measureLoop s (5*left+2) v ∧ v.mem=s.mem ∧ Stable s v 101 ∧
      v.reg 100=depth S.n order ∧ v.reg 101=S.R^depth S.n order*p := by
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  induction left generalizing i tape s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    have := (depth_bounds hn ho).2.1
    exact ⟨s,.whileFalse (by omega),rfl,fun _ _ => rfl,rd,rl⟩
  | succ left ih =>
    have before : i<Nat.clog S.n order := by unfold depth at eq; omega
    have cmp : S.n^i < order := (Nat.lt_clog_iff_pow_lt hn).mp before
    have area := (Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by omega : 0<S.R)
      (by omega : i+1≤depth S.n order))).trans_lt fit
    have bound := (Nat.pow_le_pow_left nr (i+1)).trans_lt
      ((Nat.le_mul_of_pos_right _ hp).trans_lt area)
    have count := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hn (i+1))).trans bound
    let u := calculate P X Y (dropTape tape 1) s measureStep
    have eu : Exec P X Y (dropTape tape 1) (straight measureStep) s 3 u :=
      straight_exec P X Y _ _ _
    have su : Stable s u 101 := by
      intro j hj
      simp only [u,measureStep,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
        show j≠100 by omega,show j≠101 by omega]
    have step : u.reg 2=S.n^(i+1) ∧ u.reg 100=i+1 ∧ u.reg 101=S.R^(i+1)*p := by
      have rEq : S.R^i*p*S.R = S.R^(i+1)*p := by ring
      have nEq : S.n^i*S.n = S.n^(i+1) := (pow_succ _ _).symm
      simp (config := {decide:=true}) only [u,measureStep,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,rd,rl,base.2.1,r2,r3,r4,rEq,nEq,Nat.mod_eq_of_lt area,
        Nat.mod_eq_of_lt count,Nat.mod_eq_of_lt bound,and_self]
    obtain ⟨z,ez,mz,sz,out⟩ := ih (i+1) (by omega) (by omega) (dropTape tape 5)
      u (FM.base_keep base su) step.1 r3 r4 r5 step.2.1 step.2.2
    rw [show 5*(left+1)+2=1+3+1+(5*left+2) by omega]
    exact ⟨z,.whileTrue (by omega) eu ez,mz,fun k hk => (sz k hk).trans (su k hk),out⟩

theorem measure_correct (tape : ℕ → Fin (radix P n)) (s : Data) (S : Scheme)
    (base : Base n s) (ho : 0<order) (hp : 0<p)
    (fit : S.R^depth S.n order*p<radix P n) (ro : s.reg 122=order) (rp : s.reg 124=p) :
    ∃ v, Exec P X Y tape (measure S) s (measureCost (depth S.n order)) v ∧
      v.mem=s.mem ∧ Stable s v 101 ∧ v.reg 100=depth S.n order ∧
      v.reg 101=S.R^depth S.n order*p := by
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  obtain ⟨hd,le,_⟩ := depth_bounds hn ho
  have area := (Nat.mul_le_mul_right p (Nat.le_self_pow hd.ne' S.R)).trans_lt fit
  have bound := (Nat.le_mul_of_pos_right S.R hp).trans_lt area
  have len := le.trans_lt ((Nat.pow_le_pow_left nr _).trans_lt
    ((Nat.le_mul_of_pos_right _ hp).trans_lt fit))
  have dec : (order+radix P n-1)%radix P n=order-1 := by
    rw [show order+radix P n-1=order-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let u := calculate P X Y tape s (measureInit S)
  have su : Stable s u 101 := by
    intro j hj
    simp only [u,measureInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠100 by omega,show j≠101 by omega]
  have start : u.reg 2=S.n^1 ∧ u.reg 3=S.n ∧ u.reg 4=S.R ∧ u.reg 5=order-1 ∧
      u.reg 100=1 ∧ u.reg 101=S.R^1*p := by
    simp (config := {decide:=true}) only [u,measureInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,ro,rp,base.2.1,pow_one,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt area,
      Nat.mod_eq_of_lt (nr.trans_lt bound),Nat.mod_eq_of_lt (by omega : 1<radix P n),dec,and_self]
  obtain ⟨a,b,c,e,f,g⟩ := start
  obtain ⟨v,ev,mv,sv,out⟩ := measureLoop_correct P X Y S ho hp fit (depth S.n order-1) 1 (by omega) (by decide)
    (dropTape tape 7) u (FM.base_keep base su) a b c e f g
  exact ⟨v,.seq (straight_exec P X Y (measureInit S) tape s) ev,mv,
    fun k hk => (sv k hk).trans (su k hk),out⟩

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurArena
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
namespace Arena
variable {C : Arena} {n R a r l j k : ℕ} {s v z : Data}
theorem Fits.qpos (f : C.Fits R) : 0<C.q := by have := f.2.2.1;omega

theorem Fits.step (f : C.Fits R) :
    3+C.D*C.D*C.q+12*C.q+3*C.B+2*((2*C.K)*(2*C.K)) ≤ C.step := f.2.2.2.2.2.1

theorem Room.ok (h : C.Room R a r l) :
    Enough C.S C.K (C.d l) C.m R ∧ C.scratch+C.work l≤C.limit :=
  h.fixed.2.2.2.2.2.2 _ h.pos h.dim

theorem Room.cap (h : C.Room R a r l) : C.limit<R := h.fixed.2.2.2.2.1

theorem Room.space (h : C.Room R a r l) : C.scratch≤C.limit :=
  le_trans (Nat.le_add_right _ _) h.ok.2

theorem Room.ten (h : C.Room R a r l) : a+10*C.step≤C.scratch := by
  have hi := h.hi
  unfold slot at hi
  rw [Nat.add_mul] at hi
  omega

theorem Room.child (h : C.Room R a (r+1) l) (hl : 1<l) (right : Bool) :
    C.Room R (C.slot a (offset right)) r (order right l) := by
  have lo := h.lo
  have hi := h.hi
  have dim := h.dim
  refine ⟨h.fixed,?_,?_,?_,?_⟩
  · cases right <;> simp [order] <;> omega
  · cases right <;> simp [order] <;> omega
  · unfold slot;omega
  · unfold slot at hi ⊢
    rw [Nat.add_mul,Nat.mul_add,Nat.add_mul] at hi
    rw [Nat.add_mul]
    cases right <;> simp only [offset,if_true,if_false,Bool.false_eq_true] <;> omega

theorem slot_succ (C : Arena) (a j : ℕ) : C.slot a (j+1)=C.slot a j+C.step := by
  rw [slot,slot,Nat.succ_mul,add_assoc]

theorem slot_lt (C : Arena) (a : ℕ) (h : j<k) : C.slot a j+C.step≤C.slot a k := by
  rw [←slot_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem grid_push (C : Arena) (a j k : ℕ) :
    C.grid (C.slot a j) k=C.grid a (j+k) := by
  simp only [grid,slot,add_mul,add_assoc]

theorem grid_bounds (f : C.Fits R) {x y : ℕ} (a j : ℕ) (hx : x≤C.D) (hy : y≤C.D)
    (i : Fin x) (k : Fin y) :
    C.slot a j+3 ≤ (C.grid a j).atCell i k ∧
    (C.grid a j).atCell i k+C.q ≤ C.slot a j+C.step := by
  rw [grid,Grid.at_row]
  have hi := Nat.mul_le_mul_right C.D (i.isLt.trans_le hx)
  rw [Nat.succ_mul] at hi
  have hd := Nat.mul_le_mul_right C.q
    (show i.val*C.D+k.val+1≤C.D*C.D by omega)
  rw [Nat.succ_mul] at hd
  have := f.step
  omega

theorem Keep.trans {b : ℕ} (h : C.Keep s v a) (g : C.Keep v z b) (le : a≤b) :
    C.Keep s z a :=
  ⟨fun i hi => (g.1 i hi).trans (h.1 i hi),fun i hi =>
    (g.2 i (by omega)).trans (h.2 i hi)⟩

theorem Keep.saved {b : ℕ} {t : Link} (h : C.Keep s z a) (le : b+3≤a) (sv : Saved s b t) :
    Saved z b t :=
  ⟨(h.2 _ (by omega)).trans sv.1,(h.2 _ (by omega)).trans sv.2.1,
    (h.2 _ (by omega)).trans sv.2.2⟩

theorem Keep.holds {x y : ℕ} {M : Matrix (Fin x) (Fin y) ℤ} {b : ℕ}
    (h : C.Keep s z a) (f : C.Fits R) (hx : x≤C.D) (hy : y≤C.D)
    (le : C.slot b j+C.step≤a) (old : (C.grid b j).Holds s C.q M) :
    (C.grid b j).Holds z C.q M := by
  intro i u t ht
  have bound := (grid_bounds f b j hx hy i u).2
  exact (h.2 ((C.grid b j).atCell i u+t) (by omega)).trans (old _ _ _ ht)

theorem Ready.keep (h : C.Ready n s) (st : Stable s z 122)
    (mem : ∀ i, i<C.zero+C.q → z.mem i=s.mem i) : C.Ready n z :=
  ⟨FM.base_keep h.base st,(st _ (by decide)).trans h.two,(st _ (by decide)).trans h.precision,
    (st _ (by decide)).trans h.exp,(st _ (by decide)).trans h.bits,
    (st _ (by decide)).trans h.delta,(st _ (by decide)).trans h.power,
    (st _ (by decide)).trans h.zero,(st _ (by decide)).trans h.scratch,
    (st _ (by decide)).trans h.width,fun i hi => (mem _ (by omega)).trans (h.empty i hi)⟩

theorem Ready.at (h : C.Ready n s) {p : ℕ} {t : Link} (cur : Cursor s t) (eq : t.tag=p) :
    Branches.At s p := ⟨h.base.2.1,h.base.2.2,cur.1.trans eq,h.two⟩

end Arena
end XYSort.RAM.FP.Stack
end

-- Solutions.SchurTraversal
section
namespace XYSort.RAM.FP.Stack
open MS
variable {n r l t a i : ℕ} {s z v : Data} {C : Arena}
  {P : Program} {X Y : Fin n → ℝ} {B : Link} {M : SquareZ l}
structure Local (C : Arena) (s z : Data) (cut : ℕ) : Prop where
  stable : Stable s z 119
  keep : C.Keep s z cut

theorem Enter.move (h : Enter C n s a l t) (f : Local C s z i) (lo : C.zero+C.q ≤ i) :
    Enter C n z a l t := by
  have st := f.stable
  exact ⟨h.ready.keep (fun j hj => st _ (by omega)) (fun _ _ => f.keep.2 _ (by omega)),
    (st _ (by decide)).trans h.cur.1,(st _ (by decide)).trans h.cur.2.1,
    (st _ (by decide)).trans h.cur.2.2⟩

structure Correct (O : Ops) (C : Arena) (P : Program) {n : ℕ} (X Y : Fin n → ℝ) : Prop where
  scalar : ∀ {r a s M}, C.Room (radix P n) a r 1 → Enter C n s a 1 0 →
    Window C.b r M → (C.grid a 0).Holds s C.q M →
    ∃ z, Timed P X Y O.scalar s z (leafTime C) ∧ Local C s z (a+3) ∧
      (C.grid a 1).Holds z C.q (recurseZ C.b r 1 M)
  left : ∀ {r a l s} {M : SquareZ l}, C.Room (radix P n) a (r+1) l → Enter C n s a l 0 →
    Window C.b (r+1) M → 1<l → (C.grid a 0).Holds s C.q M →
    ∃ z, Timed P X Y O.left s z (inside C l) ∧ Local C s z (a+C.step) ∧
      (C.grid a 2).Holds z C.q (Block.A M)
  right : ∀ {r a l s} {M : SquareZ l}, C.Room (radix P n) a (r+1) l → Enter C n s a l 1 →
    Window C.b (r+1) M → 1<l → (C.grid a 0).Holds s C.q M →
    (C.grid a 3).Holds s C.q (Block.U C.b r M) →
    ∃ z, Timed P X Y O.right s z (inside C l) ∧ Local C s z (a+3) ∧
      (C.grid a 2).Holds z C.q (Block.N C.b r M) ∧
      (C.grid a 3).Holds z C.q (Block.U C.b r M) ∧
      (C.grid a 4).Holds z C.q (Block.W C.b r M)
  combine : ∀ {r a l s} {M : SquareZ l}, C.Room (radix P n) a (r+1) l → Enter C n s a l 2 →
    Window C.b (r+1) M → 1<l →
    (C.grid a 2).Holds s C.q (Block.N C.b r M) →
    (C.grid a 3).Holds s C.q (Block.U C.b r M) →
    (C.grid a 5).Holds s C.q (Block.V C.b r M) →
    ∃ z, Timed P X Y O.combine s z (inside C l) ∧ Local C s z (a+3) ∧
      (C.grid a 1).Holds z C.q (recurseZ C.b (r+1) l M)

theorem return_ready (τ : ℕ → Fin (radix P n)) (room : C.Room (radix P n) a r l)
    (entry : Enter C n s a l t) (saved : Saved s a B) (fit : B.fits (radix P n)) :
    ∃ z, Timed P X Y pop s z 5 ∧ C.Keep s z (a+3) ∧ z.mem=s.mem ∧
      Enter C n z B.base B.order B.tag := by
  have := room.ten
  have := room.fixed.step
  have := room.space
  have := room.cap
  obtain ⟨z,ez,sz,mz,cur⟩ := pop_correct P X Y τ s entry.ready.base
    entry.cur.2.1 (show a+2<radix P n by omega) saved fit
  exact ⟨z,ez,⟨fun _ _ => sz _ (by omega),fun _ _ => congrFun mz _⟩,mz,
    entry.ready.keep sz (fun _ _ => congrFun mz _),cur⟩

theorem descend_ready (τ : ℕ → Fin (radix P n)) (right : Bool)
    {x : ℕ} {A : SquareZ x} (room : C.Room (radix P n) a r l)
    (entry : Enter C n s a l t) (arr : (C.grid a (offset right)).Holds s C.q A) :
    let pos := C.slot a (offset right)
    ∃ z, Timed P X Y (descend right) s z 13 ∧ C.Keep s z pos ∧
      Saved z pos ⟨tag right,a,l⟩ ∧ Link.fits ⟨tag right,a,l⟩ (radix P n) ∧
      Enter C n z pos (order right l) 0 ∧ (C.grid pos 0).Holds z C.q A := by
  let pos := C.slot a (offset right)
  have := room.ten
  have := room.fixed.step
  have := room.space
  have := room.cap
  have dim := room.dim
  have q := room.fixed.qpos
  have root := room.fixed.2.2.2.1
  have db := (Nat.le_mul_of_pos_right C.D root).trans
    (Nat.le_mul_of_pos_right (C.D*C.D) q)
  have fit : a+offset right*C.step+2<radix P n := by
    cases right <;> simp [offset] <;> omega
  obtain ⟨z,ez,sz,fz,link,cur⟩ := descend_correct (a:=a) (l:=l) P X Y τ s right entry.ready.base
    entry.cur.2.1 entry.cur.2.2 entry.ready.two entry.ready.delta fit (by omega) (by omega)
  have lo := room.lo
  have le : a≤pos := Nat.le_add_right _ _
  change Frame s z pos 3 at fz
  have hi : pos+3≤C.limit := by unfold pos Arena.slot; cases right <;> simp [offset] <;> omega
  refine ⟨z,ez,⟨fun _ _ => sz _ (by omega),fun _ _ => fz _ (by omega)⟩,link,?_,
    ⟨entry.ready.keep sz (fun _ _ => fz _ (by omega)),cur⟩,?_⟩
  · simp only [Link.fits,tag];split <;> omega
  · rw [Arena.grid_push,Nat.add_zero]
    intro i j k hk
    exact (fz _ (.inr (by dsimp [pos,Arena.grid,Grid.row];omega))).trans (arr i j k hk)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRegisters
section
namespace XYSort.RAM.FP.Stack
open MS
def Inputs (s : Data) (R : ℕ) : List ℕ → List ℕ → Prop
  | [],[] => True
  | i::is,x::xs => Reads s R i x ∧ Inputs s R is xs
  | _,_ => False

def Written (s : Data) (d : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => s.reg d=x ∧ Written s (d+1) xs

variable {n R d i x : ℕ} {s z : Data} {src vals : List ℕ}
theorem Reads.move (h : Reads s R i x) (st : Stable s z 96) : Reads z R i x :=
  ⟨h.1,(st _ (by have := h.1;omega)).trans h.2.1,h.2.2⟩

theorem Inputs.move (h : Inputs s R src vals) (st : Stable s z 96) : Inputs z R src vals := by
  induction src generalizing vals with
  | nil => cases vals <;> exact h
  | cons i is ih =>
    cases vals with
    | nil => exact h
    | cons x xs =>
      rw [Inputs] at h ⊢
      exact ⟨h.1.move st,ih h.2⟩

theorem feed_correct (P : Program) (X Y : Fin n → ℝ)
    (hd : 50≤d) (hi : d+src.length≤97) (base : Base n s)
    (h : Inputs s (radix P n) src vals) :
    ∃ z, Timed P X Y (feed d src) s z src.length ∧ z.mem=s.mem ∧
      (∀ j, j<d ∨ 97≤j → z.reg j=s.reg j) ∧ Written z d vals := by
  induction src generalizing vals d s with
  | nil =>
    cases vals with
    | nil => exact ⟨s,⟨0,le_rfl,fun _ => .skip⟩,rfl,fun _ _ => rfl,by simp [Written]⟩
    | cons => exact (show False from h).elim
  | cons i is ih =>
    cases vals with
    | nil => exact (show False from h).elim
    | cons x xs =>
      rw [Inputs] at h
      rw [List.length_cons] at hi
      let w := s.write (radix P n) d (s.reg i+s.reg 9)
      have ew : Timed P X Y (.bin d .add i 9) s w 1 := ⟨1,le_rfl,fun _ => .prim _⟩
      have sw : Stable s w 96 := fun j hj => if_neg (by omega)
      have val : w.reg d=x := by simp [w,Data.write,base.2.2,h.1.2.1,Nat.mod_eq_of_lt h.1.2.2]
      obtain ⟨z,ez,mz,sz,vz⟩ := ih (d:=d+1) (by omega) (by omega)
        (FM.base_keep base sw) (h.2.move sw)
      refine ⟨z,?_,mz,?_,?_⟩
      · rw [feed,List.length_cons,Nat.add_comm is.length]
        exact ew.seq ez
      · intro j hj
        exact (sz j (by omega)).trans (if_neg (by omega))
      · rw [Written]
        exact ⟨(sz _ (by omega)).trans val,vz⟩

theorem Pins.read.transpose {u : Pins} {g : Grid} (h : u.read s R g) :
    u.transpose.read s R g.transpose := ⟨h.1,h.2.2,h.2.1⟩

theorem Pins.read.move {u : Pins} {g : Grid} (h : u.read s R g) (st : Stable s z 96) :
    u.read z R g := ⟨h.1.move st,h.2.1.move st,h.2.2.move st⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurCalls
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z l p k r a : ℕ} {g h o : Grid} {s v : Data}
structure Changed (C : Arena) (s v : Data) (g : Grid) (x y : ℕ) : Prop where
  stable : Stable s v 96
  frame : ∀ j, j<C.scratch ∨ C.limit≤j →
    (∀ (i : Fin x) (k : Fin y), j<g.atCell i k ∨ g.atCell i k+C.q≤j) → v.mem j=s.mem j

theorem Changed.keep (f : Changed C s v o x y) {a : ℕ} (lo : a≤C.scratch)
    (low : ∀ (i : Fin x) (j : Fin y), a≤o.atCell i j)
    (high : ∀ (i : Fin x) (j : Fin y), o.atCell i j+C.q≤C.limit) : Local C s v a := by
  refine ⟨fun i hi => f.stable _ (by omega),fun i hi => f.stable _ (by omega),?_⟩
  intro j hj
  apply f.frame _ (by omega)
  intro i k
  have := low i k
  have := high i k
  omega

theorem Changed.holds {w t : ℕ} {M : Matrix (Fin w) (Fin t) ℤ}
    (f : Changed C s v o x y) (arr : g.Holds s C.q M)
    (low : ∀ (i : Fin w) (j : Fin t), g.atCell i j+C.q≤C.scratch)
    (sep : ∀ (i : Fin w) (j : Fin t) (i' : Fin x) (j' : Fin y),
      Apart (g.atCell i j) C.q (o.atCell i' j') C.q) : g.Holds v C.q M := by
  intro i j u hu
  have bd := low i j
  refine (f.frame (g.atCell i j+u) (by omega) ?_).trans (arr i j u hu)
  intro i' j'
  have na := sep i j i' j'
  unfold Apart at na
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem MapPins.correct (m : MapPins) {u : Update} {A B O : Matrix (Fin x) (Fin y) ℤ}
    (base : Base n s) (rp : Reads s (radix P n) m.p p) (rk : Reads s (radix P n) m.k k)
    (rx : Reads s (radix P n) m.x x) (ry : Reads s (radix P n) m.y y)
    (ra : m.A.read s (radix P n) g) (rb : m.B.read s (radix P n) h) (ro : m.O.read s (radix P n) o)
    (room : u.Room x y C.q p k g h o (radix P n))
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) (spec : u.Computes p k A B O) :
    ∃ z, Timed P X Y (m.run u) s z (15+Update.cost x y C.q) ∧
      Changed C s z o x y ∧ o.Holds z C.q O := by
  have zero : Reads s (radix P n) 9 0 := ⟨.inl rfl,base.2.2,by have := room.big;omega⟩
  have pairs : Inputs s (radix P n)
      [m.p,m.k,9,9,m.x,m.y,m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]
      [p,k,0,0,x,y,g.a,g.r,g.c,h.a,h.r,h.c,o.a,o.r,o.c] := by
    simp only [Inputs]
    exact ⟨rp,rk,zero,zero,rx,ry,ra.1,ra.2.1,ra.2.2,rb.1,rb.2.1,rb.2.2,ro.1,ro.2.1,ro.2.2,trivial⟩
  obtain ⟨v,ev,mv,sv,wv⟩ := feed_correct P X Y (d:=50) (by decide) (by simp) base pairs
  simp only [Written] at wv
  obtain ⟨vp,vk,_,_,vx,vy,ga,gr,gc,ha,hr,hc,oa,oir,oc,_⟩ := wv
  have args : Update.Args v x y p k g h o :=
    ⟨vp,vk,vx,vy,⟨ga,gr,gc⟩,⟨ha,hr,hc⟩,oa,oir,oc⟩
  have st : Stable s v 96 := fun i hi => sv _ (by omega)
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := Update.run_correct P X Y tape v (FM.base_keep base st) args room
    (A:=A) (B:=B) (by intro i j u hu;rw [mv];exact arrA i j u hu)
    (by intro i j u hu;rw [mv];exact arrB i j u hu) spec
  exact ⟨z,ev.seq (timed_of (Update.run_det _) ez ht),
    ⟨fun j hj => (sz j (by omega)).trans (st j hj),fun j _ hj => (fz _ hj).trans (congrFun mv _)⟩,out⟩

include tape in
theorem MulPins.correct (m : MulPins) {A : Matrix (Fin x) (Fin y) ℤ}
    {B : Matrix (Fin y) (Fin z) ℤ} (base : Base n s) (common : Common C s (radix P n) l)
    (rx : Reads s (radix P n) m.x x) (ry : Reads s (radix P n) m.y y)
    (rz : Reads s (radix P n) m.z z)
    (ra : m.A.read s (radix P n) g) (rb : m.B.read s (radix P n) h) (ro : m.O.read s (radix P n) o)
    (room : GridMul.Room C.S C.K (C.d l) C.m x y z g h o C.scratch (radix P n))
    (cap : C.scratch+C.work l≤C.limit)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) :
    ∃ v, Timed P X Y (m.run C.S C.K) s v (17+GridMul.cost C.S C.K (C.d l) C.m) ∧
      Changed C s v o x z ∧ o.Holds v C.q (A*B) := by
  have pairs : Inputs s (radix P n)
      [100,125,m.x,m.y,m.z,124,101,130,m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]
      [C.d l,C.m,x,y,z,C.q,C.S.R^(C.d l)*C.q,C.scratch,g.a,g.r,g.c,h.a,h.r,h.c,o.a,o.r,o.c] := by
    simp only [Inputs]
    exact ⟨common.d,common.m,rx,ry,rz,common.q,common.size,common.scratch,ra.1,ra.2.1,
      ra.2.2,rb.1,rb.2.1,rb.2.2,ro.1,ro.2.1,ro.2.2,trivial⟩
  obtain ⟨v,ev,mv,sv,wv⟩ := feed_correct P X Y (d:=80) (by decide) (by simp) base pairs
  simp only [Written] at wv
  obtain ⟨vd,vm,vx,vy,vz,vp,vl,vu,ga,gr,gc,ha,hr,hc,oa,oir,oc,_⟩ := wv
  have args : GridMul.Args v C.S C.K (C.d l) C.m x y z g h o C.scratch :=
    ⟨vd,vm,vx,vy,vz,vp,vl,vu,⟨ga,gr,gc⟩,⟨ha,hr,hc⟩,oa,oir,oc⟩
  have st : Stable s v 96 := fun i hi => sv _ (by omega)
  obtain ⟨t,ht,w,ew,sw,fw,out⟩ := GridMul.mul_correct P X Y tape v (FM.base_keep base st) args room
    (A:=A) (B:=B) (by intro i j u hu;rw [mv];exact arrA i j u hu)
    (by intro i j u hu;rw [mv];exact arrB i j u hu)
  refine ⟨w,ev.seq (timed_of (GridMul.mul_det _ _) ew ht),
    ⟨fun j hj => (sw j (by omega)).trans (st j hj),?_⟩,out⟩
  intro j hj hs
  unfold Arena.work at cap
  exact (fw _ (by omega) hs).trans (congrFun mv _)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurBank
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r j t R : ℕ} {s v : Data}
theorem Bank.row (b : Bank C R n a l s) (j : ℕ) (hj : j≤8) :
    (rowPins (110+j)).read s R (C.grid a j) :=
  ⟨b.ptr _ hj,b.col,b.total⟩

theorem Bank.zeros (b : Bank C R n a l s) (x y : ℕ) :
    C.zeros.Holds s C.q (0 : Matrix (Fin x) (Fin y) ℤ) := by
  intro i j
  simpa [Arena.zeros] using b.empty

theorem Bank.move (b : Bank C R n a l s) (st : Stable s v 96) (h : Code v C.q C.zero 0) :
    Bank C R n a l v :=
  ⟨FM.base_keep b.base st,⟨b.common.d.move st,b.common.m.move st,b.common.q.move st,
    b.common.size.move st,b.common.scratch.move st⟩,b.lo.move st,b.hi.move st,b.total.move st,
    b.blank.move st,b.short.move st,b.sh2.move st,b.narrow.move st,b.sh4.move st,b.col.move st,
    fun i hi => (b.ptr i hi).move st,b.zero.move st,h,b.cross.move st,b.trailing.move st,
    b.tr.move st,b.bl.move st,b.br.move st⟩

theorem Bank.next {g : Grid} (b : Bank C R n a l s) (f : Changed C s v g x y)
    (loc : Local C s v (a+t)) (lo : C.zero+C.q≤a) : Bank C R n a l v :=
  b.move f.stable (fun i hi => (loc.keep.2 _ (by omega)).trans (b.empty i hi))

theorem Local.trans {i j : ℕ} {w : Data} (h : Local C s v i) (k : Local C v w j) (le : i≤j) :
    Local C s w i := ⟨fun _ hj => (k.stable _ hj).trans (h.stable _ hj),h.keep.trans k.keep le⟩

theorem Arena.Room.sizes (h : C.Room R a r l) :
    C.q<R ∧ C.B<R ∧ C.width<R ∧ C.D<R ∧ C.m<R ∧ C.step<R ∧ l<R ∧ 8<R := by
  have step := h.fixed.step
  have := h.fixed.qpos
  have := h.ten
  have := h.space
  have := h.cap
  have := h.fixed.2.2.1
  have := h.dim
  have hm : C.m≤C.q := (Nat.lt_two_pow_self (n:=C.m)).le.trans
    (Nat.pow_le_pow_left h.fixed.1 C.m)
  have hw := Nat.mul_le_mul_right C.q (Nat.le_mul_of_pos_right C.D h.fixed.2.2.2.1)
  have hd := Nat.le_mul_of_pos_right C.D h.fixed.qpos
  unfold Arena.width
  omega

theorem Arena.Room.gridCap (h : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+C.step≤C.scratch := by
  have le := Nat.mul_le_mul_right C.step hj
  have := h.ten
  unfold Arena.slot
  omega

theorem Arena.Room.gridPtr (h : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+3<R := by
  have := h.gridCap j hj
  have := h.fixed.step
  have := h.space
  have := h.cap
  omega

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurOffsets
section
namespace XYSort.RAM.FP.Stack
open MS
structure Offsets (C : Arena) (R l : ℕ) (s : Data) : Prop where
  lo : Reads s R 102 (l/2)
  hi : Reads s R 103 (l-l/2)
  short : Reads s R 107 (C.q-2*C.b)
  sh2 : Reads s R 106 (2*C.b-1)
  narrow : Reads s R 109 (C.q-4*C.b)
  sh4 : Reads s R 108 (4*C.b-1)

variable {C : Arena} {n a l r t R : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def Unaltered (s z : Data) (i j : ℕ) :=
  ∀ k, k < 2 ∨ k=9 ∨ 97≤k ∧ (k < i ∨ j<k) → z.reg k=s.reg k

private theorem subtract {x y R : ℕ} (h : y≤x) (cap : x<R) :
    (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

include tape in
theorem offset_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) (hb : 0<C.b) :
    ∃ z, Timed P X Y (straight offsetOps) s z 8 ∧ Unaltered s z 102 109 ∧ z.mem=s.mem ∧
      Offsets C (radix P n) l z := by
  let z := calculate P X Y tape s offsetOps
  have ez : Exec P X Y tape (straight offsetOps) s 8 z := straight_exec P X Y _ _ _
  obtain ⟨q,_,_,_,_,_,len,_⟩ := room.sizes
  have wide := room.fixed.2.2.1
  have len' : s.reg 122=l := entry.cur.2.2
  have f := entry.ready
  have h1 : 2*C.b<radix P n := by omega
  have h2 : 4*C.b<radix P n := by omega
  have vals : z.reg 102=l/2 ∧ z.reg 103=l-l/2 ∧ z.reg 106=2*C.b-1 ∧
      z.reg 107=C.q-2*C.b ∧ z.reg 108=4*C.b-1 ∧ z.reg 109=C.q-4*C.b := by
    simp (config := {decide := true}) only [z,offsetOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,len',f.two,f.bits,f.precision,f.base.2.1,
      Nat.mod_eq_of_lt (show l/2<radix P n by omega),subtract (by omega : l/2≤l) len,
      show C.b+C.b=2*C.b by omega,show 2*C.b+2*C.b=4*C.b by omega,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,subtract (by omega : 1≤2*C.b) h1,
      subtract (by omega : 1≤4*C.b) h2,subtract (by omega : 2*C.b≤C.q) q,
      subtract (by omega : 4*C.b≤C.q) q,and_self]
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := vals
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,rfl,
    ⟨⟨by decide,v1,by omega⟩,⟨by decide,v2,by omega⟩,⟨by decide,v4,by omega⟩,
      ⟨by decide,v3,by omega⟩,⟨by decide,v6,by omega⟩,⟨by decide,v5,by omega⟩⟩⟩
  intro i hi
  simp only [z,offsetOps,calculate,Prim.eval,Data.write,if_neg (show i≠2 by omega),
    if_neg (show i≠3 by omega),if_neg (show i≠102 by omega),if_neg (show i≠103 by omega),
    if_neg (show i≠106 by omega),if_neg (show i≠107 by omega),if_neg (show i≠108 by omega),
    if_neg (show i≠109 by omega)]

set_option maxHeartbeats 700000 in
include tape in
theorem pointer_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) :
    ∃ z, Timed P X Y (straight pointerOps) s z 10 ∧ Unaltered s z 110 118 ∧ z.mem=s.mem ∧
      ∀ j, j≤8 → Reads z (radix P n) (110+j) (C.slot a j+3) := by
  let z := calculate P X Y tape s pointerOps
  have ez : Exec P X Y tape (straight pointerOps) s 10 z := straight_exec P X Y _ _ _
  have ha : s.reg 121=a := entry.cur.2.1
  have fit := room.gridPtr
  have big : 3<radix P n := by have := fit 0 (by decide);omega
  have first : a+3=C.slot a 0+3 := by simp [Arena.slot]
  have nxt (i : ℕ) : C.slot a i+3+C.step=C.slot a (i+1)+3 := by rw [Arena.slot_succ];omega
  refine ⟨z,timed_of (by rfl) ez le_rfl,?_,rfl,?_⟩
  · intro i hi
    simp only [z,pointerOps,calculate,Prim.eval,Data.write,if_neg (show i≠2 by omega),
      if_neg (show i≠110 by omega),if_neg (show i≠111 by omega),if_neg (show i≠112 by omega),
      if_neg (show i≠113 by omega),if_neg (show i≠114 by omega),if_neg (show i≠115 by omega),
      if_neg (show i≠116 by omega),if_neg (show i≠117 by omega),if_neg (show i≠118 by omega)]
  intro j hj
  refine ⟨by omega,?_,fit _ hj⟩
  interval_cases j <;>
    simp (config := {decide := true}) only [z,pointerOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ha,entry.ready.delta,Nat.mod_eq_of_lt big,first,nxt,
      Nat.mod_eq_of_lt (fit 0 (by decide)),Nat.mod_eq_of_lt (fit 1 (by decide)),
      Nat.mod_eq_of_lt (fit 2 (by decide)),Nat.mod_eq_of_lt (fit 3 (by decide)),
      Nat.mod_eq_of_lt (fit 4 (by decide)),Nat.mod_eq_of_lt (fit 5 (by decide)),
      Nat.mod_eq_of_lt (fit 6 (by decide)),Nat.mod_eq_of_lt (fit 7 (by decide)),
      Nat.mod_eq_of_lt (fit 8 (by decide))]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurSetup
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {C : Arena} {n a l r t R : ℕ} {s z : Data}
theorem Enter.regs (h : Enter C n s a l t) (st : Stable s z 119) (mem : z.mem=s.mem) :
    Enter C n z a l t :=
  ⟨h.ready.keep (fun _ _ => st _ (by omega)) (fun _ _ => congrFun mem _),
    (st _ (by decide)).trans h.cur.1,(st _ (by decide)).trans h.cur.2.1,
    (st _ (by decide)).trans h.cur.2.2⟩

theorem Arena.Room.tiles (room : C.Room R a r l) (j : ℕ) (hj : j≤8) :
    C.slot a j+3+l/2*C.width+l/2*C.q<R := by
  have step := room.fixed.step
  have := room.dim
  have := room.gridCap j hj
  have := room.cap
  have := room.space
  have top : l/2*C.D+l/2≤C.D*C.D := by
    have u := Nat.mul_le_mul_right C.D (show l/2+1≤C.D by have := room.pos;omega)
    rw [Nat.succ_mul] at u
    omega
  have v := Nat.mul_le_mul_right C.q top
  rw [add_mul,mul_assoc] at v
  unfold Arena.width
  omega

theorem prepare_det (S : Scheme) : ClockDeterministic (prepare S) := by rfl

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem tile_prepare (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t)
    (offs : Offsets C (radix P n) l s)
    (ptr : ∀ j, j≤8 → Reads s (radix P n) (110+j) (C.slot a j+3))
    (d : Reads s (radix P n) 100 (C.d l))
    (area : Reads s (radix P n) 101 (C.S.R^(C.d l)*C.q)) :
    ∃ z, Timed P X Y (straight tileOps) s z 7 ∧ Stable s z 119 ∧ z.mem=s.mem ∧
      Bank C (radix P n) n a l z := by
  let z := calculate P X Y tape s tileOps
  have ez : Exec P X Y tape (straight tileOps) s 7 z := straight_exec P X Y _ _ _
  have stable (j : ℕ) (hj : j<2 ∨ j=9 ∨ 100≤j ∧ (j<104 ∨ 105<j)) : z.reg j=s.reg j := by
    simp only [z,tileOps,calculate,Prim.eval,Data.write,if_neg (show j≠2 by omega),
      if_neg (show j≠3 by omega),if_neg (show j≠97 by omega),if_neg (show j≠98 by omega),
      if_neg (show j≠99 by omega),if_neg (show j≠104 by omega),if_neg (show j≠105 by omega)]
  have st : Stable s z 119 := fun _ _ => stable _ (by omega)
  have f := entry.ready
  have ready := (entry.regs st (show z.mem=s.mem by rfl)).ready
  have low := room.tiles 0 (by decide)
  have high := room.tiles 1 (by decide)
  have p0 : s.reg 110=C.slot a 0+3 := (ptr _ (by decide : 0≤8)).2.1
  have p1 : s.reg 111=C.slot a 1+3 := (ptr _ (by decide : 1≤8)).2.1
  have tr : C.slot a 1+3+l/2*C.q<radix P n := by omega
  have bl : C.slot a 1+3+l/2*C.width<radix P n := by omega
  have cr : C.slot a 0+3+l/2*C.q<radix P n := by omega
  have rev : C.slot a 0+3+l/2*C.q+l/2*C.width<radix P n := by omega
  have vals : z.reg 97=C.slot a 0+3+l/2*C.q ∧
      z.reg 98=C.slot a 0+3+l/2*C.width+l/2*C.q ∧
      z.reg 99=C.slot a 1+3+l/2*C.q ∧ z.reg 104=C.slot a 1+3+l/2*C.width ∧
      z.reg 105=C.slot a 1+3+l/2*C.width+l/2*C.q := by
    simp (config := {decide := true}) only [z,tileOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,f.precision,f.width,offs.lo.2.1,p0,p1,Nat.mod_eq_of_lt cr,
      Nat.mod_eq_of_lt tr,Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt rev,
      Nat.mod_eq_of_lt (show l/2*C.q<radix P n by omega),
      Nat.mod_eq_of_lt (show l/2*C.width<radix P n by omega),true_and,and_true]
    omega
  obtain ⟨q,_,wd,_,m,_,_,big⟩ := room.sizes
  have hz := room.lo
  have := room.ten
  have := room.space
  have := room.cap
  have zero : Reads z (radix P n) 9 0 := ⟨by decide,ready.base.2.2,by omega⟩
  have col : Reads z (radix P n) 131 C.width := ⟨by decide,ready.width,wd⟩
  have prec : Reads z (radix P n) 124 C.q := ⟨by decide,ready.precision,q⟩
  have rd {j v : ℕ} (h : Reads s (radix P n) j v) (hj : 100≤j ∧ (j<104 ∨ 105<j)) :
      Reads z (radix P n) j v := ⟨h.1,(stable _ (by omega)).trans h.2.1,h.2.2⟩
  obtain ⟨v1,v2,v3,v4,v5⟩ := vals
  refine ⟨z,timed_of (by rfl) ez le_rfl,st,rfl,⟨ready.base,
    ⟨rd d (by decide),⟨by decide,ready.exp,m⟩,prec,rd area (by decide),
      ⟨by decide,ready.scratch,by omega⟩⟩,rd offs.lo (by decide),rd offs.hi (by decide),prec,zero,
    rd offs.short (by decide),rd offs.sh2 (by decide),rd offs.narrow (by decide),rd offs.sh4 (by decide),
    col,fun i hi => rd (ptr _ hi) (by omega),⟨⟨by decide,ready.zero,by change C.zero<radix P n;omega⟩,zero,zero⟩,ready.empty,
    ⟨⟨by decide,v1,cr⟩,col,prec⟩,⟨⟨by decide,v2,low⟩,col,prec⟩,⟨⟨by decide,v3,tr⟩,col,prec⟩,
    ⟨⟨by decide,v4,bl⟩,col,prec⟩,⟨⟨by decide,v5,high⟩,col,prec⟩⟩⟩

include tape in
theorem prepare_correct (room : C.Room (radix P n) a r l) (entry : Enter C n s a l t) (hb : 0<C.b) :
    ∃ z, Timed P X Y (prepare C.S) s z (GridMul.measureCost (C.d l)+25) ∧
      Stable s z 119 ∧ z.mem=s.mem ∧ Bank C (radix P n) n a l z := by
  have cap := room.cap
  have fit := room.ok.2
  unfold Arena.work GridMul.size at fit
  have area : C.S.R^(C.d l)*C.q<radix P n := by unfold Arena.q;omega
  have hd := room.ok.1.hd
  have hR : 2≤C.S.R := by
    have := C.S.hn
    exact (this.trans (Nat.le_mul_of_pos_left _ (by omega))).trans C.S.width
  have dp := (Nat.lt_two_pow_self (n:=C.d l)).trans_le
    ((Nat.pow_le_pow_left hR _).trans (Nat.le_mul_of_pos_right _ room.fixed.qpos))
  obtain ⟨u,eu,mu,su,ud,ua⟩ := GridMul.measure_correct P X Y tape s C.S entry.ready.base
    room.pos room.fixed.qpos (show C.S.R^Fast.depth C.S.n l*C.q<radix P n from area)
    entry.cur.2.2 entry.ready.precision
  have eu' := entry.regs (z:=u) (fun _ _ => su _ (by omega)) mu
  obtain ⟨v,ev,sv,mv,off⟩ := offset_prepare P X Y tape u room eu' hb
  have ev' := eu'.regs (z:=v) (fun _ _ => sv _ (by omega)) mv
  obtain ⟨w,ew,sw,mw,ptr⟩ := pointer_prepare P X Y tape v room ev'
  have ew' := ev'.regs (z:=w) (fun _ _ => sw _ (by omega)) mw
  have rd {j m : ℕ} (h : Reads v (radix P n) j m) (hj : 102≤j ∧ j≤109) :
      Reads w (radix P n) j m := ⟨h.1,(sw _ (by omega)).trans h.2.1,h.2.2⟩
  have wo : Offsets C (radix P n) l w :=
    ⟨rd off.lo (by decide),rd off.hi (by decide),rd off.short (by decide),
      rd off.sh2 (by decide),rd off.narrow (by decide),rd off.sh4 (by decide)⟩
  obtain ⟨z,ez,sz,mz,bank⟩ := tile_prepare P X Y tape w room ew' wo ptr
    ⟨by decide,(sw _ (by decide)).trans ((sv _ (by decide)).trans ud),dp.trans area⟩
    ⟨by decide,(sw _ (by decide)).trans ((sv _ (by decide)).trans ua),area⟩
  exact ⟨z,(timed_of (GridMul.measure_det _) eu le_rfl).seq (ev.seq (ew.seq ez)),
    fun i hi => (sz i hi).trans ((sw i (by omega)).trans ((sv i (by omega)).trans
      (su i (by omega)))),mz.trans (mw.trans (mv.trans mu)),bank⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurSlots
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r i j k R t w : ℕ} {g h o : Grid} {s v : Data}
structure InSlot (C : Arena) (a j : ℕ) (g : Grid) (x y : ℕ) : Prop where
  index : j≤8
  low : ∀ (i : Fin x) (k : Fin y), C.slot a j+3≤g.atCell i k
  high : ∀ (i : Fin x) (k : Fin y), g.atCell i k+C.q≤C.slot a j+C.step
  free : g.Free x y C.q

def Disjoint (C : Arena) (g : Grid) (x y : ℕ) (h : Grid) (z w : ℕ) :=
  ∀ (i : Fin x) (j : Fin y) (i' : Fin z) (j' : Fin w),
    Apart (g.atCell i j) C.q (h.atCell i' j') C.q

theorem InSlot.disjoint (f : InSlot C a i g x y) (f' : InSlot C a j h z w) (ne : i≠j) :
    Disjoint C g x y h z w := by
  intro m u t v
  have le := f.high m u
  have le' := f'.high t v
  have lo := f.low m u
  have lo' := f'.low t v
  rcases lt_or_gt_of_ne ne with lt|lt
  · have := C.slot_lt a lt
    left;omega
  · have := C.slot_lt a lt
    right;omega

theorem InSlot.transpose (f : InSlot C a i g x y) : InSlot C a i g.transpose y x := by
  have eq (b : Fin y) (k : Fin x) : g.transpose.atCell b k=g.atCell k b := by
    simp only [Grid.transpose,Grid.atCell,add_right_comm]
  refine ⟨f.index,fun b k => (f.low k b).trans_eq (eq b k).symm,?_,?_⟩
  · intro b k
    rw [eq]
    exact f.high k b
  · intro u b u' b' ne
    change Apart (g.transpose.atCell u b) C.q (g.transpose.atCell u' b') C.q
    rw [eq,eq]
    apply f.free
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ne rfl

theorem InSlot.below (f : InSlot C a j g x y) (room : C.Room R a r l)
    (i : Fin x) (k : Fin y) : g.atCell i k+C.q≤C.scratch :=
  (f.high i k).trans (room.gridCap _ f.index)

theorem InSlot.low_base (f : InSlot C a j g x y) (i : Fin x) (k : Fin y) :
    a+3≤g.atCell i k := by
  have := f.low i k
  unfold Arena.slot at this
  omega

theorem InSlot.zeros (f : InSlot C a j g x y) (room : C.Room R a r l) :
    C.zeros.Separate g x y C.q := by
  intro i k i' k'
  have := f.low_base i' k'
  have := room.lo
  left
  simpa only [Arena.zeros,Grid.atCell,mul_zero,add_zero] using
    (show C.zero+C.q≤g.atCell i' k' by omega)

theorem InSlot.fits (f : InSlot C a j g x y) (room : C.Room R a r l) :
    g.Room x y C.q R :=
  fun i k => (f.below room i k).trans_lt (room.space.trans_lt room.cap)

theorem InSlot.limit {p : Pins} (f : InSlot C a j g x y) (room : C.Room R a r l)
    (rd : p.read s R g) : GridMul.Below g x y C.q C.scratch R :=
  ⟨rd.2.1.2.2,rd.2.2.2.2,f.below room⟩

theorem InSlot.locality (f : InSlot C a j g x y) (room : C.Room R a r l)
    (ch : Changed C s v g x y) : Local C s v (a+3) := by
  have := room.ten
  have := room.fixed.step
  exact ch.keep (by omega) f.low_base (fun i k => (f.below room i k).trans room.space)

theorem InSlot.preserve {M : Matrix (Fin x) (Fin y) ℤ}
    (f : InSlot C a i g x y) (f' : InSlot C a j h z w)
    (room : C.Room R a r l) (ne : i≠j) (ch : Changed C s v h z w)
    (arr : g.Holds s C.q M) : g.Holds v C.q M :=
  ch.holds arr (f.below room) (f.disjoint f' ne)

theorem Arena.Room.row (room : C.Room R a r l) (j : ℕ) (hj : j≤8) (hx : x≤l) (hy : y≤l) :
    InSlot C a j (C.grid a j) x y := by
  have f := Arena.grid_bounds room.fixed a j (hx.trans room.dim) (hy.trans room.dim)
  exact ⟨hj,fun i k => (f i k).1,fun i k => (f i k).2,
    Grid.row_free _ _ _ (hy.trans room.dim)⟩

theorem InSlot.restrict (f : InSlot C a j g x y) {x' y' : ℕ}
    (u : Fin x' → Fin x) (v : Fin y' → Fin y)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (eq : ∀ i k, h.atCell i k = g.atCell (u i) (v k)) : InSlot C a j h x' y' := by
  refine ⟨f.index,fun i k => (f.low _ _).trans_eq (eq i k).symm,?_,?_⟩
  · intro i k
    rw [eq]
    exact f.high _ _
  · intro i k i' k' ne
    change Apart (h.atCell i k) C.q (h.atCell i' k') C.q
    rw [eq,eq]
    apply f.free
    intro he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    exact ne (Prod.ext (hu e₁) (hv e₂))

def fst (l : ℕ) (i : Fin (l/2)) : Fin l := (Schur.splitIndex l).symm (.inl i)

def snd (l : ℕ) (j : Fin (l-l/2)) : Fin l := (Schur.splitIndex l).symm (.inr j)

theorem fst_inj (l : ℕ) : Function.Injective (fst l) :=
  (Schur.splitIndex l).symm.injective.comp Sum.inl_injective

theorem snd_inj (l : ℕ) : Function.Injective (snd l) :=
  (Schur.splitIndex l).symm.injective.comp Sum.inr_injective

theorem tl_offset (g : Grid) (l : ℕ) (i k : Fin (l/2)) :
    g.atCell i k=g.atCell (fst l i) (fst l k) := by
  simp only [Grid.atCell,fst,Grid.left_index]

theorem tr_offset (g : Grid) (l : ℕ) (i : Fin (l/2)) (k : Fin (l-l/2)) :
    (g.right (l/2)).atCell i k=g.atCell (fst l i) (snd l k) := by
  simp only [Grid.atCell,Grid.right,fst,snd,Grid.left_index,Grid.right_index,add_mul];omega

theorem bl_offset (g : Grid) (l : ℕ) (i : Fin (l-l/2)) (k : Fin (l/2)) :
    (g.bottom (l/2)).atCell i k=g.atCell (snd l i) (fst l k) := by
  simp only [Grid.atCell,Grid.bottom,fst,snd,Grid.left_index,Grid.right_index,add_mul];omega

theorem br_offset (g : Grid) (l : ℕ) (i k : Fin (l-l/2)) :
    (g.corner (l/2)).atCell i k=g.atCell (snd l i) (snd l k) := by
  simp only [Grid.atCell,Grid.corner,Grid.right,Grid.bottom,snd,Grid.right_index,add_mul];omega

theorem InSlot.tl (f : InSlot C a j g l l) : InSlot C a j g (l/2) (l/2) :=
  f.restrict _ _ (fst_inj l) (fst_inj l) (tl_offset _ _)

theorem InSlot.tr (f : InSlot C a j g l l) : InSlot C a j (g.right (l/2)) (l/2) (l-l/2) :=
  f.restrict _ _ (fst_inj l) (snd_inj l) (tr_offset _ _)

theorem InSlot.bl (f : InSlot C a j g l l) : InSlot C a j (g.bottom (l/2)) (l-l/2) (l/2) :=
  f.restrict _ _ (snd_inj l) (fst_inj l) (bl_offset _ _)

theorem InSlot.br (f : InSlot C a j g l l) : InSlot C a j (g.corner (l/2)) (l-l/2) (l-l/2) :=
  f.restrict _ _ (snd_inj l) (snd_inj l) (br_offset _ _)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurActions
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r i j k R t w p m : ℕ} {g h o : Grid} {s v : Data}
structure Axis (l x : ℕ) : Prop where
  pos : 0<x
  dim : x≤l

theorem first (h : 1<l) : Axis l (l/2) := ⟨by omega,by omega⟩

theorem second (h : 1<l) : Axis l (l-l/2) := ⟨by omega,by omega⟩

theorem Arena.Room.zeros (room : C.Room R a r l) (x y : ℕ) : C.zeros.Room x y C.q R := by
  intro i j
  have := room.ten
  have := room.space
  have := room.cap
  have := room.lo
  simp only [Arena.zeros,mul_zero,add_zero]
  omega

theorem Arena.Room.map_args {u : Update} (room : C.Room R a r l)
    (xok : Axis l x) (yok : Axis l y) (prec : u.valid C.q p m) (hk : m<R)
    (ga : g.Room x y C.q R) (ha : h.Room x y C.q R) (out : InSlot C a k o x y)
    (sg : g.Separate o x y C.q) (sh : h.Separate o x y C.q) :
    u.Room x y C.q p m g h o R := by
  have lim := room.ten
  have := room.fixed.step
  have := room.space
  have := room.cap
  have := Nat.mul_le_mul (xok.dim.trans room.dim) (yok.dim.trans room.dim)
  have := Nat.le_mul_of_pos_right (C.D*C.D) room.fixed.qpos
  exact ⟨xok.pos,yok.pos,prec,by omega,hk,by omega,ga,ha,out.fits room,out.free,sg,sh⟩

theorem Update_bound (C : Arena) (hx : Axis l x) (hy : Axis l y) :
    15+Update.cost x y C.q≤mapTime C l := by
  unfold Update.cost mapTime
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx.dim hy.dim)) _) _) _

theorem Arena.Room.mul_args {A B O : Pins} (room : C.Room R a r l)
    (xok : Axis l x) (yok : Axis l y) (zok : Axis l z)
    (ga : InSlot C a i g x y) (ha : InSlot C a j h y z) (out : InSlot C a k o x z)
    (ra : A.read s R g) (rb : B.read s R h) (ro : O.read s R o) :
    GridMul.Room C.S C.K (C.d l) C.m x y z g h o C.scratch R := by
  have dim := (Fast.depth_bounds C.S.hn room.pos).2.1
  exact ⟨room.ok.1,xok.pos,yok.pos,zok.pos,xok.dim.trans dim,yok.dim.trans dim,zok.dim.trans dim,
    ga.limit room ra,ha.limit room rb,out.limit room ro,out.free,room.ok.2.trans_lt room.cap⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem product (pins : MulPins) {A : Matrix (Fin x) (Fin y) ℤ}
    {B : Matrix (Fin y) (Fin z) ℤ} (room : C.Room (radix P n) a r l)
    (b : Bank C (radix P n) n a l s)
    (xok : Axis l x) (yok : Axis l y) (zok : Axis l z)
    (ga : InSlot C a i g x y) (ha : InSlot C a j h y z) (out : InSlot C a k o x z)
    (rx : Reads s (radix P n) pins.x x) (ry : Reads s (radix P n) pins.y y)
    (rz : Reads s (radix P n) pins.z z)
    (ra : pins.A.read s (radix P n) g) (rb : pins.B.read s (radix P n) h)
    (ro : pins.O.read s (radix P n) o)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) :
    ∃ v, Timed P X Y (pins.run C.S C.K) s v (mulTime C l) ∧ Changed C s v o x z ∧
      Local C s v (a+3) ∧ Bank C (radix P n) n a l v ∧ o.Holds v C.q (A*B) := by
  obtain ⟨v,ev,fv,res⟩ := MulPins.correct P X Y tape s pins b.base b.common rx ry rz ra rb ro
    (room.mul_args xok yok zok ga ha out ra rb ro) room.ok.2 arrA arrB
  have loc := out.locality room fv
  exact ⟨v,ev,fv,loc,b.next fv loc room.lo,res⟩

include tape in
theorem update (pins : MapPins) {u : Update} {A B O : Matrix (Fin x) (Fin y) ℤ}
    (room : C.Room (radix P n) a r l) (b : Bank C (radix P n) n a l s)
    (xok : Axis l x) (yok : Axis l y)
    (ga : g.Room x y C.q (radix P n)) (ha : h.Room x y C.q (radix P n))
    (out : InSlot C a k o x y) (sg : g.Separate o x y C.q) (sh : h.Separate o x y C.q)
    (prec : u.valid C.q p m)
    (rp : Reads s (radix P n) pins.p p) (rk : Reads s (radix P n) pins.k m)
    (rx : Reads s (radix P n) pins.x x) (ry : Reads s (radix P n) pins.y y)
    (ra : pins.A.read s (radix P n) g) (rb : pins.B.read s (radix P n) h)
    (ro : pins.O.read s (radix P n) o)
    (arrA : g.Holds s C.q A) (arrB : h.Holds s C.q B) (spec : u.Computes p m A B O) :
    ∃ v, Timed P X Y (pins.run u) s v (mapTime C l) ∧ Changed C s v o x y ∧
      Local C s v (a+3) ∧ Bank C (radix P n) n a l v ∧ o.Holds v C.q O := by
  obtain ⟨v,ev,fv,res⟩ := MapPins.correct P X Y tape s pins b.base rp rk rx ry ra rb ro
    (room.map_args xok yok prec rk.2.2 ga ha out sg sh) arrA arrB spec
  have loc := out.locality room fv
  exact ⟨v,ev.weaken (Update_bound C xok yok),fv,loc,b.next fv loc room.lo,res⟩

theorem carry {i : ℕ} {M : Matrix (Fin x) (Fin y) ℤ} (mem : v.mem=s.mem)
    (arr : g.Holds s i M) : g.Holds v i M :=
  fun u j h hh => (congrFun mem _).trans (arr u j h hh)

theorem rejoin {i : ℕ} {z : Data} (st : Stable s v 119) (mem : v.mem=s.mem) (f : Local C v z i) :
    Local C s z i :=
  ⟨fun _ hj => (f.stable _ hj).trans (st _ hj),fun _ hj => (f.keep.1 _ hj).trans (st _ (by omega)),
    fun _ hj => (f.keep.2 _ hj).trans (congrFun mem _)⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurDescent
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n a l r : ℕ} {M : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem cost_le (C : Arena) (l : ℕ) :
    setupTime C l+3*mulTime C l+4*mapTime C l ≤ inside C l := by
  unfold setupTime mulTime mapTime inside
  omega

include tape in
theorem left_correct (room : C.Room (radix P n) a (r+1) l) (entry : Enter C n s a l 0)
    (w : Window C.b (r+1) M) (hn : 1<l) (arr : (C.grid a 0).Holds s C.q M) :
    ∃ z, Timed P X Y (leftCmd C.S) s z (inside C l) ∧ Local C s z (a+C.step) ∧
      (C.grid a 2).Holds z C.q (Block.A M) := by
  obtain ⟨v,ev,sv,mv,b⟩ := prepare_correct P X Y tape s room entry w.1
  have original := room.row 0 (by decide) le_rfl le_rfl
  have lead := original.tl
  have out := room.row 2 (by decide) (first hn).dim (first hn).dim
  have input := (carry s mv arr).leading
  obtain ⟨z,ez,fz,_,_,res⟩ := update P X Y tape v copyLeft room b (first hn) (first hn)
    (lead.fits room) (room.zeros _ _) out (lead.disjoint out (by decide)) (out.zeros room)
    (u:=.add) ⟨room.fixed.qpos,rfl⟩ b.total b.blank b.lo b.lo (b.row 0 (by decide))
    b.zero (b.row 2 (by decide)) input (b.zeros _ _) (copy_update _ _)
  have := cost_le C l
  unfold setupTime at this
  refine ⟨z,(ev.seq ez).weaken (by omega),rejoin s sv mv ?_,res⟩
  have := room.ten
  apply fz.keep (by omega) _ (fun i j => (out.below room i j).trans room.space)
  intro i j
  have := out.low i j
  unfold Arena.slot at this
  omega

set_option maxHeartbeats 900000 in
include tape in
theorem right_correct (room : C.Room (radix P n) a (r+1) l) (entry : Enter C n s a l 1)
    (w : Window C.b (r+1) M) (hn : 1<l) (arr : (C.grid a 0).Holds s C.q M)
    (arrU : (C.grid a 3).Holds s C.q (Block.U C.b r M)) :
    ∃ z, Timed P X Y (rightCmd C.S C.K) s z (inside C l) ∧ Local C s z (a+3) ∧
      (C.grid a 2).Holds z C.q (Block.N C.b r M) ∧
      (C.grid a 3).Holds z C.q (Block.U C.b r M) ∧
      (C.grid a 4).Holds z C.q (Block.W C.b r M) := by
  obtain ⟨v,ev,sv,mv,b⟩ := prepare_correct P X Y tape s room entry w.1
  have lo := first hn
  have hi := second hn
  have I := room.row 0 (by decide) le_rfl le_rfl
  have U := room.row 3 (by decide) lo.dim lo.dim
  have T := room.row 6 (by decide) lo.dim hi.dim
  have N := room.row 2 (by decide) lo.dim hi.dim
  have D := room.row 7 (by decide) hi.dim hi.dim
  have W := room.row 4 (by decide) hi.dim hi.dim
  have m₀ := carry s mv arr
  have u₀ := carry s mv arrU
  obtain ⟨v₁,e₁,f₁,l₁,b₁,t₁⟩ := product P X Y tape v getT room b lo lo hi U I.tr T
    b.lo b.lo b.hi (b.row 3 (by decide)) b.cross (b.row 6 (by decide)) u₀ m₀.cross
  have m₁ := I.preserve T room (by decide) f₁ m₀
  have u₁ := U.preserve T room (by decide) f₁ u₀
  obtain ⟨v₂,e₂,f₂,l₂,b₂,n₂⟩ := update P X Y tape v₁ getN room b₁ lo hi
    (room.zeros _ _) (T.fits room) N (N.zeros room) (T.disjoint N (by decide))
    (u:=.sub) ⟨room.fixed.qpos,rfl⟩ b₁.total b₁.blank b₁.lo b₁.hi b₁.zero (b₁.row 6 (by decide))
    (b₁.row 2 (by decide)) (b₁.zeros _ _) t₁ (negate_update _ _)
  have m₂ := I.preserve N room (by decide) f₂ m₁
  have u₂ := U.preserve N room (by decide) f₂ u₁
  obtain ⟨v₃,e₃,f₃,l₃,b₃,d₃⟩ := product P X Y tape v₂ getD room b₂ hi lo hi I.tr.transpose N D
    b₂.hi b₂.lo b₂.hi b₂.cross.transpose (b₂.row 2 (by decide)) (b₂.row 7 (by decide))
    m₂.cross.transpose n₂
  have m₃ := I.preserve D room (by decide) f₃ m₂
  have u₃ := U.preserve D room (by decide) f₃ u₂
  have n₃ := N.preserve D room (by decide) f₃ n₂
  obtain ⟨z,e₄,f₄,l₄,_,out⟩ := update P X Y tape v₃ getW room b₃ hi hi
    (D.fits room) (I.br.fits room) W (D.disjoint W (by decide)) (I.br.disjoint W (by decide))
    (Block.update_valid w.1 room.fixed.2.2.1).1 b₃.short b₃.sh2 b₃.hi b₃.hi
    (b₃.row 7 (by decide)) b₃.trailing (b₃.row 4 (by decide)) d₃ m₃.trailing
    (Block.W_update w hn room.fixed.2.2.1)
  have := cost_le C l
  unfold setupTime at this
  exact ⟨z,(ev.seq (e₁.seq (e₂.seq (e₃.seq e₄)))).weaken (by omega),
    rejoin s sv mv (((l₁.trans l₂ le_rfl).trans l₃ le_rfl).trans l₄ le_rfl),
    N.preserve W room (by decide) f₄ n₃,U.preserve W room (by decide) f₄ u₃,out⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurQuadrants
section
namespace XYSort.RAM.FP.Stack
variable {C : Arena} {a j l : ℕ} {g : Grid}
theorem InSlot.tl_tr (f : InSlot C a j g l l) :
    Disjoint C g (l/2) (l/2) (g.right (l/2)) (l/2) (l-l/2) := by
  intro i k i' k'
  rw [tl_offset g l,tr_offset g l]
  apply f.free
  simp [fst,snd]

theorem InSlot.tl_bl (f : InSlot C a j g l l) :
    Disjoint C g (l/2) (l/2) (g.bottom (l/2)) (l-l/2) (l/2) := by
  intro i k i' k'
  rw [tl_offset g l,bl_offset g l]
  apply f.free
  simp [fst,snd]

theorem InSlot.tl_br (f : InSlot C a j g l l) :
    Disjoint C g (l/2) (l/2) (g.corner (l/2)) (l-l/2) (l-l/2) := by
  intro i k i' k'
  rw [tl_offset g l,br_offset g l]
  apply f.free
  simp [fst,snd]

theorem InSlot.tr_bl (f : InSlot C a j g l l) :
    Disjoint C (g.right (l/2)) (l/2) (l-l/2) (g.bottom (l/2)) (l-l/2) (l/2) := by
  intro i k i' k'
  rw [tr_offset g l,bl_offset g l]
  apply f.free
  simp [fst,snd]

theorem InSlot.tr_br (f : InSlot C a j g l l) :
    Disjoint C (g.right (l/2)) (l/2) (l-l/2) (g.corner (l/2)) (l-l/2) (l-l/2) := by
  intro i k i' k'
  rw [tr_offset g l,br_offset g l]
  apply f.free
  simp [fst,snd]

theorem InSlot.bl_br (f : InSlot C a j g l l) :
    Disjoint C (g.bottom (l/2)) (l-l/2) (l/2) (g.corner (l/2)) (l-l/2) (l-l/2) := by
  intro i k i' k'
  rw [bl_offset g l,br_offset g l]
  apply f.free
  simp [fst,snd]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurJoinProducts
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n a l r : ℕ} {M : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem joinProducts_correct (room : C.Room (radix P n) a (r+1) l) (entry : Enter C n s a l 2)
    (w : Window C.b (r+1) M) (hn : 1<l)
    (arrN : (C.grid a 2).Holds s C.q (Block.N C.b r M))
    (arrU : (C.grid a 3).Holds s C.q (Block.U C.b r M))
    (arrV : (C.grid a 5).Holds s C.q (Block.V C.b r M)) :
    ∃ z, Timed P X Y (joinProducts C.S C.K) s z (setupTime C l+3*mulTime C l) ∧
      Local C s z (a+3) ∧ Bank C (radix P n) n a l z ∧
      (C.grid a 3).Holds z C.q (Block.U C.b r M) ∧
      (C.grid a 5).Holds z C.q (Block.V C.b r M) ∧
      (C.grid a 6).Holds z C.q (Block.F C.b r M) ∧
      (C.grid a 7).Holds z C.q (Block.G C.b r M) ∧
      (C.grid a 8).Holds z C.q (Block.H C.b r M) := by
  obtain ⟨v,ev,sv,mv,b⟩ := prepare_correct P X Y tape s room entry w.1
  have lo := first hn
  have hi := second hn
  have N := room.row 2 (by decide) lo.dim hi.dim
  have U := room.row 3 (by decide) lo.dim lo.dim
  have V := room.row 5 (by decide) hi.dim hi.dim
  have F := room.row 6 (by decide) lo.dim hi.dim
  have G := room.row 7 (by decide) hi.dim lo.dim
  have H := room.row 8 (by decide) lo.dim lo.dim
  have n₀ := carry s mv arrN
  have u₀ := carry s mv arrU
  have v₀ := carry s mv arrV
  obtain ⟨v₁,e₁,f₁,l₁,b₁,outF⟩ := product P X Y tape v getF room b lo hi hi N V F
    b.lo b.hi b.hi (b.row 2 (by decide)) (b.row 5 (by decide)) (b.row 6 (by decide)) n₀ v₀
  have n₁ := N.preserve F room (by decide) f₁ n₀
  have u₁ := U.preserve F room (by decide) f₁ u₀
  have v₁' := V.preserve F room (by decide) f₁ v₀
  obtain ⟨v₂,e₂,f₂,l₂,b₂,outG⟩ := product P X Y tape v₁ getG room b₁ hi hi lo V N.transpose G
    b₁.hi b₁.hi b₁.lo (b₁.row 5 (by decide)) (b₁.row 2 (by decide)).transpose
    (b₁.row 7 (by decide)) v₁' n₁.transpose
  have n₂ := N.preserve G room (by decide) f₂ n₁
  have u₂ := U.preserve G room (by decide) f₂ u₁
  have v₂' := V.preserve G room (by decide) f₂ v₁'
  have f₂' := F.preserve G room (by decide) f₂ outF
  obtain ⟨z,e₃,f₃,l₃,b₃,outH⟩ := product P X Y tape v₂ getH room b₂ lo hi lo F N.transpose H
    b₂.lo b₂.hi b₂.lo (b₂.row 6 (by decide)) (b₂.row 2 (by decide)).transpose
    (b₂.row 8 (by decide)) f₂' n₂.transpose
  exact ⟨z,(ev.seq (e₁.seq (e₂.seq e₃))).weaken (by unfold setupTime;omega),
    rejoin s sv mv ((l₁.trans l₂ le_rfl).trans l₃ le_rfl),b₃,
    U.preserve H room (by decide) f₃ u₂,V.preserve H room (by decide) f₃ v₂',
    F.preserve H room (by decide) f₃ f₂',G.preserve H room (by decide) f₃ outG,outH⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurJoin
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n a l r : ℕ} {M : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 900000 in
include tape in
theorem joinUpdates_correct (room : C.Room (radix P n) a (r+1) l)
    (w : Window C.b (r+1) M) (hn : 1<l) (b : Bank C (radix P n) n a l s)
    (u₀ : (C.grid a 3).Holds s C.q (Block.U C.b r M))
    (v₀ : (C.grid a 5).Holds s C.q (Block.V C.b r M))
    (f₀ : (C.grid a 6).Holds s C.q (Block.F C.b r M))
    (g₀ : (C.grid a 7).Holds s C.q (Block.G C.b r M))
    (h₀ : (C.grid a 8).Holds s C.q (Block.H C.b r M)) :
    ∃ z, Timed P X Y joinUpdates s z (4*mapTime C l) ∧ Local C s z (a+3) ∧
      (C.grid a 1).Holds z C.q (recurseZ C.b (r+1) l M) := by
  have lo := first hn
  have hi := second hn
  have O := room.row 1 (by decide) le_rfl le_rfl
  have U := room.row 3 (by decide) lo.dim lo.dim
  have V := room.row 5 (by decide) hi.dim hi.dim
  have F := room.row 6 (by decide) lo.dim hi.dim
  have G := room.row 7 (by decide) hi.dim lo.dim
  have H := room.row 8 (by decide) lo.dim lo.dim
  have wide := room.fixed.2.2.1
  obtain ⟨two,four⟩ := Block.update_valid w.1 wide
  obtain ⟨s₁,e₁,f₁,l₁,b₁,tl⟩ := update P X Y tape s getTL room b lo lo
    (H.fits room) (U.fits room) O.tl (H.disjoint O.tl (by decide)) (U.disjoint O.tl (by decide))
    four b.narrow b.sh4 b.lo b.lo (b.row 8 (by decide)) (b.row 3 (by decide))
    (b.row 1 (by decide)) h₀ u₀ (Block.TL_update w hn wide)
  have f₁' := F.preserve O.tl room (by decide) f₁ f₀
  have g₁ := G.preserve O.tl room (by decide) f₁ g₀
  have v₁ := V.preserve O.tl room (by decide) f₁ v₀
  obtain ⟨s₂,e₂,f₂,l₂,b₂,tr⟩ := update P X Y tape s₁ getTR room b₁ lo hi
    (F.fits room) (room.zeros _ _) O.tr (F.disjoint O.tr (by decide)) (O.tr.zeros room)
    two b₁.short b₁.sh2 b₁.lo b₁.hi (b₁.row 6 (by decide)) b₁.zero b₁.tr
    f₁' (b₁.zeros _ _) (Block.TR_update w hn wide)
  have tl₂ := f₂.holds tl (O.tl.below room) O.tl_tr
  have g₂ := G.preserve O.tr room (by decide) f₂ g₁
  have v₂ := V.preserve O.tr room (by decide) f₂ v₁
  obtain ⟨s₃,e₃,f₃,l₃,b₃,bl⟩ := update P X Y tape s₂ getBL room b₂ hi lo
    (G.fits room) (room.zeros _ _) O.bl (G.disjoint O.bl (by decide)) (O.bl.zeros room)
    two b₂.short b₂.sh2 b₂.hi b₂.lo (b₂.row 7 (by decide)) b₂.zero b₂.bl
    g₂ (b₂.zeros _ _) (Block.BL_update w hn wide)
  have tl₃ := f₃.holds tl₂ (O.tl.below room) O.tl_bl
  have tr₃ := f₃.holds tr (O.tr.below room) O.tr_bl
  have v₃ := V.preserve O.bl room (by decide) f₃ v₂
  obtain ⟨z,e₄,f₄,l₄,_,br⟩ := update P X Y tape s₃ getBR room b₃ hi hi
    (V.fits room) (room.zeros _ _) O.br (V.disjoint O.br (by decide)) (O.br.zeros room)
    (u:=.add) ⟨room.fixed.qpos,rfl⟩ b₃.total b₃.blank b₃.hi b₃.hi
    (b₃.row 5 (by decide)) b₃.zero b₃.br v₃ (b₃.zeros _ _) (Block.BR_update _)
  refine ⟨z,(e₁.seq (e₂.seq (e₃.seq e₄))).weaken (by omega),
    ((l₁.trans l₂ le_rfl).trans l₃ le_rfl).trans l₄ le_rfl,?_⟩
  rw [Block.assemble hn]
  exact Grid.holds_join (f₄.holds tl₃ (O.tl.below room) O.tl_br)
    (f₄.holds tr₃ (O.tr.below room) O.tr_br) (f₄.holds bl (O.bl.below room) O.bl_br) br

include tape in
theorem combine_correct (room : C.Room (radix P n) a (r+1) l) (entry : Enter C n s a l 2)
    (w : Window C.b (r+1) M) (hn : 1<l)
    (arrN : (C.grid a 2).Holds s C.q (Block.N C.b r M))
    (arrU : (C.grid a 3).Holds s C.q (Block.U C.b r M))
    (arrV : (C.grid a 5).Holds s C.q (Block.V C.b r M)) :
    ∃ z, Timed P X Y (combineCmd C.S C.K) s z (inside C l) ∧ Local C s z (a+3) ∧
      (C.grid a 1).Holds z C.q (recurseZ C.b (r+1) l M) := by
  obtain ⟨v,ev,lv,bv,u,v',f,g,h⟩ := joinProducts_correct P X Y tape s room entry w hn arrN arrU arrV
  obtain ⟨z,ez,lz,out⟩ := joinUpdates_correct P X Y tape v room w hn bv u v' f g h
  exact ⟨z,(ev.seq ez).weaken (cost_le C l),lv.trans lz le_rfl,out⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurScalarMachine
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
def divider (C : Arena) (a : ℕ) : DV.Layout :=
  let e := a+C.step+2
  let u := e+8*C.q
  ⟨C.K,C.m,u,u+3*C.B,e-C.q,a+3,e⟩

variable {a R r n : ℕ} {C : Arena} {M : SquareZ 1}
theorem divider_fits (room : C.Room R a r 1) :
    let L := divider C a
    DV.Fits L R ∧ L.c+L.p≤L.b ∧ L.stop≤C.limit := by
  have f := room.ok.1
  have hn := Nat.pow_pos (n:=C.d 1) (show 0<C.S.n by have := C.S.hn;omega)
  have hd := Nat.pow_pos (n:=C.d 1) C.S.hd
  have hr := (Nat.mul_le_mul
    (Nat.le_mul_of_pos_left (scale C.K^C.m) hd)
    (Nat.le_mul_of_pos_left (((2*C.K)^C.m)^2) hn)).trans_lt f.room
  have step := room.fixed.step
  have := room.ten
  have := room.space
  have := room.cap
  refine ⟨⟨f.hk,f.hm,f.size,hr,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    dsimp only [divider,DV.Layout.stop,DV.Layout.p] <;>
    unfold Arena.B Arena.q at * <;> omega

theorem scalar_det (K : ℕ) : ClockDeterministic (scalar K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,DV.leaf_det K⟩

private theorem subtract_xySchurScalarMachine {x y R : ℕ} (h : y≤x) (cap : x<R) :
    (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 900000 in
include tape in
theorem scalar_prepare (room : C.Room (radix P n) a r 1) (entry : Enter C n s a 1 0) :
    ∃ v, Timed P X Y (straight scalarOps) s v 13 ∧ Stable s v 64 ∧ v.mem=s.mem ∧
      DV.Input (divider C a) n v ∧ v.reg 64=C.b := by
  let v := calculate P X Y tape s scalarOps
  have ev : Exec P X Y tape (straight scalarOps) s 13 v := straight_exec P X Y _ _ _
  have sv : Stable s v 64 := by
    intro i hi
    simp only [v,scalarOps,calculate,Prim.eval,Data.write,
      if_neg (show i≠2 by omega),if_neg (show i≠3 by omega),
      if_neg (show i≠48 by omega),if_neg (show i≠49 by omega),if_neg (show i≠50 by omega),
      if_neg (show i≠51 by omega),if_neg (show i≠52 by omega),if_neg (show i≠53 by omega),
      if_neg (show i≠54 by omega),if_neg (show i≠64 by omega)]
  have step := room.fixed.step
  have := room.fixed.qpos
  have := room.ten
  have := room.space
  have := room.cap
  have := room.fixed.2.2.1
  have hm : C.m≤C.q := (Nat.lt_two_pow_self (n:=C.m)).le.trans
    (Nat.pow_le_pow_left room.fixed.1 C.m)
  have ha : s.reg 121=a := entry.cur.2.1
  have f := entry.ready
  have fit : a+C.step+2<radix P n := by omega
  refine ⟨v,timed_of (by rfl) ev le_rfl,sv,rfl,⟨FM.base_keep f.base sv,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp (config := {decide := true}) only [v,scalarOps,calculate,Prim.eval,Data.write,Op.eval,
      divider,if_false,if_true,ha,f.two,f.precision,f.exp,f.bits,f.delta,f.power,
      f.base.2.2,add_zero,Nat.mod_eq_of_lt (show 3<radix P n by omega),
      Nat.mod_eq_of_lt (show 8<radix P n by omega),Nat.mod_eq_of_lt (show a+3<radix P n by omega),
      Nat.mod_eq_of_lt (show a+C.step<radix P n by omega),
      Nat.mod_eq_of_lt (show a+C.step+2<radix P n by omega),
      Nat.mod_eq_of_lt (show 8*C.q<radix P n by omega),
      Nat.mod_eq_of_lt (show a+C.step+2+8*C.q<radix P n by omega),
      Nat.mod_eq_of_lt (show 3*C.B<radix P n by omega),
      Nat.mod_eq_of_lt (show a+C.step+2+8*C.q+3*C.B<radix P n by omega),
      Nat.mod_eq_of_lt (show C.m<radix P n by omega),
      Nat.mod_eq_of_lt (show C.q<radix P n by omega),
      Nat.mod_eq_of_lt (show C.b<radix P n by omega),DV.Layout.p,
      subtract_xySchurScalarMachine (by omega : C.q≤a+C.step+2) fit] <;> rfl

include tape in
theorem scalar_correct (room : C.Room (radix P n) a r 1) (entry : Enter C n s a 1 0)
    (w : Window C.b r M) (arr : (C.grid a 0).Holds s C.q M) :
    ∃ z, Timed P X Y (scalar C.K) s z (leafTime C) ∧ Local C s z (a+3) ∧
      (C.grid a 1).Holds z C.q (recurseZ C.b r 1 M) := by
  obtain ⟨f,sep,lim⟩ := divider_fits room
  obtain ⟨v,ev,sv,mv,h,hb⟩ := scalar_prepare P X Y tape s room entry
  have y : Code v C.q (a+3) (M 0 0) := by
    have e := arr 0 0
    simp [Arena.grid,Grid.row,Arena.slot] at e
    intro i hi
    rw [mv]
    exact e i hi
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := FP.leaf_correct P X Y tape v f h hb sep w room.fixed.2.2.1 y
  have st : Stable s z 119 := fun i hi => (sz i (by omega)).trans (sv i (by omega))
  have time := ev.seq (timed_of (DV.leaf_det _) ez ht)
  refine ⟨z,time.weaken (by dsimp only [leafTime,divider];omega),
    ⟨st,fun i hi => st i (by omega),?_⟩,?_⟩
  · intro i hi
    have lo : a+3≤(divider C a).b := le_trans (Nat.le_add_right _ _) sep
    exact (fz i (by omega)).trans (congrFun mv _)
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    simpa [Arena.grid,Grid.row,Arena.slot,divider,DV.Layout.p,Arena.q,
      show a+C.step+2+1=a+C.step+3 by omega] using out

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurTraverseProof
section
namespace XYSort.RAM.FP.Stack
variable {n r l t a : ℕ} {s z : Data} {C : Arena} {O : Ops}
  {P : Program} {X Y : Fin n → ℝ} {B : Link} {M : SquareZ l}
def Returns (O : Ops) (C : Arena) (P : Program) {n : ℕ} (X Y : Fin n → ℝ)
    (s : Data) (a : ℕ) (r : ℕ) {l : ℕ} (M : SquareZ l) (B : Link) : Prop :=
  ∃ z, Advance P X Y O.machine.loop s z (treeTime C r l) ∧ C.Keep s z (a+3) ∧
    Enter C n z B.base B.order B.tag ∧ (C.grid a 1).Holds z C.q (recurseZ C.b r l M)

theorem Correct.scalar_run (h : Correct O C P X Y) (τ : ℕ → Fin (radix P n))
    {M : SquareZ 1} (room : C.Room (radix P n) a r 1)
    (entry : Enter C n s a 1 0) (saved : Saved s a B) (fit : B.fits (radix P n))
    (w : Window C.b r M) (arr : (C.grid a 0).Holds s C.q M) :
    Returns O C P X Y s a r M B := by
  obtain ⟨v,ev,fv,out⟩ := h.scalar room entry w arr
  have lo := room.lo
  have ent := entry.move fv (by omega)
  obtain ⟨z,ez,fz,mz,rz⟩ := return_ready τ room ent (fv.keep.saved le_rfl saved) fit
  have step := O.machine.leaf_step (entry.ready.at entry.cur rfl) entry.cur.2.2 (ev.seq ez)
  refine ⟨z,Advance.weaken step ?_,fv.keep.trans fz le_rfl,rz,?_⟩
  · cases r <;> simp [treeTime,leafTime]
  · intro i j u hu
    rw [mz]
    exact out i j u hu

set_option maxHeartbeats 1200000 in
theorem Correct.traverse (h : Correct O C P X Y) (τ : ℕ → Fin (radix P n))
    (room : C.Room (radix P n) a r l)
    (entry : Enter C n s a l 0) (saved : Saved s a B) (fit : B.fits (radix P n))
    (w : Window C.b r M) (arr : (C.grid a 0).Holds s C.q M) :
    Returns O C P X Y s a r M B := by
  induction r generalizing l a s B with
  | zero =>
    have hl : l=1 := Nat.le_antisymm w.2.2.1 room.pos
    subst l
    exact h.scalar_run τ room entry saved fit w arr
  | succ r ih =>
    have hl := room.pos
    by_cases leaf : l≤1
    · have one : l=1 := by omega
      subst l
      exact h.scalar_run τ room entry saved fit w arr
    have hn : 1<l := by omega
    have step := room.fixed.step
    have dim := room.dim
    have lo := room.lo
    obtain ⟨left,right⟩ := w.children hn
    obtain ⟨u,eu,fu,ua⟩ := h.left room entry w hn arr
    have ent := entry.move fu (by omega)
    obtain ⟨v,ev,fv,sv,bv,rv,va⟩ := descend_ready τ false room ent ua
    have e₁ := O.machine.push_step (entry.ready.at entry.cur rfl)
      (show 1<s.reg 122 from entry.cur.2.2.trans_gt hn) (eu.seq ev)
    obtain ⟨u',eu',fu',ru',outU⟩ := ih (room.child hn false) rv sv bv left va
    have le₁ : a+C.step≤C.slot a (offset false) := by simp [Arena.slot,offset];omega
    have k₁ := (fu.keep.trans fv le₁).trans fu' (by omega)
    have m₁ := k₁.holds room.fixed dim dim (j:=0) (by simp [Arena.slot]) arr
    rw [Arena.grid_push] at outU
    change (C.grid a 3).Holds u' C.q (Block.U C.b r M) at outU
    change Enter C n u' a l 1 at ru'
    obtain ⟨w₁,ew₁,fw₁,wn,wu,ww⟩ := h.right room ru' w hn m₁ outU
    have ent₁ := ru'.move fw₁ (by omega)
    obtain ⟨w₂,ew₂,fw₂,sw₂,bw₂,rw₂,wa⟩ := descend_ready τ true room ent₁ ww
    have e₂ := O.machine.right_step (ru'.ready.at ru'.cur rfl) (ew₁.seq ew₂)
    obtain ⟨w',ew',fw',rw',outV⟩ := ih (room.child hn true) rw₂ sw₂ bw₂ right wa
    have le₂ : a+3≤C.slot a (offset true) := by simp [Arena.slot,offset];omega
    have k₂ := fw₂.trans fw' (by omega)
    have n₂ := k₂.holds room.fixed (by omega : l/2≤C.D) (by omega : l-l/2≤C.D)
      (b:=a) (j:=2) (by simp [Arena.slot,offset];omega) wn
    have u₂ := k₂.holds room.fixed (by omega : l/2≤C.D) (by omega : l/2≤C.D)
      (b:=a) (j:=3) (by simp [Arena.slot,offset];omega) wu
    rw [Arena.grid_push] at outV
    change (C.grid a 5).Holds w' C.q (Block.V C.b r M) at outV
    change Enter C n w' a l 2 at rw'
    obtain ⟨d,ed,fd,dq⟩ := h.combine room rw' w hn n₂ u₂ outV
    have ent₂ := rw'.move fd (by omega)
    have k₀ : C.Keep s u' (a+3) := ⟨k₁.1,fun _ _ => k₁.2 _ (by omega)⟩
    have kd := ((k₀.trans fw₁.keep le_rfl).trans k₂ le₂).trans fd.keep le_rfl
    obtain ⟨z,ez,fz,mz,rz⟩ := return_ready τ room ent₂ (kd.saved le_rfl saved) fit
    have e₃ := O.machine.join_step (rw'.ready.at rw'.cur rfl) (ed.seq ez)
    have all := Advance.trans (Advance.trans (Advance.trans (Advance.trans e₁ eu') e₂) ew') e₃
    refine ⟨z,Advance.weaken all ?_,kd.trans fz le_rfl,rz,?_⟩
    · rw [treeTime,if_neg leaf]
      simp only [order,Bool.false_eq_true,if_false,if_true]
      omega
    · intro i j u hu
      rw [mz]
      exact dq i j u hu

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRAM
section
namespace XYSort.RAM.FP.Stack
open MS
private theorem det_seq {c d : Cmd} (hc : ClockDeterministic c) (hd : ClockDeterministic d) :
    ClockDeterministic (.seq c d) := Bool.and_eq_true_iff.mpr ⟨hc,hd⟩

theorem inverse_det (S : Fast.Scheme) (K : ℕ) : ClockDeterministic (inverse S K) := by
  have a : ClockDeterministic (rightCmd S K) :=
    det_seq (prepare_det _) (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
      (det_seq (by rfl) (det_seq (det_seq (by rfl) (GridMul.mul_det S K)) (by rfl))))
  have b : ClockDeterministic (combineCmd S K) :=
    det_seq (det_seq (prepare_det _) (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
      (det_seq (det_seq (by rfl) (GridMul.mul_det S K))
        (det_seq (by rfl) (GridMul.mul_det S K))))) (by rfl)
  exact det_seq (by rfl) ((body S K).machine.det (det_seq (scalar_det _) pop_det)
    (by rfl) (det_seq a (descend_det _)) (det_seq b pop_det))

variable {n a r l : ℕ} {C : Arena} {M : SquareZ l}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem body_correct (C : Arena) : Correct (body C.S C.K) C P X Y :=
  ⟨fun {_ _ _ _} => scalar_correct P X Y tape _,
   fun {_ _ _ _ _} => left_correct P X Y tape _,
   fun {_ _ _ _ _} => right_correct P X Y tape _,
   fun {_ _ _ _ _} => combine_correct P X Y tape _⟩

include tape in
theorem root_correct (room : C.Room (radix P n) a r l) (ent : Enter C n s a l 0)
    (arr : (C.grid a 0).Holds s C.q M) :
    ∃ z, Timed P X Y root s z 7 ∧ C.Keep s z a ∧ Enter C n z a l 0 ∧
      Saved z a ⟨3,a,l⟩ ∧ Link.fits ⟨3,a,l⟩ (radix P n) ∧ (C.grid a 0).Holds z C.q M := by
  have := room.ten
  have := room.fixed.step
  have := room.space
  have := room.cap
  have lim : a+2<radix P n := by omega
  have big := room.sizes.2.2.2.2.2.2.2
  have len := room.sizes.2.2.2.2.2.2.1
  let u := s.write (radix P n) 2 (s.reg 121+s.reg 9)
  have eu : Timed P X Y (.bin 2 .add 121 9) s u 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have su : Stable s u 2 := fun i hi => if_neg (by omega)
  have u2 : u.reg 2=a := by
    have ha : s.reg 121=a := ent.cur.2.1
    simp [u,Data.write,ha,ent.ready.base.2.2,Nat.mod_eq_of_lt (show a<radix P n by omega)]
  obtain ⟨z,ez,sz,_,fz,link⟩ := save_correct P X Y tape u (a:=a) (l:=l)
    (FM.base_keep ent.ready.base su) ent.cur.2.1 ent.cur.2.2 u2 lim
    (show 3<radix P n by omega)
  have fr : Frame s z a 3 := fz
  have st : Stable s z 119 := fun i hi => (sz i (by omega)).trans (su i (by omega))
  have keep : C.Keep s z a := ⟨fun i hi => st i (by omega),fun i hi => fr _ (by omega)⟩
  refine ⟨z,eu.seq ez,keep,ent.move ⟨st,keep⟩ room.lo,link,⟨show 3<radix P n by omega,show a<radix P n by omega,len⟩,?_⟩
  intro i j t ht
  have bound := (Arena.grid_bounds room.fixed a 0 room.dim room.dim i j).1
  simp only [Arena.slot,zero_mul,add_zero] at bound
  exact (fr ((C.grid a 0).atCell i j+t) (by omega)).trans (arr i j t ht)

theorem inverse_correct (room : C.Room (radix P n) a r l) (ent : Enter C n s a l 0)
    (w : Window C.b r M) (arr : (C.grid a 0).Holds s C.q M) :
    ∃ t≤runtime C r l, ∃ z, Exec P X Y tape (inverse C.S C.K) s t z ∧
      C.Keep s z a ∧ Enter C n z a l 3 ∧ (C.grid a 1).Holds z C.q (recurseZ C.b r l M) := by
  obtain ⟨v,ev,fv,entry,saved,fit,av⟩ := root_correct P X Y tape s room ent arr
  obtain ⟨z,ez,fz,out,q⟩ := (body_correct P X Y tape C).traverse tape room entry saved fit w av
  have done := (body C.S C.K).machine.halt (P:=P) (X:=X) (Y:=Y) (out.ready.at out.cur rfl)
  obtain ⟨t,ht,run⟩ := ev.seq (ez _ _ done)
  exact ⟨t,ht,z,run tape,fv.trans fz (by omega),out,q⟩

end XYSort.RAM.FP.Stack
end

-- Solutions.WLSInvert
section
namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
variable {C : Arena} {n a l j : ℕ} {A : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem call_correct (b : Board C (radix P n) n a l s) :
    ∃ z, Timed P X Y call s z 2 ∧ Stable s z 121 ∧ z.mem=s.mem ∧
      Enter C n z (C.slot a 7) l 0 := by
  let v := s.write (radix P n) 2 3
  let z := v.write (radix P n) 121 (v.reg 117+radix P n-v.reg 2)
  have ev : Timed P X Y (.const 2 3) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed P X Y (.bin 121 .sub 117 2) v z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have st : Stable s z 121 := by
    intro i hi
    simp only [z,v,Data.write,if_neg (show i≠121 by omega),if_neg (show i≠2 by omega)]
  have val : s.reg 117=C.slot a 7+3 := (b.bank.ptr 7 (by decide)).2.1
  have cap := b.room.gridPtr 7 (by decide)
  have cur : z.reg 121=C.slot a 7 := by
    simp (config := {decide := true}) only [z,v,Data.write,if_true,if_false,val,
      Nat.mod_eq_of_lt (show 3<radix P n by omega),
      show C.slot a 7+3+radix P n-3=C.slot a 7+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show C.slot a 7<radix P n by omega)]
  exact ⟨z,ev.seq ez,st,rfl,⟨b.entry.ready.keep (fun _ _ => st _ (by omega))
    (fun _ _ => rfl),b.entry.cur.1,cur,b.entry.cur.2.2⟩⟩

theorem resume_correct (e : Enter C n s (C.slot a 7) l 3)
    (r : s.reg 132=a) (fit : a<radix P n) :
    ∃ z, Timed P X Y resume s z 2 ∧ Stable s z 121 ∧ z.mem=s.mem ∧ Enter C n z a l 0 := by
  let v := s.write (radix P n) 120 0
  let z := v.write (radix P n) 121 (v.reg 132+v.reg 9)
  have ev : Timed P X Y (.const 120 0) s v 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed P X Y (.bin 121 .add 132 9) v z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have st : Stable s z 121 := by
    intro i hi
    simp only [z,v,Data.write,if_neg (show i≠121 by omega),if_neg (show i≠120 by omega)]
  have cur : z.reg 121=a := by
    simp [z,v,Data.write,r,e.ready.base.2.2,Nat.mod_eq_of_lt fit]
  exact ⟨z,ev.seq ez,st,rfl,⟨e.ready.keep (fun _ _ => st _ (by omega)) (fun _ _ => rfl),
    Nat.zero_mod _,cur,e.cur.2.2⟩⟩



end
end XYSort.RAM.FP.WLS
end

section
open XYSort XYSort.RAM XYSort.RAM.FP XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
variable {C : Arena} {n a l j : ℕ} {A : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem solution (b : Board C (radix P n) n a l s)
    (w : Window C.b (Schur.depth l) A) (arr : Holds C a 7 s A) :
    ∃ z, Timed P X Y (invert C.S C.K) s z (invertTime C l) ∧
      C.Keep s z (C.slot a 7) ∧ Board C (radix P n) n a l z ∧
      Holds C a 8 z (recurseZ C.b (Schur.depth l) l A) := by
  have room := b.room
  have lo := room.lo
  have ten := room.ten
  have cap := room.cap
  have space := room.space
  have sub : C.Room (radix P n) (C.slot a 7) (Schur.depth l) l := by
    refine ⟨room.fixed,room.pos,room.dim,?_,?_⟩
    · unfold Arena.slot;omega
    · have hi := room.hi
      unfold Arena.slot at hi ⊢
      rw [Nat.add_mul,Nat.mul_add,Nat.add_mul] at hi
      rw [Nat.add_mul]
      omega
  obtain ⟨u,eu,su,mu,entry⟩ := call_correct P X Y s b
  have input : Holds C (C.slot a 7) 0 u A := by
    unfold Holds
    rw [Arena.grid_push,add_zero]
    exact Stack.carry s mu arr
  obtain ⟨t,ht,v,ev,kv,ret,out⟩ := inverse_correct P X Y tape u sub entry w input
  have run := timed_of (inverse_det _ _) ev ht
  have rv : v.reg 132=a := (kv.1 _ (by decide)).trans ((su _ (by decide)).trans b.pos)
  obtain ⟨y,ey,sy,my,entry'⟩ := resume_correct P X Y v ret rv (by omega)
  obtain ⟨z,ez,sz,mz,bank⟩ := prepare_correct P X Y tape y room entry' w.1
  have keep : C.Keep s z (C.slot a 7) :=
    ⟨fun i hi => (sz _ (by omega)).trans ((sy _ (by omega)).trans
      ((kv.1 i hi).trans (su _ (by omega)))),
     fun i hi => (congrFun (mz.trans my) _).trans ((kv.2 i hi).trans (congrFun mu _))⟩
  rw [Arena.grid_push] at out
  exact ⟨z,(eu.seq (run.seq (ey.seq ez))).weaken (by unfold invertTime setupTime;omega),keep,
    ⟨room,entry'.regs sz mz,bank,(keep.1 _ (by decide)).trans b.pos⟩,Stack.carry v (mz.trans my) out⟩
end
end
