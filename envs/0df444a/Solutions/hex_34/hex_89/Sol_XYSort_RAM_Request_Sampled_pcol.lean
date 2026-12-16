-- Prove2me | solution 1 for XYSort.RAM.Request.Sampled.pcol
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:56:05.355717+00:00
-- url     : https://prove2.me/submissions/f38195dc-6502-4f25-a661-745cee0b04b0

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_2c.hex_fe.Thm_XYSort_RAM_FP_GridMul_mul_correct

-- Solutions.PivotGram
section
namespace XYSort.PivotBasis
open Finset
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {m q n : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
theorem euclid_inner (x y : Fin q → ℚ) :
    ⟪euclid q x, euclid q y⟫ = ((∑ i, x i * y i : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,euclid,mul_comm]

/-- Rational dual vectors provided by the pivot system also separate
the real rows, hence linear independence survives the field extension. -/
theorem real_independent (h : PivotBasis g good P α) :
    LinearIndependent ℝ (fun i : P => euclid q (g i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨u,hu⟩ := h.realize (fun i => if i = j.val then 1 else 0)
  have dual (i : P) : ⟪euclid q (g i), euclid q u⟫ = if i = j then 1 else 0 := by
    rw [euclid_inner,hu i i.property]
    by_cases he : i = j <;> simp [he]
  have h0 := congrArg (fun x => ⟪x, euclid q u⟫) hc
  simpa [sum_inner,real_inner_smul_left,dual,mul_ite] using h0

theorem euclid_integral {x y : Fin q → ℚ} {z w : Fin q → ℤ}
    (hx : ∀ i, x i = (z i : ℚ)) (hy : ∀ i, y i = (w i : ℚ)) :
    ∃ t : ℤ, ⟪euclid q x, euclid q y⟫ = (t : ℝ) := by
  refine ⟨∑ i, z i * w i, ?_⟩
  rw [euclid_inner]
  simp [hx,hy]

theorem euclid_norm {x : Fin q → ℚ} {z : Fin q → ℤ} (hx : ∀ i, x i = (z i : ℚ)) :
    ‖euclid q x‖ ≤ (Forest.mass z : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)).trans ?_
  have eq : (∑ i, ‖(euclid q x).ofLp i‖) = (Forest.mass z : ℝ) := by
    unfold Forest.mass
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    change ‖(x i : ℝ)‖ = ((z i).natAbs : ℝ)
    rw [hx,Real.norm_eq_abs,Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [eq]

/-- The full-dimensional Euclidean rows satisfy all three hypotheses
of the Gram determinant and weight argument in Section 5.3. -/
theorem euclid_data (h : PivotBasis g good P α) (hn : 0 < n)
    (hg : ∀ t ∈ good, ∃ z : Fin q → ℤ, (∀ i, g t i = (z i : ℚ)) ∧ Forest.mass z ≤ n^4) :
    (∀ i ∈ good, ‖euclid q (g i)‖ ≤ (n:ℝ)^5) ∧
    LinearIndependent ℝ (fun j : P => euclid q (g j)) ∧
    (∀ i j : P, ∃ z : ℤ, ⟪euclid q (g i), euclid q (g j)⟫ = (z:ℝ)) := by
  let f := fun i : P => euclid q (g i)
  have hint (i j : P) : ∃ t : ℤ, ⟪f i,f j⟫ = (t : ℝ) := by
    obtain ⟨z,hz,_⟩ := hg _ (h.subset i.property)
    obtain ⟨w,hw,_⟩ := hg _ (h.subset j.property)
    exact euclid_integral hz hw
  have hnorm (i : Fin m) (hi : i ∈ good) : ‖euclid q (g i)‖ ≤ (n:ℝ)^5 := by
    obtain ⟨z,hz,hm⟩ := hg i hi
    refine (euclid_norm hz).trans ?_
    exact_mod_cast hm.trans (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5))
  exact ⟨hnorm,h.real_independent,hint⟩

end XYSort.PivotBasis
end

-- Solutions.GramWeights
section
namespace XYSort
open Finset Matrix InnerProductSpace
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x ", " y "⟫" => inner ℝ x y
private theorem gs_diag (f : ι → E) (i : ι) :
    ⟪gramSchmidt ℝ f i, f i⟫ = ‖gramSchmidt ℝ f i‖^2 := by
  rw [gramSchmidt_def'' ℝ f i,inner_add_right,real_inner_self_eq_norm_sq,inner_sum]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro j hj
  rw [inner_smul_right,gramSchmidt_orthogonal ℝ f (mem_Iio.mp hj).ne',mul_zero]

/-- Factor the Gram matrix into a unit lower triangular matrix and an
upper triangular matrix whose diagonal consists of squared residual norms. -/
theorem gram_det_product (f : ι → E) :
    (gram ℝ f).det = (∏ i, ‖gramSchmidt ℝ f i‖)^2 := by
  let G := gramSchmidt ℝ f
  let B : Matrix ι ι ℝ := Matrix.of fun i j => ⟪G i, f j⟫
  let c := fun i j => ⟪G j, f i⟫ / ‖G j‖^2
  let A : Matrix ι ι ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + (if j < i then c i j else 0)
  have ha : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [A,hij.ne,hij.not_gt]
  have hb : B.IsUpperTriangular := by
    intro i j hij
    exact gramSchmidt_inv_triangular ℝ f (show j < i from hij)
  have factor : gram ℝ f = A * B := by
    ext i j
    rw [gram_apply,mul_apply]
    have eq := congrArg (fun v => ⟪v, f j⟫) (gramSchmidt_def'' ℝ f i)
    rw [inner_add_left,sum_inner] at eq
    simp_rw [real_inner_smul_left] at eq
    rw [eq]
    have flt : univ.filter (fun k => k < i) = Finset.Iio i := by ext; simp
    simp only [A,of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,if_true,← sum_filter,flt]
    rfl
  rw [factor,det_mul,det_of_isLowerTriangular A ha,det_of_isUpperTriangular hb]
  have diag : ∀ i, B i i = ‖G i‖^2 := gs_diag f
  have unit : ∀ i, A i i = 1 := by simp [A]
  simp_rw [diag,unit,prod_const_one,one_mul,prod_pow]
  rfl

theorem gs_distance (f : ι → E) (hf : LinearIndependent ℝ f) (i : ι)
    (y : E) (hy : y ∈ Submodule.span ℝ (f '' Set.Iio i)) :
    ‖gramSchmidt ℝ f i‖ ≤ ‖f i - y‖ := by
  have orth : ⟪gramSchmidt ℝ f i, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact gramSchmidt_inv_triangular ℝ f hj
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right,hx,hz,add_zero]
    | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]
  have h := real_inner_le_norm (gramSchmidt ℝ f i) (f i - y)
  rw [inner_sub_right,orth,sub_zero,gs_diag,pow_two] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (gramSchmidt_ne_zero i hf))

end XYSort
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem binReverse_step {i N : ℕ} (W : ℕ → ℕ) (hi : i < N) :
    binReverse N W i = binReverse N W (i+1) + 4 * W i - 1 := by
  unfold binReverse
  rw [show N-i = N-(i+1)+1 by omega, binScan, show N-1-(N-(i+1)) = i by omega]

/-- Track weight and number of nonzero counter states across an interval
in each direction. A nonzero output costs one subtraction. -/
private theorem scan_interval {N a b : ℕ} (W : ℕ → ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    let S := 4 * ∑ i ∈ Ico a b, W i
    binScan W a + S ≤ binScan W b + (b-a) ∧
    binReverse N W b + S ≤ binReverse N W a + (b-a) ∧
    binScan W b + (∑ i ∈ Ico a b, if 0 < binScan W (i+1) then 1 else 0) ≤
      binScan W a + S ∧
    binReverse N W a + (∑ i ∈ Ico a b, if 0 < binReverse N W i then 1 else 0) ≤
      binReverse N W b + S := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    have e := binReverse_step W hb
    simp only [sum_Ico_succ_top hi]
    have f : binScan W (i+1) = binScan W i + 4 * W i - 1 := by rw [binScan]
    split_ifs <;> exact ⟨by omega,by omega,by omega,by omega⟩

/-- At most eight cuts are forbidden per unit of pivot weight. -/
theorem forbiddenCuts_card (N : ℕ) (W : ℕ → ℕ) :
    (forbiddenCuts N W).card ≤ 8 * ∑ i ∈ range N, W i := by
  cases N with
  | zero => simp [forbiddenCuts]
  | succ n =>
    obtain ⟨_,_,h₁,h₂⟩ := scan_interval (N := n+1) W
      (show 0 ≤ n+1 by omega) le_rfl
    have hz : binReverse (n+1) W (n+1) = 0 := by simp [binReverse, binScan]
    simp only [Nat.Ico_zero_eq_range, hz, show binScan W 0 = 0 by rfl] at h₁ h₂
    rw [sum_range_succ] at h₁
    rw [sum_range_succ'] at h₂
    unfold forbiddenCuts
    rw [Nat.add_sub_cancel, card_filter]
    calc
      _ ≤ ∑ i ∈ range n, ((if 0 < binScan W (i+1) then 1 else 0) +
          (if 0 < binReverse (n+1) W (i+1) then 1 else 0)) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> omega
      _ ≤ _ := by rw [sum_add_distrib]; omega

/-- The two sets partition the interior cuts. -/
theorem cuts_cover {N c : ℕ} (W : ℕ → ℕ) (hc : c+1 < N) :
    c ∈ allowedCuts N W ∨ c ∈ forbiddenCuts N W := by
  by_cases h : c ∈ forbiddenCuts N W
  · exact Or.inr h
  exact Or.inl (mem_sdiff.mpr ⟨mem_range.mpr (by omega), h⟩)

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
/-- Every full stretch of H internal positions in a block has a position at
the selected residue. Its cut must have been forbidden. -/
theorem block_length_bound {a b H r : ℕ} {allowed forbidden : Finset ℕ}
    (hr : r < H) (all : ∀ c ∈ Ico a (b-1), c ∈ allowed ∨ c ∈ forbidden)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue allowed H r) :
    b - a ≤ ((forbidden ∩ Ico a (b-1)).card + 1) * H := by
  have hH : 0 < H := by omega
  let δ := (H - a % H + r) % H
  have hδ : δ < H := Nat.mod_lt _ hH
  have hmod : (a + δ) % H = r := by
    unfold δ
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,← Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mod_lt a hH).le,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  let m := (b-1-a)/H
  have count : m ≤ (forbidden ∩ Ico a (b-1)).card := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => a + δ + i * H)
    · intro i hi
      have hmul := (Nat.mul_le_mul_right H (Nat.succ_le_of_lt (mem_range.mp hi))).trans
        (Nat.div_mul_le_self (b-1-a) H)
      rw [Nat.succ_mul] at hmul
      have hpos : a + δ + i * H ∈ Ico a (b-1) := mem_Ico.mpr (by omega)
      refine mem_inter.mpr ⟨(all _ hpos).resolve_left ?_,hpos⟩
      intro hallow
      exact nocut _ hpos (mem_filter.mpr ⟨hallow,by rw [Nat.add_mul_mod_self_right,hmod]⟩)
    · intro i _ j _ he
      exact Nat.mul_right_cancel hH (Nat.add_left_cancel he)
  have h := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_of_le count)
  rw [Nat.succ_eq_add_one] at h
  omega

end XYSort
end

-- Solutions.BlockSize
section
namespace XYSort
open Finset
variable {N a b H r : ℕ} {W : ℕ → ℕ}
/-- The block [a,b) contains at most H bins per segment between forbidden cuts. -/
theorem block_length (hr : r < H) (hb : b ≤ N)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue (allowedCuts N W) H r) :
    b - a ≤ ((forbiddenCuts N W ∩ Ico a (b-1)).card + 1) * H := by
  apply block_length_bound hr _ nocut
  intro c hc
  obtain ⟨_,h⟩ := mem_Ico.mp hc
  exact cuts_cover W (by omega)

/-- The combined size of any disjoint family of blocks with positive pivot
weight is bounded by 9H times the total weight. Each forbidden cut is
charged only once and every such block pays one weight unit. -/
theorem pivot_total_length {ι : Type} (S : Finset ι) (s e : ι → ℕ)
    (hr : r < H) (hend : ∀ z ∈ S, e z ≤ N)
    (hdisj : (S : Set ι).PairwiseDisjoint fun z => Ico (s z) (e z))
    (hw : ∀ z ∈ S, ∃ i ∈ Ico (s z) (e z), 0 < W i)
    (nocut : ∀ z ∈ S, ∀ c ∈ Ico (s z) (e z-1), c ∉ cutResidue (allowedCuts N W) H r) :
    (∑ z ∈ S, (e z - s z)) ≤ (9 * ∑ i ∈ range N, W i) * H := by
  let F := fun z => forbiddenCuts N W ∩ Ico (s z) (e z-1)
  have hsub (z) : F z ⊆ Ico (s z) (e z) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_inter.mp hi).2
    exact mem_Ico.mpr ⟨h₁,by omega⟩
  have hF : (S : Set ι).PairwiseDisjoint F := by
    intro u hu v hv hne
    exact Disjoint.mono (hsub u) (hsub v) (hdisj hu hv hne)
  have hcount : (∑ z ∈ S, (F z).card) ≤ 8 * ∑ i ∈ range N, W i := by
    rw [← card_biUnion hF]
    refine le_trans (card_le_card ?_) (forbiddenCuts_card N W)
    intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hz).1
  have hweight : (∑ _ ∈ S, 1) ≤ ∑ i ∈ range N, W i := by
    calc
      _ ≤ ∑ z ∈ S, ∑ i ∈ Ico (s z) (e z), W i :=
        sum_le_sum fun z hz => Nat.succ_le_of_lt (sum_pos' (fun _ _ => Nat.zero_le _) (hw z hz))
      _ ≤ _ := by
        rw [← sum_biUnion hdisj]
        apply sum_le_sum_of_subset
        intro i hi
        obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi
        exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (hend z hz))
  calc
    _ ≤ ∑ z ∈ S, ((F z).card + 1) * H :=
      sum_le_sum fun z hz => block_length hr (hend z hz) (nocut z hz)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib]
      exact Nat.mul_le_mul_right H (by omega)

end XYSort
end

-- Solutions.Blocks
section
namespace XYSort
open Finset
/-- Inclusive left endpoint, zero for the initial block. -/
def blockStart (N : ℕ) (C : Finset ℕ) (b : ℕ) : ℕ :=
  ((blockEnds N C).filter (· < b)).sup id

variable {N i a b H r : ℕ} {C : Finset ℕ} {W : ℕ → ℕ}
theorem mem_blockEnds : b ∈ blockEnds N C ↔ b ≤ N ∧ 0 < b ∧ (b = N ∨ b-1 ∈ C) := by
  simp [blockEnds]

theorem end_le_start (ha : a ∈ blockEnds N C) (hab : a < b) : a ≤ blockStart N C b :=
  le_sup (f := id) (mem_filter.mpr ⟨ha,hab⟩)

theorem block_membership (hb : b ∈ blockEnds N C) :
    b ≤ N ∧ blockStart N C b < b ∧
    (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) ∧
    (b = N ∨ b - 1 ∈ C) ∧
    ∀ c ∈ Ico (blockStart N C b) (b-1), c ∉ C := by
  obtain ⟨hN,hb',hcut⟩ := mem_blockEnds.mp hb
  have prev : blockStart N C b < b ∧ (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) := by
    unfold blockStart
    by_cases h : ((blockEnds N C).filter (· < b)).Nonempty
    · obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup _ h id
      obtain ⟨ha,hlt⟩ := mem_filter.mp ha
      rw [hmax]
      exact ⟨hlt,Or.inr ((mem_blockEnds.mp ha).2.2.resolve_left (by omega))⟩
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      exact ⟨hb',Or.inl rfl⟩
  refine ⟨hN,prev.1,prev.2,hcut,?_⟩
  intro c hc h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hc
  have hc' : c+1 ∈ blockEnds N C :=
    mem_blockEnds.mpr ⟨by omega,by omega,Or.inr (by simpa using h)⟩
  have := end_le_start hc' (show c+1 < b by omega)
  omega

theorem blockOf_mem (C : Finset ℕ) (hi : i < N) :
    blockOf N C i ∈ blockEnds N C ∧ i ∈ Ico (blockStart N C (blockOf N C i)) (blockOf N C i) := by
  let S := (blockEnds N C).filter (i < ·)
  have h : S.Nonempty :=
    ⟨N,mem_filter.mpr ⟨mem_blockEnds.mpr ⟨le_rfl,by omega,Or.inl rfl⟩,hi⟩⟩
  have he : blockOf N C i = S.min' h := dif_pos h
  rw [he]
  obtain ⟨hm,hi'⟩ := mem_filter.mp (min'_mem S h)
  refine ⟨hm,mem_Ico.mpr ⟨Finset.sup_le ?_,hi'⟩⟩
  intro a ha
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  exact le_of_not_gt (fun hia => hlt.not_ge (min'_le S a (mem_filter.mpr ⟨ha,hia⟩)))

theorem block_disjoint (N : ℕ) (C : Finset ℕ) :
    (blockEnds N C : Set ℕ).PairwiseDisjoint fun b => Ico (blockStart N C b) b := by
  intro a ha b hb hne
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi₂.not_ge ((end_le_start ha h).trans hj₁)
  · exact hj₂.not_ge ((end_le_start hb h).trans hi₁)

theorem blockOf_eq (hb : b ∈ blockEnds N C) (hi : i ∈ Ico (blockStart N C b) b) :
    blockOf N C i = b := by
  have ⟨he,hm⟩ := blockOf_mem C ((mem_Ico.mp hi).2.trans_le (mem_blockEnds.mp hb).1)
  by_contra h
  exact disjoint_left.mp (block_disjoint N C he hb h) hm hi

/-- Any term from a different, no later bin is separated by a selected cut. -/
theorem earlier_cut (hab : a ≤ b) (hb : b < N) (hne : blockOf N C a ≠ blockOf N C b) :
    ∃ c ∈ C, a ≤ c ∧ c < b := by
  obtain ⟨he,hm⟩ := blockOf_mem C hb
  obtain ⟨hl,hr⟩ := mem_Ico.mp hm
  have ha : a < blockStart N C (blockOf N C b) :=
    lt_of_not_ge (fun h => hne (blockOf_eq he (mem_Ico.mpr ⟨h,hab.trans_lt hr⟩)))
  have hcut := (block_membership he).2.2.1.resolve_left (by omega)
  exact ⟨_,hcut,by omega,by omega⟩

theorem same_block_iff (hab : a ≤ b) (hb : b < N) :
    blockOf N C a = blockOf N C b ↔ ¬ ∃ c ∈ C, a ≤ c ∧ c < b := by
  constructor
  · rintro he ⟨c,hc,ha,hb'⟩
    have hm := (blockOf_mem C (hab.trans_lt hb)).2
    rw [he] at hm
    obtain ⟨hend,hmb⟩ := blockOf_mem C hb
    have := (mem_Ico.mp hm).1
    have := (mem_Ico.mp hmb).2
    exact (block_membership hend).2.2.2.2 c (mem_Ico.mpr (by omega)) hc
  · exact fun h => by_contra fun hn => h (earlier_cut hab hb hn)

end XYSort
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

theorem blockNo_iff_blockOf {a : ℕ} (hab : a ≤ b) (hb : b < N) :
    blockNo C a = blockNo C b ↔ blockOf N C a = blockOf N C b := by
  rw [blockNo_eq hab, same_block_iff hab hb]
  exact and_iff_right hab

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem cols_card (H a b : ℕ) (hrep : ∀ i, ∀ r < a,
    (univ.image (A.rep i r)).card ≤ min (A.m i) (2^k)) :
    (A.cols H a b).card ≤ (A.pivots H b).card +
      ∑ i ∈ A.bins H b, a * min (A.m i) (2^k) := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add card_image_le (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ range a, min (A.m i) (2^k) :=
      sum_le_sum (fun r hr => card_image_le.trans (hrep i r (mem_range.mp hr)))
    _ = _ := by simp

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
theorem off_zero (n : ℕ) (F : Family M) : off n F 0=0 := by simp [off]

theorem off_end (n : ℕ) (F : Family M) : off n F F.ℓ=∑ i, count n F i := by simp [off]

theorem off_next (n : ℕ) (F : Family M) (i : Fin F.ℓ) :
    off n F (i.val+1)=off n F i.val+count n F i := by
  have eq : (univ.filter fun j : Fin F.ℓ => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin F.ℓ => j.val < i.val) := by
    ext j; simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff];omega
  unfold off; rw [eq,sum_insert (by simp),add_comm]

theorem off_le (n : ℕ) (F : Family M) (i : ℕ) : off n F i ≤ ∑ j, count n F j :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem Bounds.endpos (b : Bounds n F) (i : Fin F.ℓ) :
    off n F i.val + count n F i ≤ capacity n := by
  rw [← off_next]; exact (off_le _ _ _).trans b.fits

end XYSort.RAM.BlockDraw
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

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

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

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

-- Solutions.BlockEntries
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M q H n k a : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {t : Fin M} {j : A.P}
/-- On a diagonal block the pivot column agrees with the original
chronological expansion, including zero entries at later pivots. -/
theorem pivot_entry (h : Valid A n H k a good time g c)
    (he : A.block H t = A.coordBlock H (.inl j)) :
    (A.coeff H a c t (.inl j) : ℝ) = (A.α t j : ℝ) := by
  simp only [coeff, chosen, repCol, reduceCtorEq, ↓reduceIte, sum_const_zero,
    add_zero, Sum.inl.injEq, sum_ite_eq']
  split
  · rfl
  · rename_i hj
    have hlt : t < j.val := by
      by_contra! hle
      exact hj (mem_filter.mpr ⟨mem_univ _, (blockNo_eq (h.mono hle)).mp he.symm⟩)
    rw [h.basis.causal _ _ (.inr hlt)]

end XYSort.Blocks.Plan
end

-- Solutions.TotalCols
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
theorem total_cols {M : ℕ} {G : Type} [Fintype G] (A : Plan M G) (H a : ℕ)
    {ι : Type*} [Fintype ι] (L : ι → ℕ) (inj : Function.Injective L) :
    (∑ i, (A.cols H a (L i)).card) ≤ A.P.card + a * Fintype.card G := by
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A.cols H a (L i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (inj ((A.coordBlock_eq hi).symm.trans (A.coordBlock_eq hj)))
  let piv : Finset A.Coord := (univ : Finset A.P).image Sum.inl
  let gaps (r : ℕ) := (univ : Finset (Listed A.m)).image (fun x => A.repCol x.1 r x.2)
  have sub : (univ.biUnion fun i => A.cols H a (L i)) ⊆ piv ∪ (range a).biUnion gaps := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hx with hp | hg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨b,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨r,hr,hg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨⟨b,j⟩,mem_univ _,rfl⟩⟩)
  rw [← card_biUnion hdisj]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (card_image_le.trans ?_) (card_biUnion_le.trans ?_)
  · rw [card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ _r ∈ range a, Fintype.card G := by
      refine sum_le_sum fun r _ => card_image_le.trans ?_
      rw [card_univ,Fintype.card_congr A.e]
    _ = _ := by simp

end XYSort.Blocks.Plan
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

end XYSort.Cross
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

end XYSort.RAM.UF
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Keep (s z : Data) (m : ℕ) := ∀ j, (j < 2 ∨ j=9 ∨ m<j) → j ≠ 35 → z.reg j=s.reg j

theorem Keep.base (u : Keep s z m) (b : Base n s) : Base n z :=
  ⟨(u _ (Or.inl (by decide)) (by decide)).trans b.1,
   (u _ (Or.inl (by decide)) (by decide)).trans b.2.1,
   (u _ (Or.inr (.inl rfl)) (by decide)).trans b.2.2⟩

structure Ptr (n : ℕ) (s : Data) : Prop where
  cnt : s.reg 25=2*n^4
  key : s.reg 26=3*n^4
  endT : s.reg 27=3*n^4+4*n^2
  occ : s.reg 28=4*n^4
  sq : s.reg 29=n^2
  rev : s.reg 30=2*n^4+4*n^3
  mark : s.reg 31=3*n^4+8*n^2

structure Row (s : Data) (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (i : Fin M) : Prop where
  p : s.reg 16=(indexCell n (P i)).val
  qid : s.reg 17=(indexCell n (Q i)).val
  tagId : s.reg 18=(tag i).val
  idx : s.reg 19=i.val

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
structure Addr (n : ℕ) (s : Data) : Prop where
  xs : s.reg 21=n^3
  tags : s.reg 22=1+21*n^2
  dest : s.reg 23=1+2*n^2
  cells : s.reg 24=1+4*n^2

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem setup_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ Ptr n z ∧ Addr n z := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 8 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : 21*n^2 < radix A n := by omega
  have h10 : 1+21*n^2 < radix A n := by omega
  have h11 : 2*n^2 < radix A n := by omega
  have h12 : 1+2*n^2 < radix A n := by omega
  have h13 : 4*n^2 < radix A n := by omega
  have h14 : 1+4*n^2 < radix A n := by omega
  have h15 : 2*n^4 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 3*n^4+4*n^2 < radix A n := by omega
  have h19 : 4*n^3 < radix A n := by omega
  have h20 : 2*n^4+4*n^3 < radix A n := by omega
  have h21 : 8*n^2 < radix A n := by omega
  have h22 : 3*n^4+8*n^2 < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ z.reg 25=2*n^4 ∧ z.reg 26=3*n^4 ∧
      z.reg 27=3*n^4+4*n^2 ∧ z.reg 28=4*n^4 ∧ z.reg 29=n^2 ∧ z.reg 30=2*n^4+4*n^3 ∧
      z.reg 31=3*n^4+8*n^2 ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧
      z.reg 24=1+4*n^2 := by
    refine ⟨_,straight_exec A X Y setupOps tape s,?_,rfl,?_⟩
    · intro j hj dj
      simp only [setupOps,calculate,Prim.eval,Data.write,dj,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega,show j≠31 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      Nat.mod_eq_of_lt h20,Nat.mod_eq_of_lt h21,Nat.mod_eq_of_lt h22,
      and_self]
  obtain ⟨z,exec,keep,mem,r20,r35,p1,p2,p3,p4,p5,p6,p7,a1,a2,a3,a4⟩ := res
  exact ⟨z,exec,keep,mem,r20,r35,⟨p1,p2,p3,p4,p5,p6,p7⟩,⟨a1,a2,a3,a4⟩⟩

set_option maxHeartbeats 700000 in
theorem load_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (addr : Addr n s) (src : Links s tag P Q)
    (i : Fin M) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadOps) s 12 z ∧ Stable s z 19 ∧
      z.mem=s.mem ∧ Row z tag P Q i := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  let x := s.mem (n^3+i.val)
  let u := s.mem (1+2*n^2+x)
  obtain ⟨hx,hu,ht,hp,hq'⟩ := src i
  change x < sampleLength n at hx
  change u < sampleLength n at hu
  have tagb := (tag i).isLt.trans_le hq
  have h0 : n^2 < radix A n := by omega
  have h1 : n^3+i.val < radix A n := by omega
  have h2 : x < radix A n := by omega
  have h3 : 1+2*n^2+x < radix A n := by omega
  have h4 : u < radix A n := by omega
  have h5 : 1+21*n^2+x < radix A n := by omega
  have h6 : (tag i).val+1 < radix A n := by omega
  have h7 : 1+4*n^2+u < radix A n := by omega
  have h8 : 1+4*n^2+x < radix A n := by omega
  have h9 := (indexCell n (P i)).isLt.trans h0
  have h10 := (indexCell n (Q i)).isLt.trans h0
  have sub1 : (1+i.val+radix A n-1)%radix A n = i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub2 : ((tag i).val+1+radix A n-1)%radix A n = (tag i).val := by
    rw [show (tag i).val+1+radix A n-1=(tag i).val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold u x at h4 h7
  unfold x at h2 h3 h5 h8
  refine ⟨_,straight_exec A X Y loadOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [loadOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega]
  have row : ∀ z : Data, z.reg 16=(indexCell n (P i)).val → z.reg 17=(indexCell n (Q i)).val →
      z.reg 18=(tag i).val → z.reg 19=i.val → Row z tag P Q i := fun _ => Row.mk
  apply row
  all_goals
    simp (config:={decide:=true}) only [loadOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,base.2.1,addr.xs,addr.dest,addr.tags,addr.cells,ht,hp,hq',sub1,sub2,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10]

end XYSort.RAM.Gap.Batch
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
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

end XYSort.RAM.FP
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
theorem Built.size (w : Built s h enc S e m k U) :
    U.card = (roots S).card + k ∧ roots S ⊆ U := by
  induction w with
  | start => exact ⟨by omega,Subset.rfl⟩
  | add _ hx _ _ ih =>
    exact ⟨by rw [card_insert_of_notMem hx,ih.1]; omega,
      Subset.trans ih.2 (subset_insert _ _)⟩

theorem Built.move (w : Built s h enc S e m k U)
    (mem : ∀ i, h ≤ i → i<h+4*k → z.mem i=s.mem i) : Built z h enc S e m k U := by
  induction w with
  | start => exact .start
  | @add k U x y b _ hx hy op ih =>
    have eq : ticket z h k=ticket s h k := mem _ (by unfold addr; omega) (by unfold addr; omega)
    refine .add (ih (fun j hj hj' => mem j hj (by omega))) hx hy (b:=b)
      ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

end XYSort.RAM.UF
end

-- Solutions.UnionReverse
section
namespace XYSort.RAM.UF
open MS Forest Finset FP
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {b : ℕ} {p : V → ℤ}
def Pres (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 8<j ∧ j≠22 → z.reg j=s.reg j

theorem Pres.base (pr : Pres s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun i hi => pr i (by omega))

end XYSort.RAM.UF
end

-- Solutions.UnionAdjoint
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {p : V → ℤ} {l r : ℕ → V}
theorem Built.bound (w : Built s h enc S e m k U) : k ≤ N := by
  have hc := card_le_univ U
  rw [Fintype.card_congr enc,Fintype.card_fin] at hc
  have := w.size.1
  omega

end XYSort.RAM.UF
end

-- Solutions.UnionForward
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ}
variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
variable [NeZero p] {u v : ZMod p}
theorem forward_sub (u v : ZMod p) : (u.val+p-v.val)%p=(u-v).val := by
  have h := v.val_lt
  rw [←ZMod.val_natCast,Nat.cast_sub (by omega : v.val≤u.val+p),Nat.cast_add,
    ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end XYSort.RAM.UF
end

-- Solutions.UnionSignals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem bank_one (A : Vertex n → Fin q → ℤ) (i j : Fin q) :
    bank q A (i.val+1) j=if j=i then 1 else 0 := by
  rw [bank,if_pos (show i.val+1≤q from i.isLt)]
  simp [Fin.val_inj]

theorem bank_aux (A : Vertex n → Fin q → ℤ) (x : Vertex n) (j : Fin q) :
    bank q A (q+1+(Propose.enc n x).val) j=A x j := by
  have hx := (Propose.enc n x).isLt
  simp [bank,show ¬ q+1+(Propose.enc n x).val≤q by omega,hx]

section Aux
end Aux
end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLightMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def flipBit (b : Bool) := if b then 1 else (0:ℕ)

theorem flip_lt (b : Bool) : flipBit b ≤ 1 := by cases b <;> decide

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
theorem Packets.move (ok : Packets s n a k R F)
    (mem : ∀ i, a ≤ i → i<a+4*k → z.mem i=s.mem i) : Packets z n a k R F := by
  intro i hi
  rw [mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega)]
  exact ok i hi

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
theorem Layer.move (old : Layer s h R G)
    (mem : ∀ i, h ≤ i → i≤sizePtr n h → z.mem i=s.mem i) : Layer z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,packet⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase at *
  refine ⟨S,F,m,k,eq,zero,(mem _ (by omega) le_rfl).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),?_⟩
  intro j hj
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  dsimp only;rw [eq]
  exact packet.move (z:=z) (fun i hi hi' => mem i (by omega) (by omega)) j hj

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotOracle
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def Protected (n : ℕ) (s z : Data) (a l : ℕ) :=
  ∀ k, k<100*n^5 ∨ 102*n^5≤k → k<a ∨ a+l≤k → z.mem k=s.mem k

def Vector {q p : ℕ} (s : Data) (a : ℕ) (v : Vec q (ZMod p)) :=
  ∀ i, s.mem (a+i.val)=(v i).val

end XYSort.RAM.PJ
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem Compiled.copy (ok : Compiled s tag P Q G) (hn : 30≤n) (hm : M≤n^2)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i)
    (p0 : ∀ i, 100*n^5 ≤ i → i≤sizePtr n (100*n^5) → z.mem i=s.mem i)
    (p1 : ∀ i, 101*n^5 ≤ i → i≤sizePtr n (101*n^5) → z.mem i=s.mem i) :
    Compiled z tag P Q G := by
  obtain ⟨U,aux,main,links⟩ := ok
  refine ⟨U,aux.move p0,main.move p1,?_⟩
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := links i
  dsimp only at l ⊢
  rw [low _ (by omega),low (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    low (1+21*n^2+_) (by omega),low (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    low (1+4*n^2+_) (by omega)]
  exact l

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionContribute
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y : ℕ} {s z : Data} [NeZero p] {u v : ZMod p}
def applySign (b : ℕ) (v : ZMod p) := if b=1 then v else -v

structure Updated (s z : Data) (x w : ℕ) : Prop where
  cell : z.mem x=w
  rest : ∀ j, j≠x → z.mem j=s.mem j

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem plus_run {flag : ℕ} (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rf : s.reg flag=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec A X Y w (plus flag) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 6%p=(u+applySign b v).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [rf,hb,base.2.1]) (.prim _),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix A n),
        applySign,hb,ZMod.val_add]
  have sum : u.val+p<radix A n := by omega
  have sub : (u.val+p+radix A n-v.val)%radix A n=u.val+p-v.val := by
    rw [show u.val+p+radix A n-v.val=u.val+p-v.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [rf,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,applySign,hb,forward_sub,
      sub_eq_add_neg]

theorem addWord_run {dst src flag : ℕ} (cd : 7<dst) (cs : 7<src)
    (cf : flag=1 ∨ 7<flag) (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rd : s.reg dst=x) (rs : s.reg src=y) (rf : s.reg flag=b) (r24 : s.reg 24=p)
    (old : s.mem x=u.val) (value : s.mem y=v.val) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (addWord dst src flag) s t z ∧ Stable s z 7 ∧
      Updated s z x (u+applySign b v).val := by
  let m := calculate A X Y w s (readAdd dst src)
  have sm : Stable s m 7 := by
    intro j hj
    simp only [m,readAdd,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have m6 : m.reg 6=u.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,rd,old,
      Nat.mod_eq_of_lt (u.val_lt.trans (by omega : p<radix A n))]
  have m7 : m.reg 7=v.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,show src≠6 by omega,rs,value,
      Nat.mod_eq_of_lt (v.val_lt.trans (by omega : p<radix A n))]
  obtain ⟨t,ht,r,er,mr,sr,r6⟩ := plus_run A X Y (dropTape w 2) prime bit (base_eq base sm)
    ((sm flag (by omega)).trans rf) m6 m7 ((sm 24 (by decide)).trans r24)
  have r24' := (sr 24 (by decide)).trans ((sm 24 (by decide)).trans r24)
  have dr := (sr dst (by omega)).trans ((sm dst (by omega)).trans rd)
  have lim := (u+applySign b v).val_lt.trans (by omega : p<radix A n)
  refine ⟨2+(t+(1+1)),by omega,_,.seq (straight_exec A X Y _ w s)
    (.seq er (.seq (.prim _) (.prim _))),?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sr j (by omega)).trans (sm j hj)
  · simp [Prim.eval,Data.write,Data.store,Op.eval,r24',r6,Nat.mod_eq_of_lt lim,show dst≠6 by omega,dr]
  · intro j hj
    simp only [Prim.eval,Data.write,Data.store,show dst≠6 by omega,if_false,dr,if_neg hj]
    exact congrFun mr _

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLoop
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠18 → z.reg j=s.reg j

theorem Kept.base (h : Kept s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun i hi => h i (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem loopOver_run {lim : ℕ} (cost : ℕ) (diff : 18<lim) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg lim=k) (inv : ℕ → (ℕ → ℕ) → Prop)
    (init : inv 0 s.mem)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → inv j u.mem → ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧
        Stable u z 15 ∧ inv (j+1) z.mem) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver lim cmd) s t z ∧
      Kept s z ∧ inv k z.mem := by
  let pred (i : ℕ) (v : Data) := Kept s v ∧ inv i v.mem
  let v := s.write (radix A n) 18 1
  have iv : pred 0 v := by
    refine ⟨?_,init⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 18=1+i) (last : u.reg lim=1+k-1) (one : u.reg 1=1) (iu : pred i u) :
      ∃ t z, Exec A X Y tape cmd u t z ∧
        0 ≤ t ∧ t ≤ cost ∧ z.reg 18=1+i ∧ z.reg lim=1+k-1 ∧ z.reg 1=1 ∧
        pred (i+1) (z.write (radix A n) 18 (1+i+1)) := by
    obtain ⟨t,ht,z,ez,sz,post⟩ := step i hi u tape iu.1 idx iu.2
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz lim (by omega)).trans last,
      (sz 1 (by decide)).trans one,?_,post⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠18 by omega)]
    exact (sz j (by omega)).trans (iu.1 j hj)
  obtain ⟨t,z,ez,_,charge,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=lim) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v cmd pred (fun _ => 0) (fun _ => cost)
      (by omega) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [iv.1 lim (by omega),stop];omega)
      (iv.1 1 (by decide) |>.trans base.2.1) iv body
  rw [rangeCost_const] at charge
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

structure RegPacket (z : Data) (x y a b t : ℕ) : Prop where
  left : z.reg 11=x
  right : z.reg 12=y
  u : z.reg 13=a
  v : z.reg 14=b
  out : z.reg 15=t

theorem readPacket_run {x y u v : ℕ} (base : Base n s) (code : h+4*(j+1)<radix A n)
    (fit : a+j<radix A n) (room : b+q+4*n<radix A n)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (op : Packet n R (F j) x y u v)
    (rx : s.mem (addr h j)=x) (ry : s.mem (addr h j+1)=y)
    (ru : s.mem (addr h j+2)=u) (rv : s.mem (addr h j+3)=v) :
    ∃ z, Exec A X Y w (straight readPacket) s 14 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      RegPacket z (b+x) (b+y) u v (a+j) := by
  obtain ⟨hx,hy,hu,hv,_⟩ := op
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+1<radix A n := by omega
  have f₅ : h+4*j+1+1<radix A n := by omega
  have f₆ : h+4*j+1+1+1<radix A n := by omega
  have f₇ : x<radix A n := by omega
  have f₈ : y<radix A n := by omega
  have f₉ : u<radix A n := by omega
  have f₁₀ : v<radix A n := by omega
  have f₁₁ : b+x<radix A n := by omega
  have f₁₂ : b+y<radix A n := by omega
  change s.mem (addr h j+1+1)=u at ru
  change s.mem (addr h j+1+1+1)=v at rv
  unfold addr at rx ry ru rv
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [readPacket,calculate,Prim.eval,Data.write,
      show i≠2 by omega,show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,
      show i≠14 by omega,show i≠15 by omega,if_false]
  constructor <;> simp (config:={decide:=true}) only [readPacket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,r19,r23,r25,base.2.1,sub,rx,ry,ru,rv,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt fit]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRegisters
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d : ℕ} {s z : Data}
def workspace (n : ℕ) := 100*n^5+32*n+1

def auxDest (n q : ℕ) := workspace n+q+1

def mainDest (n q : ℕ) := auxDest n q+8*n

def slots (n q : ℕ) := q+1+16*n

def Wide (n q cap : ℕ) :=
  200≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 102*n^5<cap ∧ q≤6*n^2

theorem wide_of {B : ℕ} (hn : 200≤n) (hq : q≤6*n^2) (hb : n^6<B) : Wide n q B := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces (by omega : 30≤n)
  have f : 102*n^5≤n^6 := by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,a,b,c,d,f.trans_lt hb,hq⟩

structure Loc (n q p a d : ℕ) (s : Data) : Prop where
  base : Base n s
  h₀ : s.reg 50=100*n^5
  h₁ : s.reg 51=101*n^5
  b : s.reg 52=workspace n
  d₀ : s.reg 53=auxDest n q
  d₁ : s.reg 54=mainDest n q
  len : s.reg 55=4*n
  count : s.reg 56=slots n q
  half : s.reg 57=2*n
  prime : s.reg 60=p
  dim : s.reg 61=q
  vec : s.reg 62=a
  src : s.reg 63=d

theorem Loc.move {m : ℕ} (loc : Loc n q p a d s) (st : Stable s z m) (lim : m<50) :
    Loc n q p a d z := by
  have b := base_eq loc.base st
  obtain ⟨_,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := loc
  constructor
  · exact b
  all_goals rw [st _ (by omega)];assumption

def codeAt (n : ℕ) (aux : Bool) := if aux then 100*n^5 else 101*n^5

def destAt (n q : ℕ) (aux : Bool) := if aux then auxDest n q else mainDest n q

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem regs_run (wide : Wide n q (radix A n)) (base : Base n s)
    (rp : s.reg 60=p) (rq : s.reg 61=q) (ra : s.reg 62=a) (rd : s.reg 63=d) :
    ∃ z, Exec A X Y w (straight regsOps) s 19 z ∧ z.mem=s.mem ∧ Stable s z 57 ∧ Loc n q p a d z := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 100<radix A n := by omega
  have f₅ : 100*n^5<radix A n := by omega
  have f₆ : 100*n^5+n^5<radix A n := by omega
  have f₇ : 32<radix A n := by omega
  have f₈ : 32*n<radix A n := by omega
  have f₉ : 100*n^5+32*n<radix A n := by omega
  have f₁₀ : 100*n^5+32*n+1<radix A n := by omega
  have f₁₁ : 100*n^5+32*n+1+q<radix A n := by omega
  have f₁₂ : 100*n^5+32*n+1+q+1<radix A n := by omega
  have f₁₃ : 2*n<radix A n := by omega
  have f₁₄ : 4*n<radix A n := by omega
  have f₁₅ : 8*n<radix A n := by omega
  have f₁₆ : 100*n^5+32*n+1+q+1+8*n<radix A n := by omega
  have f₁₇ : 16*n<radix A n := by omega
  have f₁₈ : q+1<radix A n := by omega
  have f₁₉ : q+1+16*n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,⟨⟨base.1,base.2.1,base.2.2⟩,?_,?_,?_,?_,?_,
    ?_,?_,?_,rp,rq,ra,rd⟩⟩
  · intro j hj; simp only [regsOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠50 by omega,show j≠51 by omega,
      show j≠52 by omega,show j≠53 by omega,show j≠54 by omega,show j≠55 by omega,
      show j≠56 by omega,show j≠57 by omega,if_false]
  all_goals simp (config:={decide:=true}) only [regsOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,base.1,base.2.1,workspace,mainDest,auxDest,slots,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n+n=2*n by omega,show 2*n+2*n=4*n by omega,show 4*n+4*n=8*n by omega,show 8*n+8*n=16*n by omega,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,
    Nat.mod_eq_of_lt f₁₃,Nat.mod_eq_of_lt f₁₄,Nat.mod_eq_of_lt f₁₅,Nat.mod_eq_of_lt f₁₆,
    Nat.mod_eq_of_lt f₁₇,Nat.mod_eq_of_lt f₁₈,Nat.mod_eq_of_lt f₁₉]
  all_goals omega

theorem select_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (aux : Bool)
    (count : s.mem (sizePtr n (codeAt n aux))≤4*n) :
    ∃ z, Exec A X Y w (straight (selectOps aux)) s 10 z ∧ z.mem=s.mem ∧ Stable s z 25 ∧
      z.reg 19=packetBase n (codeAt n aux) ∧ z.reg 20=codeAt n aux ∧ z.reg 21=destAt n q aux ∧
      z.reg 22=s.mem (sizePtr n (codeAt n aux)) ∧ z.reg 23=destAt n q aux+4*n ∧
      z.reg 24=p ∧ z.reg 25=workspace n := by
  let x := codeAt n aux
  let y := destAt n q aux
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have xr : s.reg (if aux then 50 else 51)=x := by cases aux;exact loc.h₁;exact loc.h₀
  have yr : s.reg (if aux then 53 else 54)=y := by cases aux;exact loc.d₁;exact loc.d₀
  have xl : x≤101*n^5 := by unfold x codeAt; split <;> omega
  have yl : y≤101*n^5 := by unfold y destAt mainDest auxDest workspace;split <;>omega
  have f₁ : x<radix A n := by omega
  have f₂ : y<radix A n := by omega
  have f₃ : y+4*n<radix A n := by omega
  have f₄ : p<radix A n := by omega
  have f₅ : workspace n<radix A n := by unfold workspace;omega
  have f₆ : 16<radix A n := by omega
  have f₇ : 16*n<radix A n := by omega
  have f₈ : x+16*n<radix A n := by omega
  have f₉ : x+16*n+16*n<radix A n := by omega
  have eq : x+16*n+16*n=sizePtr n x := by unfold sizePtr;omega
  rw [eq] at f₉
  have f₁₀ : s.mem (sizePtr n x)<radix A n := count.trans_lt (by omega)
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [selectOps,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  have xy : (if aux then 53 else 54) ≠ (20:ℕ) := by split <;> decide
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,if_neg xy,xr,yr,loc.prime,loc.len,loc.b,loc.base.1,loc.base.2.2,add_zero,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,eq,Nat.mod_eq_of_lt f₁₀,and_self,true_and,and_true]
  <;> simp only [x,y,and_self,and_true,true_and]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionWrite
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {cmd : Cmd}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem writeAll (cost : ℕ) (diff : 18<r) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg r=k) (f : ℕ → ℕ)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → Frame s u a j →
      ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧ Stable u z 15 ∧ Updated u z (a+j) (f j)) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver r cmd) s t z ∧
      Kept s z ∧ Frame s z a k ∧ ∀ j < k, z.mem (a+j)=f j := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=f j
  apply loopOver_run A X Y w cost diff base fit stop inv ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  intro i hi u tape su idx hu
  obtain ⟨t,ht,z,ez,sz,upd⟩ := step i hi u tape su idx hu.1
  refine ⟨t,ht,z,ez,sz,fun j hj => (upd.rest j (by omega)).trans (hu.1 j (by omega)),?_⟩
  intro j hj
  by_cases eq : j=i
  · subst j;exact upd.cell
  · exact (upd.rest _ (by omega)).trans (hu.2 _ (by omega))

theorem clean_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s) :
    ∃ t ≤ 6*slots n q+3, ∃ z, Exec A X Y w clean s t z ∧
      Stable s z 18 ∧ Frame s z (workspace n) (slots n q) ∧
      ∀ j < slots n q, z.mem (workspace n+j)=0 := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have action (j : ℕ) (hj : j<slots n q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (_ : Frame s u (workspace n) j) :
      ∃ t ≤ 3, ∃ z, Exec A X Y tape (straight zeroOp) u t z ∧ Stable u z 15 ∧
        Updated u z (workspace n+j) 0 := by
    unfold slots at hj
    have sub : (1+j+radix A n-1)%radix A n=j := by
      rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have fit : workspace n+j<radix A n := by unfold workspace;omega
    have u1 := (su 1 (by decide)).trans loc.base.2.1
    have u9 := (su 9 (by decide)).trans loc.base.2.2
    have u52 := (su 52 (by decide)).trans loc.b
    refine ⟨3,le_rfl,_,straight_exec A X Y _ tape u,?_,?_,?_⟩
    · intro i hi; simp only [zeroOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,if_false]
    · simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,u9,sub,Nat.mod_eq_of_lt fit]
    · intro i hi
      simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,sub,Nat.mod_eq_of_lt fit,hi]
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 3 (by decide) loc.base
    (by unfold slots;omega) loc.count (fun _ => 0) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

theorem transfer_step (base : Base n s) (back : Bool) (ra : s.reg 62=a) (rb : s.reg 52=h)
    (idx : s.reg 18=1+j) (fa : a+j<radix A n) (fb : h+1+j<radix A n)
    (read : s.mem ((if back then h+1 else a)+j)<radix A n) :
    ∃ z, Exec A X Y w (straight (copyOp back)) s 5 z ∧ Stable s z 15 ∧
      Updated s z ((if back then a else h+1)+j) (s.mem ((if back then h+1 else a)+j)) := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have eq : h+(1+j)=h+1+j := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi
    simp only [copyOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,show i≠4 by omega,if_false]
  · cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at read <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt read]
  · intro i hi
    cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at hi <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,hi]

theorem transfer_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (back : Bool) (lo : a+q≤workspace n)
    (read : ∀ j < q, s.mem ((if back then workspace n+1 else a)+j)<radix A n) :
    let src := if back then workspace n+1 else a
    let dst := if back then a else workspace n+1
    ∃ t ≤ 8*q+3, ∃ z, Exec A X Y w (transfer back) s t z ∧ Stable s z 18 ∧
      Frame s z dst q ∧ ∀ j < q, z.mem (dst+j)=s.mem (src+j) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  let src := if back then workspace n+1 else a
  let dst := if back then a else workspace n+1
  have top : workspace n+1+q<radix A n := by unfold workspace;omega
  have action (j : ℕ) (hj : j<q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (mu : Frame s u dst j) :
      ∃ t ≤ 5, ∃ z, Exec A X Y tape (straight (copyOp back)) u t z ∧ Stable u z 15 ∧
        Updated u z (dst+j) (s.mem (src+j)) := by
    have eq : u.mem (src+j)=s.mem (src+j) := mu _ (by unfold src dst;split <;> omega)
    obtain ⟨z,ez,sz,post⟩ := transfer_step A X Y tape (su.base loc.base) back
      ((su 62 (by decide)).trans loc.vec) ((su 52 (by decide)).trans loc.b) idx
      (by omega) (by omega) (eq.trans_lt (read j hj))
    rw [←eq]
    exact ⟨5,le_rfl,z,ez,sz,post⟩
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 5 (by decide) loc.base
    (by omega) loc.dim (fun j => s.mem (src+j)) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def Scratch (s z : Data) (n q : ℕ) := Frame s z (workspace n) (slots n q)

theorem Scratch.trans {u : Data} (h : Scratch s u n q) (g : Scratch u z n q) :
    Scratch s z n q := fun i hi => (g i hi).trans (h i hi)

theorem Scratch.code {cap : ℕ} (fr : Scratch s z n q) (wide : Wide n q cap)
    (aux : Bool) (i : ℕ) (lo : codeAt n aux ≤ i) (hi : i≤sizePtr n (codeAt n aux)) :
    z.mem i=s.mem i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := wide
  apply fr
  unfold sizePtr codeAt at *
  unfold workspace slots
  cases aux <;> simp at * <;> omega

theorem Scratch.frame {aux : Bool} (fr : Frame s z (destAt n q aux) (8*n)) :
    Scratch s z n q := by
  intro i hi
  apply fr
  unfold slots at hi
  unfold destAt mainDest auxDest
  split <;> omega

theorem Layer.bound {R : ℕ → Fin q → ℤ} (old : Layer s h R G) :
    s.mem (sizePtr n h)≤4*n := by
  obtain ⟨_,_,_,_,_,_,sz,pr,_⟩ := old
  exact sz.trans_le pr.bound

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem protected_by_frame {u : Data} {a d cap : ℕ} (wide : Wide n q cap)
    (fr : Scratch s u n q) (out : Frame u z a d) : PJ.Protected n s z a d := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  intro i hi hj
  exact (out i hj).trans (fr i (by unfold workspace slots;omega))

theorem reestablish {u : Data} {a d cap : ℕ} (wide : Wide n q cap) (hm : M≤n^2)
    (old : Compiled s tag P Q G) (lo : 20*n^5≤a) (hi : a+d≤30*n^5)
    (fr : Scratch s u n q) (out : Frame u z a d) : Compiled z tag P Q G := by
  apply old.copy (by have := wide.1;omega) hm
  · intro i hj
    exact (out i (by omega)).trans (fr i (by unfold workspace;omega))
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide true i hj hj')
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide false i hj hj')

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionBackward
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {v : V → ZMod p}
def addTo (v : V → ZMod p) (x : V) (w : ZMod p) (u : V) := if u=x then v u+w else v u

omit [Fintype V] in
theorem addTo_sum (v : V → ZMod p) (w : ZMod p) (f : V → ZMod p) (hy : y ∈ U) :
    ∑ u ∈ U, addTo v y w u * f u=(∑ u ∈ U, v u*f u)+w*f y := by
  have eq : ∑ u ∈ U, addTo v y w u * f u=
      ∑ u ∈ U, (v u*f u + if u=y then w*f y else 0) := by
    apply sum_congr rfl;intro u _
    by_cases he : u=y <;> simp [addTo,he,add_mul]
  rw [eq,sum_add_distrib,sum_ite_eq' U y,if_pos hy]

omit [Fintype V] in
theorem step_sum (hx : x ∉ U) (hy : y ∈ U)
    (op : Instruction s h enc S e m k x y b) (v : V → ZMod p) (i : I) :
    ∑ u ∈ insert x U, v u * (S.pot u i : ZMod p) =
      (∑ u ∈ U, addTo v y (v x) u * (S.pot u i : ZMod p)) +
      applySign b (v x)*(e (ticket s h k) i : ZMod p) := by
  rw [sum_insert hx,addTo_sum _ _ (fun u => (S.pot u i : ZMod p)) hy]
  have eq := sub_eq_iff_eq_add.mp (op.equation i)
  rw [eq,Int.cast_add]
  by_cases he : b=1 <;> simp [he,signed,applySign] <;> ring

def Weights (s : Data) (d : ℕ) (enc : V ≃ Fin N) (v : V → ZMod p) :=
  ∀ x, s.mem (d+(enc x).val)=(v x).val

def StableBack (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠22 → z.reg j=s.reg j

theorem StableBack.base (h : StableBack s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
private theorem fetchRev_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : N<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r22 : s.reg 22=k+1) :
    ∃ z, Exec P X Y w (straight fetchRev) s 10 z ∧ z.mem=s.mem ∧ Pres s z ∧
      z.reg 22=k ∧ z.reg 3=(enc x).val ∧ z.reg 4=(enc y).val ∧ z.reg 5=b := by
  have sub : (k+1+radix P n-1)%radix P n=k := by
    rw [show k+1+radix P n-1=k+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have a : 4<radix P n := by omega
  have b' : 4*k<radix P n := by omega
  have c : h+4*k<radix P n := by omega
  have d : h+4*k+1<radix P n := by omega
  have f : h+4*k+1+1<radix P n := by omega
  have g : h+4*k+1+1+1<radix P n := by omega
  have h₃ := (enc x).isLt.trans room
  have h₄ := (enc y).isLt.trans room
  have h₅ := op.bit.trans_lt (by omega : 1<radix P n)
  have eq₃ := op.child
  have eq₄ := op.par
  have eq₅ : s.mem (addr h k+1+1+1)=b := op.flag
  unfold addr at eq₃ eq₄ eq₅
  refine ⟨_,straight_exec P X Y fetchRev w s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetchRev,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠22 by omega,if_false]
  simp (config := {decide := true}) only [fetchRev,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r22,base.2.1,r20,sub,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b',
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    eq₃,eq₄,eq₅,Nat.mod_eq_of_lt h₃,Nat.mod_eq_of_lt h₄,Nat.mod_eq_of_lt h₅,and_self]

omit [DecidableEq V] [Fintype V] in
theorem pointers_run (room : d+N+k<radix P n) (fit : b<radix P n)
    (base : Base n s) (r21 : s.reg 21=d) (r22 : s.reg 22=k) (r23 : s.reg 23=d+N)
    (r3 : s.reg 3=(enc x).val) (r4 : s.reg 4=(enc y).val) (r5 : s.reg 5=b) :
    ∃ z, Exec P X Y w (straight pointers) s 4 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=d+(enc x).val ∧ z.reg 12=d+(enc y).val ∧ z.reg 15=d+N+k ∧ z.reg 13=b := by
  have xx : d+(enc x).val<radix P n := by have := (enc x).isLt;omega
  have yy : d+(enc y).val<radix P n := by have := (enc y).isLt;omega
  refine ⟨_,straight_exec P X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [pointers,calculate,Prim.eval,Data.write,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠15 by omega,if_false]
  simp (config:={decide:=true}) only [pointers,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r3,r4,r5,r21,r22,r23,base.2.2,add_zero,
    Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy,and_self]

variable [NeZero p]
omit [Fintype V] in
theorem backStep_run (op : Instruction s h enc S e m k x y b) (ne : x≠y)
    (acc : Weights s d enc v) (blank : s.mem (d+N+k)=0)
    (code : h+4*(k+1)<radix P n) (room : d+N+k<radix P n)
    (prime : 2*p<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r22 : s.reg 22=k+1)
    (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 30, ∃ z, Exec P X Y w backStep s t z ∧ StableBack s z ∧ z.reg 22=k ∧
      (∀ j, j<d ∨ d+N≤j ∧ j≠d+N+k → z.mem j=s.mem j) ∧
      z.mem (d+N+k)=(applySign b (v x)).val ∧ Weights z d enc (addTo v y (v x)) := by
  obtain ⟨a,ea,ma,sa,a22,a3,a4,a5⟩ := fetchRev_run P X Y w op code (by omega) base r20 r22
  obtain ⟨c,ec,mc,sc,c11,c12,c15,c13⟩ := pointers_run P X Y (dropTape w 10)
    room (op.bit.trans_lt (by omega : 1<radix P n)) (sa.base base) ((sa 21 (by decide)).trans r21)
    a22 ((sa 23 (by decide)).trans r23) a3 a4 a5
  have bc := base_eq (sa.base base) sc
  have c24 := (sc 24 (by decide)).trans ((sa 24 (by decide)).trans r24)
  have cm := mc.trans ma
  have wc : Weights c d enc v := fun i => (congrFun cm _).trans (acc i)
  obtain ⟨t,ht,u,eu,su,upd⟩ := addWord_run P X Y (dropTape (dropTape w 10) 4)
    (by decide) (by decide) (by decide) prime le_rfl bc c12 c11 bc.2.1 c24 (wc y) (wc x)
  have hy := (enc y).isLt
  have nx : (enc x).val ≠ (enc y).val := fun eq => ne (enc.injective (Fin.ext eq))
  have ze : u.mem (d+N+k)=(0:ZMod p).val := by rw [upd.rest _ (by omega),cm,blank,ZMod.val_zero]
  obtain ⟨r,hr,z,ez,sz,write⟩ := addWord_run P X Y (dropTape (dropTape (dropTape w 10) 4) t)
    (by decide : 7<15) (by decide : 7<11) (by decide : 13=1 ∨ 7<13) prime op.bit (base_eq bc su)
    ((su 15 (by decide)).trans c15) ((su 11 (by decide)).trans c11)
    ((su 13 (by decide)).trans c13) ((su 24 (by decide)).trans c24) ze
    ((upd.rest _ (by omega)).trans (wc x))
  have st : Stable a z 15 := fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sc j hj))
  refine ⟨10+(4+(t+r)),by omega,z,.seq ea (.seq ec (.seq eu ez)),
    fun j hj => (st j (by omega)).trans (sa j (by omega)),(st 22 (by decide)).trans a22,
    ?_,by rw [write.cell,zero_add],?_⟩
  · intro j hj; rw [write.rest _ (by omega),upd.rest _ (by omega),cm]
  · intro i
    have := (enc i).isLt
    rw [write.rest _ (by omega)]
    by_cases eq : i=y
    · subst i;simp [upd.cell,addTo,applySign]
    · have diff : (enc i).val≠(enc y).val := fun h => eq (enc.injective (Fin.ext h))
      rw [upd.rest _ (by omega),wc,addTo,if_neg eq]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPropagate
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} [NeZero p] {v : V → ZMod p}
variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 850000 in
theorem backPass_run (pr : Built s h enc S e m k U)
    (zero : ∀ x ∈ roots S, ∀ i, S.pot x i=0) (acc : Weights s d enc v)
    (blank : ∀ j < k, s.mem (d+N+j)=0)
    (code : h+4*k<radix P n) (room : d+N+k<radix P n) (sep : Apart h (4*k) d (N+k))
    (prime : 2*p<radix P n) (base : Base n s) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=k) (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 32*k+2, ∃ z, Exec P X Y w backPass s t z ∧ StableBack s z ∧ z.reg 22=0 ∧
      Frame s z d (N+k) ∧ (∃ u, Weights z d enc (u : V → ZMod p)) ∧ ∃ c : ℕ → ZMod p,
        (∀ j < k, z.mem (d+N+j)=(c j).val) ∧
        (∀ i, ∑ x ∈ U, v x * (S.pot x i : ZMod p) =
          ∑ j ∈ range k, c j * (e (ticket s h j) i : ZMod p)) := by
  induction k generalizing s U v w with
  | zero =>
    cases pr with
    | start =>
      refine ⟨2,by decide,s,.whileFalse (by rw [base.2.1,r22]; decide),fun _ _ => rfl,
        r22,fun _ _ => rfl,⟨v,acc⟩,fun _ => 0,fun j hj => by omega,?_⟩
      intro i
      rw [range_zero,sum_empty]
      exact sum_eq_zero (fun x hx => by rw [zero x hx,Int.cast_zero,mul_zero])
  | succ k ih =>
    cases pr with
    | @add _ U x y b old hx hy op =>
      obtain ⟨t,ht,u,eu,su,u22,mu,write,accu⟩ := backStep_run P X Y (dropTape w 1)
        op (by rintro rfl;contradiction) acc (blank k (by omega)) code (by omega)
        prime base r20 r21 r22 r23 r24
      unfold Apart at sep
      have keep (i : ℕ) (hi : h ≤ i) (hi' : i<h+4*k) := mu i (by omega)
      obtain ⟨q,hq,z,ez,sz,z22,mz,weight,c,out,eq⟩ := ih (dropTape w (1+t+1)) (old.move keep)
        accu (fun i hi => (mu _ (by omega)).trans (blank _ (by omega)))
        (by omega) (by omega) (by unfold Apart; omega) (su.base base)
        ((su 20 (by decide)).trans r20) ((su 21 (by decide)).trans r21) u22
        ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
      let f := fun j => if j=k then applySign b (v x) else c j
      refine ⟨1+t+1+q,by omega,z,.whileTrue (by rw [base.2.1,r22];omega) eu ez,
        fun j hj => (sz j hj).trans (su j hj),z22,?_,weight,f,?_,?_⟩
      · intro j hj; exact (mz j (by omega)).trans (mu j (by omega))
      · intro j hj; unfold f; split
        next he => subst j; rw [mz _ (by omega),write]
        next he => exact out j (by omega)
      · intro i
        rw [step_sum hx hy op,sum_range_succ,eq]
        congr 1
        · apply sum_congr rfl; intro j hj
          have hj' := mem_range.mp hj
          have tk : ticket u h j=ticket s h j := keep _ (by unfold addr; omega) (by unfold addr; omega)
          simp [f,tk,show j≠k by omega]
        · simp [f]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionScatter
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data}
  {R F : ℕ → Fin q → ℤ} {v : ℕ → ZMod p}
def total (n : ℕ) (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :=
  ∑ j ∈ range (q+4*n+1), v j*(R j i : ZMod p)

def BankWords (mem : ℕ → ℕ) (b len : ℕ) (v : ℕ → ZMod p) :=
  ∀ j ≤ len, mem (b+j)=(v j).val

theorem total_add (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p)
    (x : ℕ) (hx : x≤q+4*n) (w : ZMod p) (i : Fin q) :
    total n R (addTo v x w) i=total n R v i+w*(R x i : ZMod p) :=
  addTo_sum v w (fun x => (R x i : ZMod p)) (mem_range.mpr (by omega))

theorem signs {b : ℕ} (c : ZMod p) (f : ℤ) :
    applySign b c*(f : ZMod p)=c*(signed b f : ZMod p) := by
  by_cases h : b=1 <;> simp [h,applySign,signed]

theorem total_packet {f : Fin q → ℤ} {a c : ℕ}
    (op : Packet n R f x y a c) (v : ℕ → ZMod p) (w : ZMod p) (i : Fin q) :
    total n R (addTo (addTo v x (applySign a w)) y (applySign c w)) i=
      total n R v i+w*(f i : ZMod p) := by
  rw [total_add _ _ _ op.2.1,total_add _ _ _ op.1,signs,signs,op.2.2.2.2,Int.cast_add,
    mul_add,add_assoc]

theorem bank_update {len : ℕ} (old : BankWords s.mem b len v)
    (w : ZMod p) (up : Updated s z (b+x) (v x+w).val) :
    BankWords z.mem b len (addTo v x w) := by
  intro j hj
  by_cases eq : j=x
  · subst j;simp [up.cell,addTo]
  · rw [up.rest _ (by omega),old j hj,addTo,if_neg eq]

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem scatter_run (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (hj : j<k)
    (c : ZMod p) (read : s.mem (a+j)=c.val) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w scatter s t z ∧ Stable s z 15 ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+c*(F j i : ZMod p) := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have hu : BankWords u.mem b (q+4*n) v := by rw [mu];exact vals
  have cell := (congrFun mu _).trans read
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.left ptr.out ptr.u u24
    (hu _ op.1) cell
  have hl := bank_update hu _ ul
  have mx := op.1
  have my := op.2.1
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<12) (by decide : 7<15) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 12 (by decide)).trans ptr.right) ((sl 15 (by decide)).trans ptr.out)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24)
    (hl _ my) ((ul.rest _ (by omega)).trans cell)
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,
    _,bank_update hl _ uz,total_packet op v c⟩
  intro i hi; rw [uz.rest _ (by omega),ul.rest _ (by omega),mu]

set_option maxHeartbeats 850000 in
theorem scatterAll_run (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) b (q+4*n+1))
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (c : ℕ → ZMod p)
    (read : ∀ j < k, s.mem (a+j)=(c j).val) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 scatter) s t z ∧ Kept s z ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p) := by
  let inv (k : ℕ) (mem : ℕ → ℕ) := (∀ j, j<b ∨ b+(q+4*n+1)≤j → mem j=s.mem j) ∧
    ∃ u : ℕ → ZMod p, BankWords mem b (q+4*n) u ∧
      ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p)
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,v,vals,fun i => by simp⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape scatter u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,d,vu,hu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,f,vf,eq⟩ := scatter_run A X Y tape (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vu hi (c i) ((mu _ (by omega)).trans (read i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (mz j hj).trans (mu j hj),f,vf,?_⟩
    intro j;rw [eq,hu,sum_range_succ,add_assoc]
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTotals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j d : ℕ} {s z : Data}
  {B G : Vertex n → Fin q → ℤ} {v : ℕ → ZMod p}
theorem total_bank (B : Vertex n → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q B) v i = v (i.val+1) +
      ∑ x, v (q+1+(Propose.enc n x).val)*(B x i : ZMod p) := by
  unfold total
  rw [show q+4*n+1=q+1+4*n by omega,sum_range_add]
  congr 1
  · rw [sum_eq_single (i.val+1)]
    · simp [bank_one]
    · intro j hj ne
      have lim : j≤q := by have := mem_range.mp hj;omega
      simp [bank,lim,Ne.symm ne]
    · intro h
      exact (h (mem_range.mpr (by have := i.isLt;omega))).elim
  · rw [← Fin.sum_univ_eq_sum_range (fun j =>
      v (q+1+j)*((bank q B (q+1+j) i : ℤ) : ZMod p)),← Equiv.sum_comp (Propose.enc n)]
    simp [bank_aux]

theorem total_empty (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q (fun _ : Vertex n => 0)) v i=v (i.val+1) := by
  simp [total_bank]

noncomputable def activeWeights (n q : ℕ) (v : ℕ → ZMod p) (x : Vertex n) :=
  v (q+1+(Propose.enc n x).val)

theorem asWeights (vals : BankWords s.mem (workspace n) (q+4*n) v) :
    Weights s (auxDest n q) (Propose.enc n) (activeWeights n q v) := by
  intro x
  have := (Propose.enc n x).isLt
  rw [show auxDest n q+(Propose.enc n x).val=workspace n+(q+1+(Propose.enc n x).val)
    by unfold auxDest;omega]
  exact vals _ (by omega)

theorem carry (aux : Bool) (unused : aux=true → B=0)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (fr : Frame s z (destAt n q aux) (8*n))
    (weights : ∃ f : Vertex n → ZMod p, Weights z (destAt n q aux) (Propose.enc n) f) :
    ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
      ∀ i, total n (bank q B) v' i=total n (bank q B) v i := by
  cases aux
  · refine ⟨v,?_,fun _ => rfl⟩
    intro i hi
    exact (fr _ (by simp only [destAt,Bool.false_eq_true,if_false,mainDest,auxDest];omega)).trans
      (vals _ hi)
  · obtain ⟨f,hf⟩ := weights
    change Weights z (auxDest n q) (Propose.enc n) f at hf
    change Frame s z (auxDest n q) (8*n) at fr
    let u (i : ℕ) := if i≤q then v i else
      if h : i-(q+1)<4*n then f ((Propose.enc n).symm ⟨_,h⟩) else 0
    refine ⟨u,?_,?_⟩
    · intro i hi
      by_cases h : i≤q
      · simp only [u,if_pos h]; exact (fr _ (by unfold auxDest;omega)).trans (vals _ hi)
      · have bound : i-(q+1)<4*n := by omega
        rw [show u i=f ((Propose.enc n).symm ⟨_,bound⟩) by simp [u,h,bound]]
        have eq := hf ((Propose.enc n).symm ⟨_,bound⟩)
        rw [Equiv.apply_symm_apply] at eq
        change z.mem (auxDest n q+(i-(q+1)))=_ at eq
        rw [show workspace n+i=auxDest n q+(i-(q+1)) by unfold auxDest;omega,eq]
    · intro i
      have lt := i.isLt
      rw [unused rfl]
      change total n (bank q (fun _ : Vertex n => 0)) u i=total n (bank q (fun _ : Vertex n => 0)) v i
      rw [total_empty,total_empty]
      exact if_pos (show i.val+1≤q from lt)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2000000 in
theorem passBack_run (aux : Bool) (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (unused : aux=true → B=0)
    (layer : Layer s (codeAt n aux) (bank q B) G)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (u : Vertex n → ZMod p) (acc : Weights s (destAt n q aux) (Propose.enc n) u)
    (blank : ∀ j < 4*n, s.mem (destAt n q aux+4*n+j)=0) :
    ∃ t ≤ 260*n+25, ∃ z, Exec A X Y w (passBack aux) s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ (aux=false → ∀ j < 4*n, z.mem (auxDest n q+4*n+j)=s.mem (auxDest n q+4*n+j)) ∧ ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
        ∀ i, total n (bank q B) v' i=total n (bank q B) v i+
          ∑ x, u x*(G x i : ZMod p) := by
  obtain ⟨x,ex,mx,sx,x19,x20,x21,x22,x23,x24,x25⟩ := select_run A X Y w wide loc prime aux layer.bound
  obtain ⟨S,F,m,k,eq,zero,count,pr,pack⟩ := layer
  have lim := pr.bound
  have wde := wide
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wde
  have room : destAt n q aux+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;split <;> omega
  have sep : workspace n+q+1≤destAt n q aux := by
    unfold destAt mainDest auxDest;split <;> omega
  have code : codeAt n aux+32*n+1<radix A n := by unfold codeAt;split <;> omega
  have apart : Apart (codeAt n aux) (32*n+1) (destAt n q aux) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;split <;> omega
  have apart' : Apart (codeAt n aux) (32*n+1) (workspace n) (q+4*n+1) := by
    unfold Apart codeAt workspace;split <;> omega
  unfold Apart at apart apart'
  obtain ⟨r,hr,y,ey,sy,y22,my,weights,c,read,sum⟩ := backPass_run A X Y (dropTape w 10)
    (pr.move (z:=x) (fun _ _ _ => congrFun mx _)) zero (v:=u)
    (fun i => (congrFun mx _).trans (acc i))
    (fun i hi => (congrFun mx _).trans (blank _ (by omega)))
    (by omega) (by omega) (by unfold Apart;omega) prime (base_eq loc.base sx)
    x20 x21 (x22.trans count) x23 x24
  have my' : Frame s y (destAt n q aux) (8*n) :=
    fun j hj => (my _ (by omega)).trans (congrFun mx _)
  have fr := Scratch.frame (aux:=aux) my'
  have stable : Stable s y 25 := fun i hi => (sy i (by omega)).trans (sx i hi)
  obtain ⟨d',vd,eqd⟩ := carry aux unused vals my' weights
  have count' := (fr.code wide aux _ (by unfold sizePtr;omega) le_rfl).trans count
  let tape := dropTape (dropTape w 10) r
  obtain ⟨o,eo,mo,so,o19,o20,o21,o22,o23,o24,o25⟩ := select_run A X Y tape wide
    (loc.move stable (by decide)) prime aux (count'.trans_le lim)
  have pk := pack.move (z:=o) (fun i hi hi' =>
    (congrFun mo i).trans (fr.code wide aux i (by unfold packetBase at hi;omega)
      (by unfold sizePtr;unfold packetBase at hi';omega)))
  obtain ⟨t,ht,z,ez,sz,mz,u',vu',sums⟩ := scatterAll_run A X Y (dropTape tape 10)
    (base_eq (base_eq loc.base stable) so) (by unfold packetBase;omega)
    (by omega) (by omega) (by omega) (by unfold packetBase Apart;omega)
    o19 (o22.trans count') o23 o25 o24 prime pk (v:=d') (by rw [mo];exact vd) c
    (fun j hj => (congrFun mo _).trans (read j hj))
  refine ⟨10+(r+(10+t)),by omega,z,.seq ex (.seq ey (.seq eo ez)),
    fun i hi => (sz i (by omega)).trans ((so i hi).trans (stable i hi)),
    fr.trans ?_,?_,u',vu',?_⟩
  · intro i hi;exact (mz i (by unfold slots at hi;omega)).trans (congrFun mo _)
  · intro he j hj
    subst aux
    change Frame s y (mainDest n q) (8*n) at my'
    rw [mz _ (by unfold auxDest;omega),mo,my' _ (by unfold mainDest;omega)]
  · intro i
    have hs := sum i
    unfold ticket at hs;rw [mx] at hs
    rw [sums,eqd,←eq,hs]
    rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeed
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data}
  {G : Vertex n → Fin q → ℤ} {v : Vertex n → ZMod p}
def col (x : IndexPair n) (isY : Bool) : Signed.Input n :=
  (isY,if isY then x.2 else x.1)

def dual (G : Vertex n → Fin q → ℤ) (v : Vertex n → ZMod p) (i : Fin q) :=
  ∑ x, v x*(G x i : ZMod p)

def cellRow (G : Vertex n → Fin q → ℤ) (x : IndexPair n) : Fin q → ℤ :=
  output G (false,x.1)+output G (true,x.2)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedWord_run {dst : ℕ} (pos : Bool) (base : Base n s) (prime : 2*p<radix A n)
    (x : Vertex n) (cd : 7<dst) (ptr : s.reg dst=h+(Propose.enc n x).val) (r24 : s.reg 24=p)
    (acc : Weights s h (Propose.enc n) v) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (seedWord dst pos) s t z ∧ Stable s z 7 ∧
      Frame s z h (4*n) ∧ Weights z h (Propose.enc n)
        (addTo v x (applySign (flipBit pos) 1)) := by
  let l := s.write (radix A n) 6 (s.mem (s.reg dst))
  let u := l.write (radix A n) 7 (l.reg 1%l.reg 24)
  have u6 : u.reg 6=(v x).val := by
    simp [u,l,Data.write,ptr,acc x,Nat.mod_eq_of_lt ((v x).val_lt.trans (by omega : p<radix A n))]
  have u7 : u.reg 7=(1:ZMod p).val := by
    have eq : (1:ZMod p).val=1%p := by simpa using (ZMod.val_natCast p 1)
    simp [u,l,Data.write,r24,base.2.1,eq,Nat.mod_eq_of_lt
      ((Nat.mod_lt 1 (NeZero.pos p)).trans (by omega : p<radix A n))]
  have su : Stable s u 7 := by
    intro j hj; simp only [u,l,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have bu := base_eq base su
  have flag : u.reg (if pos then 1 else 9)=flipBit pos := by cases pos;exact bu.2.2;exact bu.2.1
  obtain ⟨t,ht,b,eb,mb,sb,b6⟩ := plus_run A X Y (dropTape (dropTape w 1) 1) prime
    (flip_lt pos) bu flag u6 u7 ((su 24 (by decide)).trans r24)
  have st := fun j (hj : j<2 ∨ j=9 ∨ 7<j) => (sb j (by omega)).trans (su j hj)
  have br := (st 24 (by decide)).trans r24
  have bd := (st dst (by omega)).trans ptr
  have lt := (v x+applySign (flipBit pos) 1).val_lt.trans (by omega : p<radix A n)
  let z := (b.write (radix A n) 6 (b.reg 6%b.reg 24)).store dst 6
  have mem (j : ℕ) : z.mem j=if j=h+(Propose.enc n x).val then
      (v x+applySign (flipBit pos) 1).val else s.mem j := by
    simp only [z,Data.write,Data.store,show dst≠6 by omega,if_false,if_true,bd,br,b6,Nat.mod_eq_of_lt lt,mb]
    rfl
  refine ⟨1+(1+(t+(1+1))),by omega,z,.seq (.prim _) (.seq (.prim _) (.seq eb
    (.seq (.prim _) (.prim _)))),?_,?_,?_⟩
  · intro j hj;simp only [z,Data.write,Data.store,show j≠6 by omega,if_false];exact st j hj
  · intro j hj;have := (Propose.enc n x).isLt;rw [mem,if_neg (by omega)]
  · intro i
    rw [mem,acc]
    by_cases he : i=x
    · subst i;simp [addTo]
    · have ne : (Propose.enc n i).val≠(Propose.enc n x).val :=
        fun g => he ((Propose.enc n).injective (Fin.ext g))
      simp [ne,addTo,he]

omit [NeZero p] in
theorem seedAddr_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (x : IndexPair n) (isY : Bool) (read : s.reg r=(indexCell n x).val) :
    ∃ z, Exec A X Y w (straight (seedAddr r isY)) s 4 z ∧ z.mem=s.mem ∧ Stable s z 11 ∧
      z.reg 10=mainDest n q+(Propose.enc n (false,col x isY)).val ∧
      z.reg 11=mainDest n q+(Propose.enc n (true,col x isY)).val := by
  have xl := x.1.isLt
  have yl := x.2.isLt
  have xa : x.1.val < radix A n := by omega
  have ya : x.2.val < radix A n := by omega
  have yb : n+x.2.val < radix A n := by omega
  have xc : mainDest n q+x.1.val < radix A n := by omega
  have yc : mainDest n q+(n+x.2.val) < radix A n := by omega
  have xd : mainDest n q+x.1.val+2*n < radix A n := by omega
  have yd : mainDest n q+(n+x.2.val)+2*n < radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj;simp only [seedAddr,calculate,Prim.eval,Data.write,
      show j≠10 by omega,show j≠11 by omega,if_false]
  cases isY <;> simp [seedAddr,calculate,Prim.eval,Data.write,Op.eval,read,loc.base.1,loc.base.2.2,
    loc.d₁,loc.half,Propose.enc_val,col,indexCell_div,indexCell_rem,Nat.mod_eq_of_lt xa,
    Nat.mod_eq_of_lt ya,Nat.mod_eq_of_lt yb,Nat.mod_eq_of_lt xc,Nat.mod_eq_of_lt yc,
    Nat.mod_eq_of_lt xd,Nat.mod_eq_of_lt yd] <;> omega

theorem seedPair_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (isY pos : Bool)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 20, ∃ z, Exec A X Y w (seedPair r isY pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (output G (col x isY) i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l10,l11⟩ := seedAddr_run A X Y w loc fit x isY read
  have bl := base_eq loc.base sl
  have l24 := (sl 24 (by decide)).trans r24
  obtain ⟨t,ht,u,eu,su,mu,au⟩ := seedWord_run A X Y (dropTape w 4) pos bl prime _
    (by decide) l10 l24 (v:=v) (fun i => (congrFun ml _).trans (acc i))
  obtain ⟨k,hk,z,ez,sz,mz,az⟩ := seedWord_run A X Y (dropTape (dropTape w 4) t)
    (!pos) (base_eq bl su) prime _ (by decide : 7<11)
    ((su 11 (by decide)).trans l11) ((su 24 (by decide)).trans l24) au
  refine ⟨4+(t+k),by omega,z,.seq el (.seq eu ez),
    fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sl j hj)),
    fun j hj => (mz j hj).trans ((mu j hj).trans (congrFun ml _)),_,az,?_⟩
  intro i
  unfold dual
  rw [addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _),
    addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _)]
  cases pos <;> simp [output,flipBit,applySign] <;> ring

theorem seedCell_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (pos : Bool) (hi : 11<r)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 40, ∃ z, Exec A X Y w (seedCell r pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (cellRow G x i : ZMod p) := by
  obtain ⟨t,ht,u,eu,su,mu,w₁,a₁,e₁⟩ := seedPair_run A X Y w loc fit prime x false pos read r24 acc G
  obtain ⟨k,hk,z,ez,sz,mz,w₂,a₂,e₂⟩ := seedPair_run A X Y (dropTape w t) (loc.move su (by decide))
    fit prime x true pos ((su r (by omega)).trans read) ((su 24 (by decide)).trans r24) a₁ G
  refine ⟨t+k,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j hj),
    fun j hj => (mz j hj).trans (mu j hj),w₂,a₂,?_⟩
  intro i
  rw [e₂,e₁]
  cases pos <;> simp [cellRow,col,applySign,flipBit] <;> ring

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeedRow
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M p q a : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G B : Vertex n → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedLoad_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q)
    (hn : 200≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n) :
    ∃ z, Exec A X Y w seedLoad s 39 z ∧ z.mem=s.mem ∧ Stable s z 35 ∧
      z.reg 16=(indexCell n (P j)).val ∧ z.reg 17=(indexCell n (Q j)).val ∧ z.reg 24=p := by
  obtain ⟨m,em,sm,mm,_,_,_,addr⟩ := Batch.setup_correct A X Y w (by omega) cap loc.base
  let u := m.write (radix A n) 20 (m.reg 1+m.reg 63)
  have bu := sm.base loc.base
  have hi := (wide_of hn (Nat.zero_le _ : 0≤6*n^2) cap)
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := hi
  have r20 : u.reg 20=1+j.val := by
    have := j.isLt
    simp [u,Data.write,bu.2.1,sm 63 (by decide) (by decide),loc.src,
      Nat.mod_eq_of_lt (by omega : 1+j.val<radix A n)]
  have su : Stable s u 35 := by
    intro i hi; simp only [u,Data.write,if_neg (show i≠20 by omega)]
    exact sm _ (by omega) (by omega)
  have read : Links u tag P Q := by
    intro i
    have mu : u.mem=s.mem := mm
    rw [mu];exact links i
  have ad : Batch.Addr n u := ⟨addr.xs,addr.tags,addr.dest,addr.cells⟩
  obtain ⟨l,el,sl,ml,row⟩ := Batch.load_correct A X Y (dropTape (dropTape w 25) 1)
    (by omega) cap hm hc (base_eq loc.base su) ad read j r20
  have stable : Stable s l 35 := fun i hi => (sl i (by omega)).trans (su i hi)
  have r60 := (stable 60 (by decide)).trans loc.prime
  have r9 := (stable 9 (by decide)).trans loc.base.2.2
  refine ⟨_,.seq em (.seq (.prim (.bin 20 .add 1 63)) (.seq el (.prim (.bin 24 .add 60 9)))),ml.trans mm,?_,row.p,row.qid,?_⟩
  · intro i hi; simp only [Prim.eval,Data.write,if_neg (show i≠24 by omega)];exact stable i hi
  · simp [Prim.eval,Data.write,Op.eval,r60,r9,Nat.mod_eq_of_lt (by omega : p<radix A n)]

variable [NeZero p]
theorem seedRow_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q) (wide : Wide n q (radix A n))
    (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n)
    (blank : ∀ i < slots n q, s.mem (workspace n+i)=0) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 119, ∃ z, Exec A X Y w seedRow s t z ∧ Stable s z 35 ∧
      Frame s z (mainDest n q) (4*n) ∧
      ∃ u : Vertex n → ZMod p, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=(PJ.Row P Q (output G) j i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l16,l17,l24⟩ := seedLoad_run A X Y w j loc prime links wide.1 hm hc cap
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have fit : mainDest n q+4*n<radix A n := by unfold mainDest auxDest workspace;omega
  have init : Weights l (mainDest n q) (Propose.enc n) (fun _ => (0 : ZMod p)) := by
    intro x
    have := (Propose.enc n x).isLt
    rw [ml,show mainDest n q+(Propose.enc n x).val=
      workspace n+(q+1+8*n+(Propose.enc n x).val) by unfold mainDest auxDest;omega]
    rw [blank _ (by unfold slots;omega),ZMod.val_zero]
  have ll := loc.move sl (by decide)
  obtain ⟨t,ht,u,eu,su,mu,v,acc,eq⟩ := seedCell_run A X Y (dropTape w 39)
    ll fit prime (P j) true (by decide) l16 l24 init G
  obtain ⟨k,hk,z,ez,sz,mz,v',acc',eq'⟩ := seedCell_run A X Y (dropTape (dropTape w 39) t)
    (ll.move su (by decide)) fit prime (Q j) false (by decide : 11<17)
    ((su 17 (by decide)).trans l17) ((su 24 (by decide)).trans l24) acc G
  refine ⟨39+(t+k),by omega,z,.seq el (.seq eu ez),
    fun i hi => (sz i (by omega)).trans ((su i (by omega)).trans (sl i hi)),
    fun i hi => (mz i hi).trans ((mu i hi).trans (congrFun ml _)),v',acc',?_⟩
  intro i
  rw [eq',eq]
  simp [dual,cellRow,PJ.Row,applySign,flipBit,sub_eq_add_neg]

set_option maxHeartbeats 750000 in
theorem passes_run {d : ℕ} (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n)
    (aux : Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) B)
    (main : Layer s (101*n^5) (bank q B) G)
    (u : Vertex n → ZMod p) (acc : Weights s (mainDest n q) (Propose.enc n) u)
    (vals : BankWords s.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)))
    (blank₀ : ∀ j < 4*n, s.mem (auxDest n q+4*n+j)=0)
    (blank₁ : ∀ j < 4*n, s.mem (mainDest n q+4*n+j)=0) :
    ∃ t ≤ 520*n+50, ∃ z, Exec A X Y w passes s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ PJ.Vector z (workspace n+1) (dual G u) := by
  obtain ⟨t,ht,x,ex,sx,mx,keep,v,vx,hx⟩ := passBack_run A X Y w false wide loc prime
    (by simp) main vals u acc blank₁
  have f := mx.code wide true
  obtain ⟨k,hk,z,ez,sz,mz,_,v',vz,hz⟩ := passBack_run A X Y (dropTape w t)
    true wide (loc.move sx (by decide)) prime (by intro _;rfl) (aux.move f) vx
    (activeWeights n q v) (asWeights vx) (fun j hj => (keep rfl j hj).trans (blank₀ j hj))
  refine ⟨t+k,by omega,z,.seq ex ez,fun i hi => (sz i hi).trans (sx i hi),mx.trans mz,?_⟩
  intro i
  have hi := i.isLt
  have eq := hx i
  have eq' := hz i
  rw [total_bank] at eq
  rw [total_empty,total_empty] at eq'
  have empty : total n (bank q B) (fun _ => (0:ZMod p)) i=0 := by simp [total]
  rw [empty,zero_add] at eq
  unfold activeWeights at eq'
  rw [eq] at eq'
  rw [show workspace n+1+i.val=workspace n+(i.val+1) by omega,vz _ (by omega),eq']
  rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem base_keep (base : Base n s) (st : Stable s z k) : Base n z :=
  ⟨(st _ (by omega)).trans base.1,(st _ (by omega)).trans base.2.1,(st _ (by omega)).trans base.2.2⟩

theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.UnionDirect
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1800000 in
theorem reverse_at (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 200≤n) (hq : q≤6*n^2) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : n^6<radix A n) (p : ℕ) [NeZero p] (prime : 2*p<radix A n)
    (j : Fin M) (w : ℕ → Fin (radix A n)) (s : Data) (base : Base n s)
    (old : Compiled s tag P Q G) (rp : s.reg 60=p) (rq : s.reg 61=q)
    (a : ℕ) (lo : 20*n^5≤a) (hi : a+q≤30*n^5) (ra : s.reg 62=a) (rd : s.reg 63=j.val) :
    ∃ t ≤ oracleCost n q, ∃ z, Exec A X Y w reverse s t z ∧ Stable s z 79 ∧
      Compiled z tag P Q G ∧ PJ.Protected n s z a q ∧
      PJ.Vector z a (fun k => (PJ.Row P Q (output G) j k : ZMod p)) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide_of hn hq cap
  have wide := wide_of hn hq cap
  have src : a+q≤workspace n := by unfold workspace;omega
  obtain ⟨u,eu,mu,su,lu⟩ := regs_run A X Y w wide base rp rq ra rd
  obtain ⟨t,ht,x,ex,sx,mx,blank⟩ := clean_run A X Y (dropTape w 19) wide lu
  have fx : Scratch s x n q := fun i hi => (mx i hi).trans (congrFun mu _)
  have cx := old.copy (z:=x) (by omega) hm (fun i hi => fx _ (by unfold workspace;omega))
    (fx.code wide true) (fx.code wide false)
  obtain ⟨B,aux,main,links⟩ := cx
  let tape := dropTape (dropTape w 19) t
  have lx := lu.move sx (by decide)
  obtain ⟨k,hk,y,ey,sy,my,v,acc,eq⟩ := seedRow_run A X Y tape j lx prime links wide hm hc cap blank G
  have fy : Scratch x y n q := by
    intro i hi
    apply my
    unfold mainDest auxDest
    unfold slots at hi
    omega
  have vals : BankWords y.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)) := by
    intro i hi
    rw [my _ (by unfold mainDest auxDest;omega),blank _ (by unfold slots;omega),ZMod.val_zero]
  have z₀ (i : ℕ) (hi : i<4*n) : y.mem (auxDest n q+4*n+i)=0 := by
    rw [my _ (by unfold mainDest;omega),
      show auxDest n q+4*n+i=workspace n+(q+1+4*n+i) by unfold auxDest;omega,
      blank _ (by unfold slots;omega)]
  have z₁ (i : ℕ) (hi : i<4*n) : y.mem (mainDest n q+4*n+i)=0 := by
    rw [my _ (by omega),
      show mainDest n q+4*n+i=workspace n+(q+1+12*n+i) by unfold mainDest auxDest;omega,
      blank _ (by unfold slots;omega)]
  have ly := lx.move sy (by decide)
  obtain ⟨r,hr,o,eo,so,mo,val⟩ := passes_run A X Y (dropTape tape k) wide ly prime
    (aux.move (fy.code wide true)) (main.move (fy.code wide false)) v acc vals z₀ z₁
  obtain ⟨b,hb,z,ez,sz,mz,res⟩ := transfer_run A X Y (dropTape (dropTape tape k) r)
    wide (ly.move so (by decide)) true src
    (fun i hi => (val ⟨i,hi⟩).trans_lt ((dual G v _).val_lt.trans (by omega : p<radix A n)))
  have fr := fx.trans (fy.trans mo)
  change Frame o z a q at mz
  refine ⟨19+(t+(k+(r+b))),?_,z,.seq eu (.seq ex (.seq ey (.seq eo ez))),?_,
    reestablish wide hm old lo hi fr mz,protected_by_frame wide fr mz,?_⟩
  · unfold oracleCost
    unfold slots at ht
    omega
  · intro j hj; rw [sz j (by omega),so j (by omega),sy j (by omega),sx j (by omega),su j (by omega)]
  · intro i;exact (res i.val i.isLt).trans ((val i).trans (congrArg ZMod.val (eq i)))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.RawSamples
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M k q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
theorem sampleOps_run (w : ℕ → Fin (radix A n)) {s : Data} (rows : Fin k → Fin M) (hn : 5000≤n)
    (hq : q≤2*n) (hj : k≤n^2) (hm : M≤n^2) (cap : 2*n^10<radix A n)
    (i : Fin k) (base : Base n s) (rq : s.reg 81=q) (ri : s.reg 83=1+i.val)
    (list : s.mem (265*n^5+i.val)=(rows i).val) :
    ∃ z, Exec A X Y w (straight sampleOps) s 14 z ∧ Stable s z 63 ∧ z.mem=s.mem ∧
      z.reg 60=n^10 ∧ z.reg 61=q ∧ z.reg 62=24*n^5+i.val*q ∧
      z.reg 63=(rows i).val := by
  have cap' : n^6<radix A n := (Nat.pow_le_pow_right (by omega : 0<n)
    (by decide : 6≤10)).trans_lt (by omega)
  have tall : 300*n^5<radix A n := (show 300*n^5≤n^6 by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)).trans_lt cap'
  have hh := i.isLt
  have lim : i.val*q≤2*n^3 := (Nat.mul_le_mul (by omega : i.val≤n^2) hq).trans_eq (by ring)
  have hi := (rows i).isLt
  obtain ⟨a,b,c,d,e,f,g⟩ := wide_of (by omega : 200≤n) (show q≤6*n^2 by nlinarith) cap'
  have sub : (1+i.val+radix A n-1)%radix A n=i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : n^10<radix A n := by omega
  have f₅ : q<radix A n := by omega
  have f₆ : 265<radix A n := by omega
  have f₇ : 265*n^5<radix A n := by omega
  have f₈ : 265*n^5+i.val<radix A n := by omega
  have f₉ : (rows i).val<radix A n := by omega
  have f₁₀ : 24<radix A n := by omega
  have f₁₁ : 24*n^5<radix A n := by omega
  have f₁₂ : i.val*q<radix A n := by omega
  have f₁₃ : 24*n^5+i.val*q<radix A n := by omega
  
  refine ⟨_,straight_exec A X Y _ w s,?_,rfl,?_⟩
  · intro j hj; simp only [sampleOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠60 by omega,
      show j≠61 by omega,show j≠62 by omega,show j≠63 by omega,if_false]
  simp (config:={decide:=true}) only [sampleOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,ri,base.1,base.2.1,base.2.2,add_zero,sub,list,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n^5*n^5=n^10 by ring,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt f₁₃,and_self]

set_option maxHeartbeats 1900000 in
theorem rawSamples_run (A : Program) (X Y : Fin n → ℝ)
    (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (rows : Fin k → Fin M)
    (hn : 5000≤n) (hq : q≤2*n) (hj : k≤n^2) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : 2*n^10<radix A n)
    (w : ℕ → Fin (radix A n)) (s : Data) (base : Base n s)
    (old : Compiled s tag P Q G) (out : ∀ i : Fin k, s.mem (265*n^5+i.val)=(rows i).val) (rq : s.reg 81=q)
    (rk : s.reg 142=k) :
    ∃ t ≤ rawSamplesCost n q k, ∃ z, Exec A X Y w rawSamples s t z ∧ Stable s z 139 ∧
      z.reg 81=q ∧ Compiled z tag P Q G ∧ PJ.Protected n s z (24*n^5) (k*q) ∧
      ∀ i : Fin k, ∀ j : Fin q, z.mem (24*n^5+i.val*q+j.val)=
        ((PJ.Row P Q (output G) (rows i) j : ZMod (n^10))).val := by
  have cap' : n^6<radix A n := (Nat.pow_le_pow_right (by omega : 0<n)
    (by decide : 6≤10)).trans_lt (by omega)
  have lim : k*q≤2*n^3 := (Nat.mul_le_mul hj hq).trans_eq (by ring)
  have q' : q≤6*n^2 := by nlinarith
  obtain ⟨a,b,c,d,e,f,g⟩ := wide_of (by omega : 200≤n) q' cap'
  have np : NeZero (n^10) := ⟨by positivity⟩
  let row := fun i => PJ.Row P Q (output G) (rows i)
  let inv (l : ℕ) (u : Data) :=
    (∀ j, j<2 ∨ j=9 ∨ 79<j ∧ j≠83 → u.reg j=s.reg j) ∧
    Compiled u tag P Q G ∧ PJ.Protected n s u (24*n^5) (l*q) ∧
    ∀ i : Fin k, i.val<l → ∀ j : Fin q,
      u.mem (24*n^5+i.val*q+j.val)=((row i j : ZMod (n^10))).val
  let v := s.write (radix A n) 83 1
  have keep {u z : Data} (cu : Compiled u tag P Q G) (mem : z.mem=u.mem) :
      Compiled z tag P Q G := cu.copy (by omega) hm (fun _ _ => congrFun mem _)
        (fun _ _ _ => congrFun mem _) (fun _ _ _ => congrFun mem _)
  have init : inv 0 v := by
    refine ⟨?_,keep old rfl,fun _ _ _ => rfl,fun i hi => by omega⟩
    intro j hj;simp only [v,Data.write,if_neg (show j≠83 by omega)]
  have body (r : ℕ) (hk : r<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 83=1+r) (last : u.reg 142=1+k-1) (one : u.reg 1=1) (iu : inv r u) :
      ∃ t z, Exec A X Y tape (.seq (straight sampleOps) reverse) u t z ∧
        0 ≤ t ∧ t ≤ oracleCost n q+21 ∧ z.reg 83=1+r ∧ z.reg 142=1+k-1 ∧ z.reg 1=1 ∧
        inv (r+1) (z.write (radix A n) 83 (1+r+1)) := by
    obtain ⟨su,cu,mu,arr⟩ := iu
    let i : Fin k := ⟨r,hk⟩
    have size := Nat.mul_le_mul_right q (show r+1≤k from hk)
    rw [Nat.succ_mul] at size
    have list : u.mem (265*n^5+i.val)=(rows i).val := by
      rw [mu _ (by change 265*n^5+r<_ ∨ _;omega)
        (by omega),out i]
    have bu := base_eq (k:=83) base (fun j hj => su j (by omega))
    obtain ⟨x,ex,sx,mx,x60,x61,x62,x63⟩ := sampleOps_run A X Y tape rows hn hq hj hm cap i bu
      ((su 81 (by decide)).trans rq) idx list
    have ik : i.val=r := rfl
    obtain ⟨t,ht,z,ez,sz,cz,mz,post⟩ := reverse_at A X Y tag P Q G (by omega) q' hm hc cap'
      (n^10) cap (rows i) (dropTape tape 14) x (base_eq bu sx)
      (keep cu mx) x60 x61 (24*n^5+r*q) (by omega) (by omega) x62 x63
    have st : Stable u z 79 := fun j hj => (sz j hj).trans (sx j (by omega))
    refine ⟨14+t,z,.seq ex ez,by omega,by omega,(st 83 (by decide)).trans idx,
      (st 142 (by decide)).trans last,(st 1 (by decide)).trans one,?_,keep cz rfl,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠83 by omega)]
      exact (st j (by omega)).trans (su j hj)
    · intro j high low
      rw [show (r+1)*q=r*q+q by ring] at low
      exact (mz j high (by omega)).trans ((congrFun mx _).trans (mu j high (by omega)))
    · intro l hl j
      by_cases eq : l.val=r
      · have li : l=i := Fin.ext eq
        subst l; exact post j
      have bound := Nat.mul_le_mul_right q (show l.val+1≤r by omega)
      rw [Nat.succ_mul] at bound
      have := j.isLt
      exact (mz _ (by omega) (by omega)).trans ((congrFun mx _).trans (arr l (by omega) j))
  obtain ⟨t,z,ez,_,charge,_,_,_,sz,cz,mz,post⟩ :=
    exec_range_bounds (cur:=83) (last:=142) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v (.seq (straight sampleOps) reverse) inv
      (fun _ => 0) (fun _ => oracleCost n q+21) (by decide) (by decide) (by omega)
      (by omega) (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 142 (by decide),rk];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const,show oracleCost n q+21+3=oracleCost n q+24 by omega] at charge
  exact ⟨1+t,by unfold rawSamplesCost;omega,z,.seq (.prim (.const 83 1)) ez,fun j hj => sz j (by omega),
    (sz 81 (by decide)).trans rq,cz,mz,fun i => post i i.isLt⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTime
section
namespace XYSort.RAM.PCols
open Finset BlockDraw
open scoped Classical
variable {n M k : ℕ}
namespace Model
variable (D : Model n M k)
theorem off_eq : D.total=∑ i : Fin D.F.ℓ with D.live (D.id i), D.draws i := by
  simp [total,off]

theorem bound (b : Bounds n D.F) : D.total≤n^2 := by
  rw [D.off_eq]
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans (b.fits.trans (Nat.sub_le _ _))

theorem time_index (i : Fin D.F.ℓ) (h : D.live (D.id i)) (j : Fin (D.draws i)) :
    D.time (D.index i h j)=D.stamp i j := ((D.unique_stamp _).choose_spec i h j rfl).symm

end Model
end XYSort.RAM.PCols
end

-- Solutions.BinTransfer
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {X : RoundTape n}
    {good G G' J : Finset (Fin M)} {Φ : Input n → MixedCoord n M K → ℤ}
theorem System.transfer (s : System P Q D X good G Φ) (sub : G ⊆ G')
    (size : G'.card ≤ 12*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good G' Φ := by
  have gap (x) (j) (h : j ∉ G') := s.gapSupport x j (fun he => h (sub he))
  refine ⟨s.loss,size,s.formulaMass,s.inputCount,?_,s.inputSupport,gap,?_,?_,?_⟩
  · have h₁ := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 2≤50)
    have h₂ : 16*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    rw [Fintype.card_coe]
    have := s.inputCount
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G' i s.inputSupport gap,←compact_mass P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.mass i hi
  · intro i hi j hj
    by_cases h : j.val ∈ G
    · exact s.causal i hi ⟨j.val,h⟩ hj
    · simp [compactGaps,row,fun x => s.gapSupport x j.val h] at hj
  · intro i hi a
    rw [compact_identity P Q Φ _ G' i s.inputSupport gap,
      ←compact_identity P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.identity i hi a

theorem System.addPivots (s : System P Q D X good G Φ) (old : G.card ≤ 10*n)
    (pivots : J.card ≤ 2*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good (G ∪ J) Φ :=
  s.transfer subset_union_left ((card_union_le _ _).trans (by omega)) hn hs

end XYSort.Cross
end

-- Solutions.ColNames
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    (L : Bins.Layout (Bins.enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b))
variable (sub : J⊆F)
theorem pidx_time (j : J) : Bins.enumTimes F (pidx sub j)=j.val :=
  (indexed sub j).choose_spec

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColOrder
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
local notation "E" => (event L rep J C)
local notation "Cols" => (allCols L rep J C)
theorem Numbered.pivot {sub : J⊆F} {e : Order (Bins.plan L α w rep r) n} (h : Numbered n s L sub e) (b : ℕ) (j : J)
    (x : (B).cols (Hpar n) digitRounds b) (hx : x.val=Sum.inl j) :
    s.mem (pivotAddress n (pidx sub j).val)=(e b x).val+1 := by
  have a := h b x
  have eq : name L sub x.val=(pidx sub j,0) := congrArg (name L sub) hx
  rw [eq] at a
  exact a

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColPhysical
section
namespace XYSort.RAM.Cut.Columns
open Blocks MS Finset Filter
variable {M k : ℕ} {G : Type} {good : Finset (Fin M)}
    (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n)
theorem physical_eq (i : Fin k) (j : Fin (R.m i)) (x : Fin (A.cols (Hpar n) digitRounds (R.id i)).card) :
    (physical n A c R e).F i j x =
    A.coeff (Hpar n) digitRounds c (R.row i j) ((e (R.id i)).symm x).val := by
  let a := A.index (Hpar n) digitRounds (R.id i)
  change A.coeff _ _ c _ (a.symm (a ((e (R.id i)).symm x))).val=_
  rw [Equiv.symm_apply_apply]

end XYSort.RAM.Cut.Columns
end

-- Solutions.PColData
section
namespace XYSort.RAM.PCols
open MS BlockDraw Finset Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
structure Space (D : Model n M k) (R : ℕ) : Prop where
  hn : 5000≤n
  rows : M≤n^2
  pivots : k≤n^2
  small : 5000*n^2≤n^4
  high : 100*n^4≤n^5
  rad : 500*n^5<R
  bounds : Bounds n D.F
  ids : ∀ i, D.id i<n^2
  bin : ∀ j, D.bin j<n^2
  block : ∀ j, D.block j<n^2
  rank : ∀ j, D.rank j<n^2
  column : ∀ j, D.column j+1<R

structure Located (s : Data) (D : Model n M k) : Prop where
  event : ∀ j : Fin k, s.mem (29*n^5+j.val)=(D.event j).val
  bins : ∀ j, s.mem (223*n^5+(D.event j).val)=D.bin j
  id : ∀ j, s.mem (243*n^5+D.bin j)=D.block j
  rank : ∀ j, s.mem (217*n^5+(D.event j).val)=1+D.rank j
  ptr : ∀ j, s.mem (219*n^5+D.rank j)=Bins.record n (D.rank j)
  col : ∀ j, s.mem (Columns.pivotAddress n (D.rank j))=D.column j+1

structure Samples (s : Data) (D : Model n M k) : Prop where
  id : ∀ i : Fin D.F.ℓ, s.mem (aid n i.val)=D.id i
  calls : ∀ i, Produced D.y s i
  atRow : ∀ i (j : Fin (D.F.m i)), s.mem (elt n (D.id i) j.val)=(D.F.row i j).val

def Seen (s : Data) (D : Model n M k) (v : ℕ) :=
  (∀ x<n^2, s.mem (mark n x) = if ∃ j : Fin k, j.val<v ∧ D.block j=x then 1 else 0) ∧
  (∀ j : Fin k, j.val<v → s.mem (col n j.val)=D.column j+1 ∧ s.mem (block n j.val)=D.block j)

def Packed (s : Data) (D : Model n M k) (v : ℕ) :=
  (∀ i : Fin D.F.ℓ, i.val<v → s.mem (dir n i.val)=if ∃ j, D.block j=D.id i then 1+D.off i.val else 0) ∧
  ∀ i : Fin D.F.ℓ, i.val<v → D.live (D.id i) → ∀ j : Fin (D.draws i), s.mem (listAddr n (D.off i.val+j.val))=(D.stamp i j).val

theorem Space.top (sp : Space D R) : n^2+1<n^4 := by
  have := sp.small
  have : 0<n^2 := Nat.pow_pos (by have := sp.hn;omega)
  omega

theorem Space.place (sp : Space D R) (j : Fin k) :
    Bins.record n (D.rank j)+1<215*n^5 := by
  have h := sp.high
  have s := sp.small
  have r := sp.rank j
  have u := Nat.mul_le_mul_right (D.rank j) (show Bins.stride≤5000 by decide)
  unfold Bins.record
  omega

theorem Space.row (sp : Space D R) (i : Fin D.F.ℓ) (j : Fin (D.F.m i)) :
    D.id i*n^2+j.val<n^4 := by
  have lim := Nat.mul_le_mul_right (n^2) (show D.id i+1≤n^2 from sp.ids i)
  rw [Nat.succ_mul,←pow_add,show 2+2=4 by decide] at lim
  have := sp.bounds.rows i
  omega

theorem Located.move (h : Located s D) (sp : Space D R)
    (m : ∀ j<260*n^5, z.mem j=s.mem j) : Located z D := by
  have r := sp.rows
  have p := sp.pivots
  have small := sp.small
  have high := sp.high
  constructor
  · intro j;rw [m _ (by omega),h.event]
  · intro j;rw [m _ (by omega),h.bins]
  · intro j;have := sp.bin j;rw [m _ (by omega),h.id]
  · intro j;rw [m _ (by omega),h.rank]
  · intro j;have := sp.rank j;rw [m _ (by omega),h.ptr]
  · intro j;have := sp.place j;rw [m _ (by unfold Columns.pivotAddress;omega),h.col]

theorem Samples.move (h : Samples s D) (sp : Space D R)
    (m : ∀ j<260*n^5, z.mem j=s.mem j) : Samples z D := by
  have num := sp.bounds.num
  have small := sp.small
  have high := sp.high
  have cap := cap_bound n
  constructor
  · intro i;rw [m _ (by unfold aid;omega),h.id]
  · intro i
    obtain ⟨a,b,c⟩ := h.calls i
    have u := sp.bounds.endpos i
    refine ⟨(m _ (by unfold out;omega)).trans a,(m _ (by unfold lens out;omega)).trans b,?_⟩
    intro j;have hlt : j.val < count n D.F i := j.isLt
    exact (m _ (by unfold pool out;omega)).trans (c j)
  · intro i j
    have := sp.row i j
    rw [m _ (by unfold elt;omega),h.atRow]

end XYSort.RAM.PCols
end

-- Solutions.GramChron
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem gs_restrict (f : Fin k → E) {i : ℕ} (hi : i≤k) (a : Fin i) :
    gramSchmidt ℝ (f ∘ Fin.castLE hi) a = gramSchmidt ℝ f (Fin.castLE hi a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [gramSchmidt_def,gramSchmidt_def]
    apply congrArg (f (Fin.castLE hi a) - ·)
    refine sum_bij (fun b _ => Fin.castLE hi b) (fun b hb => mem_Iio.mpr (show b < a from mem_Iio.mp hb))
      (fun b _ c _ he => Fin.ext (congrArg (@Fin.val k) he)) ?_ ?_
    · intro b hb
      have lt : b.val < a.val := (show b < Fin.castLE hi a from mem_Iio.mp hb)
      exact ⟨⟨b.val,lt.trans a.isLt⟩,mem_Iio.mpr lt,rfl⟩
    · intro b hb
      rw [ih b (mem_Iio.mp hb)]
      rfl

theorem delta_eq (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : ℕ) (hi : i≤k) :
    (delta g e i hi : ℝ) =
      (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖)^2 := by
  let Z := Matrix.of fun a b : Fin i =>
    ∑ j, g (e (Fin.castLE hi a)) j * g (e (Fin.castLE hi b)) j
  have mat : (Int.castRingHom ℝ).mapMatrix Z = gram ℝ (euclid g e ∘ Fin.castLE hi) := by
    ext a b
    rw [gram_apply,Function.comp_apply,Function.comp_apply,euclid,euclid,PivotBasis.euclid_inner]
    simp [Z,ratRows]
  have eq : (delta g e i hi : ℝ) = (gram ℝ (euclid g e ∘ Fin.castLE hi)).det :=
    ((Int.castRingHom ℝ).map_det Z).trans (congrArg Matrix.det mat)
  rw [eq,gram_det_product]
  simp only [gs_restrict]

theorem delta_zero (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) :
    delta g e 0 (Nat.zero_le _) = 1 := by simp [delta]

theorem delta_step (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (j : Fin k) :
    (delta g e (j.val+1) j.isLt : ℝ) =
      (delta g e j.val j.isLt.le : ℝ) * ‖gramSchmidt ℝ (euclid g e) j‖^2 := by
  rw [delta_eq,delta_eq,Fin.prod_univ_castSucc,mul_pow]
  rfl

theorem delta_pos {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    0 < delta g e i hi := by
  have pos : 0 < (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖) :=
    prod_pos (fun j _ => norm_pos_iff.mpr (gramSchmidt_ne_zero _ ind))
  have : 0 < (delta g e i hi : ℝ) := by rw [delta_eq]; positivity
  exact_mod_cast this

end XYSort.RAM.Gram
end

-- Solutions.GramBits
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
theorem bits_range (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    (2:ℝ)^bits g e i hi ≤ (delta g e i hi : ℝ) ∧
      (delta g e i hi : ℝ) < 2^(bits g e i hi+1) := by
  have pos := delta_pos ind i hi
  have h := Nat.pow_log_le_self 2 (show (delta g e i hi).toNat ≠ 0 by omega)
  have a := Nat.lt_pow_succ_log_self (by decide : 1<2) (delta g e i hi).toNat
  have eq : ((delta g e i hi).toNat : ℝ) = (delta g e i hi : ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  rw [←eq]
  unfold bits
  exact_mod_cast And.intro h a

theorem pow_ell (n : ℕ) : (n:ℝ) ≤ 2^ell n := by
  exact_mod_cast ((show n≤2*n by omega).trans (Nat.le_pow_clog (by decide : 1<2) _))

theorem bits_step (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : Fin k) :
    bits g e (i.val+1) i.isLt ≤ bits g e i.val i.isLt.le+10*ell n := by
  have gs : ‖gramSchmidt ℝ (euclid g e) i‖ ≤ (n:ℝ)^5 := by
    have h := gs_distance _ ind i 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans (bound i)
  have size : ‖gramSchmidt ℝ (euclid g e) i‖^2 ≤ 2^(10*ell n) := calc
    _ ≤ ((2:ℝ)^ell n)^(5*2) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (gs.trans
        (pow_le_pow_left₀ (by positivity) (pow_ell _) _)) _
    _ = _ := by rw [←pow_mul,mul_comm (ell n)]
  have lt : (2:ℝ)^bits g e (i.val+1) i.isLt <
      2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := calc
    _ ≤ (delta g e (i.val+1) i.isLt : ℝ) := (bits_range ind _ _).1
    _ = _ := delta_step g e i
    _ ≤ _ := mul_le_mul_of_nonneg_left size (by exact_mod_cast (delta_pos ind i.val i.isLt.le).le)
    _ < 2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := by
      rw [pow_add]
      exact mul_lt_mul_of_pos_right (bits_range ind _ _).2 (by positivity)
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp lt
  omega

theorem bits_bound (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : ℕ) (hi : i≤k) :
    bits g e i hi ≤ i*(10*ell n) := by
  induction i with
  | zero => simp [bits,delta_zero]
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (bits_step ind bound ⟨i,hi⟩).trans (Nat.add_le_add_right (ih (by omega)) _)

end XYSort.RAM.Gram
end

-- Solutions.GramBudget
section
namespace XYSort.RAM.Gram
open Blocks Finset InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem data (basis : PivotBasis (ratRows g) good J α) (hn : 0<n)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    LinearIndependent ℝ (euclid g (J.orderEmbOfFin rfl)) ∧
    (∀ i, ‖euclid g (J.orderEmbOfFin rfl) i‖ ≤ (n:ℝ)^5) ∧
    (∀ i ∈ good, ‖PivotBasis.euclid q (ratRows g i)‖ ≤ (n:ℝ)^5) := by
  obtain ⟨row,ind,_⟩ := basis.euclid_data hn (fun t ht => ⟨g t,fun _ => rfl,hg t ht⟩)
  exact ⟨ind.comp (J.orderIsoOfFin rfl) (J.orderIsoOfFin rfl).injective,
    fun i => row _ (basis.subset (J.orderEmbOfFin_mem rfl i)),row⟩

end XYSort.RAM.Gram
end

-- Solutions.PColCount
section
namespace XYSort.RAM.PCols
open Blocks Finset BlockDraw
open scoped Classical
variable {M k n q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
  {g : Fin M → Fin q → ℤ} {good : Finset (Fin M)} {time : G → Fin M} {c : Fin M → G → ℤ}
theorem weight_pos (v : Valid A n (Hpar n) (digitDepth n) digitRounds good time g c)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    (hw : A.w=Gram.weights n g A.P) (j : A.P) : 0 < A.W (A.bin j) := by
  obtain ⟨ind,b,_⟩ := Gram.data v.basis hn mass
  have a := Gram.bits_step ind b ((A.P.orderIsoOfFin rfl).symm j)
  have p : 0 < A.w j := by
    rw [hw];unfold Gram.weights Gram.weight;omega
  have eq : extendWeight A.w j.val=A.w j := dif_pos j.property
  exact (eq.symm ▸ p : 0 < extendWeight A.w j.val).trans_le
    (single_le_sum (f:=extendWeight A.w) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨j.property,rfl⟩))

theorem same_end {a b : ℕ} {C : Finset ℕ} (ha : a<A.N) (hb : b<A.N) :
    blockNo C a=blockNo C b ↔ blockOf A.N C a=blockOf A.N C b := by
  rcases le_total a b with h|h
  · exact blockNo_iff_blockOf h hb
  · exact (eq_comm.trans (blockNo_iff_blockOf h ha)).trans eq_comm

local notation "H" => (Hpar n)
local notation "C" => (A.cuts H)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
theorem live_bins (v : V) (wt : ∀ j : A.P, 0<A.W (A.bin j))
    (S : Finset (Fin k)) (id : Fin k → ℕ) (inj : Function.Injective id)
    (live : ∀ i ∈ S, ∃ j : A.P, A.block H j=id i) :
    ∑ i ∈ S, (A.bins H (id i)).card ≤ 9*(q*(5*ell n+3))*H := by
  let e := fun i => if h : i ∈ S then blockOf A.N C (A.bin (live i h).choose) else 0
  let a := fun i => blockStart A.N C (e i)
  have hx (i) (hi : i ∈ S) :
      e i ∈ blockEnds A.N C ∧ (∃ b ∈ Ico (a i) (e i), 0<A.W b) ∧
      ∀ b, b<A.N → (blockNo C b=id i ↔ blockOf A.N C b=e i) := by
    let j := (live i hi).choose
    have jb := v.rowBin _ (v.basis.subset j.property)
    have eq : e i=blockOf A.N C (A.bin j) := dif_pos hi
    have mem := blockOf_mem C jb
    refine ⟨eq.symm ▸ mem.1,⟨A.bin j,?_,wt j⟩,?_⟩
    · unfold a;rw [eq]; exact mem.2
    intro b hb
    rw [eq,←same_end hb jb]
    exact iff_of_eq (congrArg (fun z => blockNo C b=z) (live i hi).choose_spec.symm)
  have dis : (S : Set (Fin k)).PairwiseDisjoint fun i => Ico (a i) (e i) := by
    intro i hi l hl ne
    apply block_disjoint _ _ (hx i hi).1 (hx l hl).1
    intro eq
    let j := (live i hi).choose
    have jb := v.rowBin _ (v.basis.subset j.property)
    exact ne (inj ((live i hi).choose_spec.symm.trans (((hx l hl).2.2 _ jb).mpr
      (((hx i hi).2.2 _ jb).mp (live i hi).choose_spec |>.trans eq))))
  calc
    _ ≤ ∑ i ∈ S, (e i-a i) := by
      apply sum_le_sum
      intro i hi
      rw [←Nat.card_Ico,←card_image_of_injective _ Fin.val_injective]
      apply card_le_card
      intro b hb
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
      have eq := ((hx i hi).2.2 _ u.isLt).mp (mem_filter.mp hu).2
      have mem := (blockOf_mem C u.isLt).2
      rwa [eq] at mem
    _ ≤ (9*∑ b ∈ range A.N, A.W b)*H := pivot_total_length S a e v.residue
      (fun i hi => (mem_blockEnds.mp (hx i hi).1).1) dis (fun i hi => (hx i hi).2.1)
      (fun i hi => (block_membership (hx i hi).1).2.2.2.2)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 v.weights)

theorem live_count (v : V) (wt : ∀ j : A.P, 0<A.W (A.bin j))
    (S : Finset (Fin k)) (id : Fin k → ℕ) (inj : Function.Injective id)
    (live : ∀ i ∈ S, ∃ j : A.P, A.block H j=id i) :
    ∑ i ∈ S, blockSampleCount n (A.cols H digitRounds (id i)).card H ≤ liveLimit n q := by
  have dis : (S : Set (Fin k)).PairwiseDisjoint fun i => A.pivots H (id i) := by
    intro i _ l _ ne
    exact disjoint_left.mpr fun j hj h =>
      ne (inj (((mem_filter.mp hj).2).symm.trans (mem_filter.mp h).2))
  have piv : ∑ i ∈ S, (A.pivots H (id i)).card ≤ q := by
    rw [←card_biUnion dis]
    apply le_trans _ v.basis.size
    simpa using card_le_univ (S.biUnion fun i => A.pivots H (id i))
  unfold blockSampleCount liveLimit
  rw [←sum_mul,←sum_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ S, ((A.pivots H (id i)).card + (A.bins H (id i)).card * (digitRounds*2^digitDepth n)) := by
      refine sum_le_sum fun i _ => (A.cols_card H _ _ v.repCount).trans (Nat.add_le_add_left ?_ _)
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul]
      exact Nat.add_le_add piv (Nat.mul_le_mul_right _ (live_bins v wt S id inj live))

end XYSort.RAM.PCols
end

-- Solutions.PColModel
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {n M k q : ℕ} {G : Type} {good : Finset (Fin M)}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {y : (physical n A c R e).Tape n}
    {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
theorem model_samples {s : Data} (part : PartitionAt s n R)
    (calls : ∀ i, Produced y s i) : Samples s D :=
  ⟨part.ids,calls,part.atRow⟩

theorem model_good (t : Fin (D).total) : (D).time t ∈ good := by
  obtain ⟨i,h,j,rfl⟩ := (D).covered t
  rw [Model.time_index]
  exact (mem_sdiff.mp (R.mem i (y i j))).1

theorem model_columns (i : Fin k) (j : Fin A.P.card) (same : (D).block j=R.id i) :
    ∃ x : Fin ((D).F.q i), x.val=(D).column j ∧
      ((e (R.id i)).symm x).val=Sum.inl (A.P.orderIsoOfFin rfl j) := by
  suffices ∀ b, (D).block j=b → ∃ x : Fin (A.cols (Hpar n) digitRounds b).card,
      x.val=(D).column j ∧ ((e b).symm x).val=Sum.inl (A.P.orderIsoOfFin rfl j) from this _ same
  rintro _ rfl
  let a := pkey n A (A.P.orderIsoOfFin rfl j)
  refine ⟨e _ a,rfl,?_⟩
  erw [Equiv.symm_apply_apply]
  rfl

variable [Fintype G] {g : Fin M → Fin q → ℤ} {time : G → Fin M}
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
theorem model_entry (v : V) (i : Fin k) (j : Fin A.P.card) (same : (D).block j=R.id i)
    (x : Fin ((D).F.q i)) (hx : x.val=(D).column j) (a : Fin (R.m i)) :
    ((D).F.F i a x : ℝ) = (A.α (R.row i a) ((D).event j) : ℝ) := by
  obtain ⟨l,eq,col⟩ := model_columns (y:=y) (rank:=rank) i j same
  have : x=l := Fin.ext (hx.trans eq.symm)
  subst x
  change ((physical n A c R e).F i a l : ℝ)=_
  erw [physical_eq,col]
  exact Plan.pivot_entry v ((R.label i a).trans same.symm)

theorem model_total (v : V) (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    (hw : A.w=Gram.weights n g A.P) : (D).total≤liveLimit n q := by
  rw [Model.off_eq]
  refine live_count v (weight_pos v hn mass hw) _ R.id R.inj ?_
  intro i hi
  obtain ⟨j,e⟩ := (mem_filter.mp hi).2
  exact ⟨A.P.orderIsoOfFin rfl j,e⟩

end XYSort.RAM.PCols
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
def RawMatrix (s : Data) (a p : ℕ) (A : Matrix (Fin k) (Fin q) ℤ) :=
  ∀ i j, s.mem (a+i.val*q+j.val)=(A i j : ZMod p).val

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramBit
section
namespace XYSort.RAM.PJ.GP
open FP
variable {p Q b l : ℕ} {x : ℤ}
def bitDigit (Q l : ℕ) (x : ℤ) := res Q x / 2^l % 2

theorem bit_eq (x : ℤ) (h : l<Q) : bitDigit Q l x=res 1 (x/2^l) := by
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix x h]
  exact res_shift x l 1

theorem leading (x : ℤ) (h : l<Q) (low : l<b) : bitDigit Q l (2^b*x)=0 := by
  have eq : res (l+1) (2^b*x)=0 := by
    have dv : (2:ℤ)^(l+1) ∣ 2^b*x := dvd_mul_of_dvd_left (pow_dvd_pow _ low) _
    rw [res,Int.emod_eq_zero_of_dvd dv]
    rfl
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix _ h,eq,Nat.zero_div]

theorem upper (x : ℤ) (h : l<Q) (hi : b≤l) :
    bitDigit Q l (2^b*x) = res 1 (x/2^(l-b)) := by
  have eq : (2:ℤ)^l=2^b*2^(l-b) := by rw [←pow_add,Nat.add_sub_of_le hi]
  rw [bit_eq _ h,eq,Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem digit_pos (m j : ℕ) : res 1 (↑m / 2^j)= (m >>> j)%2 := by
  rw [show (2:ℤ)^j=↑((2:ℕ)^j) by simp,←Int.natCast_ediv,res_cast,pow_one,Nat.shiftRight_eq_div_pow]

theorem digit_neg (m j : ℕ) : res 1 (Int.negSucc m / 2^j)= ((m >>> j)+1)%2 := by
  rw [Int.negSucc_ediv m (by positivity),show (2:ℤ)^j=↑((2:ℕ)^j) by simp,
    
    Nat.shiftRight_eq_div_pow,res,pow_one]
  change (-((m:ℤ)/↑((2:ℕ)^j)+1)%2).toNat=_
  rw [←Int.natCast_ediv]
  omega

variable [NeZero p]
def signWord (u p : ℕ) := (u+u)/p

def magWord (u p : ℕ) := if 1≤signWord u p then p-1-u else u

theorem split_signed (h : 2*x.natAbs < p) :
    let u := (x : ZMod p).val
    (signWord u p=0 ∧ x=(magWord u p : ℤ)) ∨
      (signWord u p=1 ∧ x=Int.negSucc (magWord u p)) := by
  intro u
  have e : (u:ℤ)=x%p := ZMod.val_intCast _
  by_cases pos : 0≤x
  · rw [Int.emod_eq_of_lt pos (by omega)] at e
    have d : signWord u p=0 := Nat.div_eq_of_lt (by omega)
    exact .inl ⟨d,by rw [magWord,d,if_neg (by decide)];omega⟩
  · rw [←Int.add_emod_right x p,Int.emod_eq_of_lt (by omega) (by omega)] at e
    have d : signWord u p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact .inr ⟨d,by rw [magWord,d,if_pos le_rfl];omega⟩

theorem decode_digit (h : 2*x.natAbs<p) (hl : l<Q) (hi : b≤l) :
    let u := (x : ZMod p).val
    ((magWord u p >>> (l-b))+signWord u p)%2=bitDigit Q l (2^b*x) := by
  intro u
  rw [upper x hl hi]
  rcases split_signed h with ⟨d,e⟩|⟨d,e⟩
  · change signWord u p=0 at d
    rw [d,add_zero,←digit_pos,e.symm]
  · change signWord u p=1 at d
    rw [d,←digit_neg,e.symm]

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramSign
section
namespace XYSort.RAM.PJ.GP
open FP MS
variable {n p Q a c l r b : ℕ} {x : ℤ} {s z : Data}
def Steady (s z : Data) := ∀ j, j<4 ∨ j=9 ∨ 10<j → z.reg j=s.reg j

theorem Steady.trans {v : Data} (h : Steady s v) (g : Steady v z) : Steady s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Steady.st (h : Steady s z) : Stable s z 21 := fun j hj => h _ (by omega)

theorem sub_exact {m u N : ℕ} (h : u≤m) (lt : m<N) : (m+N-u)%N=m-u := by
  rw [show m+N-u=m-u+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable [NeZero p] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem read_run (space : 2*p+2<radix U n) (fit : a+c<radix U n) (lt : l<radix U n)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q) (ra : s.reg 29=a)
    (div : s.reg 2/Q=c) (rem : s.reg 2%Q=l) (read : s.mem (a+c)=(x : ZMod p).val) :
    let t := (x : ZMod p).val
    ∃ z, Exec U X Y tape readCmd s 9 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 6=l ∧ z.reg 8=magWord t p ∧ z.reg 10=signWord t p := by
  intro t
  have le : t<p := ZMod.val_lt _
  let v := calculate U X Y tape s readOps
  have ev : Exec U X Y tape (straight readOps) s 6 v := straight_exec U X Y _ _ _
  have sv : Steady s v := by
    intro j hj
    simp only [v,readOps,calculate,Prim.eval,Data.write,if_neg (show j≠6 by omega),
      if_neg (show j≠7 by omega),if_neg (show j≠10 by omega)]
  have sign : (t+t)/p<radix U n := (Nat.div_le_self _ _).trans_lt (by omega)
  have registers : v.reg 6=l ∧ v.reg 7=t ∧ v.reg 10=signWord t p := by
    change s.mem (a+c)=t at read
    simp (config:={decide:=true}) only [v,readOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,rQ,ra,div,rem,rp,read,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (show c<radix U n by omega),
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt (show t<radix U n by omega),
      Nat.mod_eq_of_lt (show t+t<radix U n by omega),Nat.mod_eq_of_lt sign,signWord,and_self]
  obtain ⟨r6,r7,r10⟩ := registers
  have one := (sv 1 (by decide)).trans base.2.1
  by_cases neg : 1≤signWord t p
  · let z := calculate U X Y (dropTape (dropTape tape 6) 1) v invertOps
    have ez : Exec U X Y (dropTape (dropTape tape 6) 1) (straight invertOps) v 2 z :=
      straight_exec U X Y _ _ _
    have sz : Steady v z := by
      intro j hj
      simp only [z,invertOps,calculate,Prim.eval,Data.write,if_neg (show j≠8 by omega)]
    refine ⟨z,.seq ev (.ifTrue (by omega) ez),rfl,sv.trans sz,r6,?_,r10⟩
    simp (config:={decide:=true}) only [z,invertOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,(sv _ (by decide)).trans rp,r7,one,magWord,if_pos neg,
      sub_exact (N:=radix U n) (show 1≤p by omega) (by omega),sub_exact (N:=radix U n) (show t≤p-1 by omega) (by omega)]
  · refine ⟨_,.seq ev (.ifFalse (by omega) (.prim (.bin 8 .add 7 9))),rfl,?_,r6,?_,r10⟩
    · intro j hj
      exact (show (v.write (radix U n) 8 (v.reg 7+v.reg 9)).reg j=v.reg j from if_neg (by omega)).trans
        (sv _ hj)
    · change (v.reg 7+v.reg 9)%radix U n=_
      rw [r7,sv _ (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),magWord,if_neg neg]

set_option maxHeartbeats 900000 in
theorem shift_run (space : 2*p+2<radix U n) (lt : l<radix U n)
    (hl : l<Q) (h : 2*x.natAbs<p) (r6 : s.reg 6=l) (r30 : s.reg 30=b)
    (r8 : s.reg 8=magWord (x : ZMod p).val p) (r10 : s.reg 10=signWord (x : ZMod p).val p) :
    ∃ z, Exec U X Y tape shiftCmd s 6 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 4=bitDigit Q l (2^b*x) := by
  by_cases hi : b≤l
  · refine ⟨_,.ifTrue (by omega) (straight_exec U X Y upperOps _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [upperOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
        if_neg (show j≠5 by omega),if_neg (show j≠6 by omega)]
    let t := (x : ZMod p).val
    have le : t<p := ZMod.val_lt _
    have sign : signWord t p≤1 := by rcases split_signed h with ⟨d,_⟩|⟨d,_⟩ <;> exact d.le.trans (by decide)
    have mag : magWord t p≤p := by unfold magWord;split <;> omega
    have shift := (Nat.shiftRight_le (magWord t p) (l-b)).trans mag
    have sm : (magWord t p >>> (l-b))+signWord t p<radix U n := by omega
    have fit : ((magWord t p >>> (l-b))+signWord t p)%2<radix U n := (Nat.mod_le _ _).trans_lt sm
    change s.reg 8=magWord t p at r8
    change s.reg 10=signWord t p at r10
    simp (config:={decide:=true}) only [upperOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r6,r30,r8,r10,sub_exact hi lt,Nat.mod_eq_of_lt (shift.trans_lt (show p<radix U n by omega)),
      Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt fit]
    exact decode_digit h hl hi
  · refine ⟨_,.ifFalse (by omega) (straight_exec U X Y zeros _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [zeros,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · exact (Nat.zero_mod _).trans (leading x hl (by omega)).symm

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramEncode
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b L k q : ℕ} [NeZero p]
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem encode_flat (f : Fin L → ℤ) (small : ∀ t, 2*(f t).natAbs<p)
    (pos : 0<L) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+L≤d) (fd : d+L*Q<radix U n)
    (raw : ∀ i, s.mem (a+i.val)=(f i : ZMod p).val)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q)
    (rl : s.reg 27=L*Q) (rd : s.reg 28=d) (ra : s.reg 29=a) (rb : s.reg 30=b) :
    ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ i : Fin L, Code z Q (d+i.val*Q) (2^b*f i) := by
  let out (t : Fin (L*Q)) :=
    bitDigit Q (finProdFinEquiv.symm t).2.val (2^b*f (finProdFinEquiv.symm t).1)
  suffices ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ t : Fin (L*Q), z.mem (d+t.val)=out t by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    refine ⟨z,ez,sz,fz,fun i j hj => ?_⟩
    have e := oz (finProdFinEquiv (i,⟨j,hj⟩))
    unfold out at e
    rw [Equiv.symm_apply_apply] at e
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (Q*i.val)]
    exact e
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base (Nat.mul_pos pos width) fd rl rd
  intro t w τ cur sw fw
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : w.reg 2/Q=i.val := by rw [cur];rfl
  have rem : w.reg 2%Q=j.val := by rw [cur];rfl
  have fk : Q<radix U n := (Nat.le_mul_of_pos_left Q pos).trans_lt ((Nat.le_add_left _ _).trans_lt fd)
  have read : w.mem (a+i.val)=(f i : ZMod p).val := (fw _ (by omega)).trans (raw _)
  obtain ⟨v,ev,mv,sv,r6,r8,r10⟩ := read_run U X Y τ w space (by omega : a+i.val<radix U n) (j.isLt.trans fk)
    (base_keep base sw) ((sw _ (by decide)).trans rp) ((sw _ (by decide)).trans rQ)
    ((sw _ (by decide)).trans ra) div rem read
  obtain ⟨z,ez,mz,sz,r4⟩ := shift_run U X Y (dropTape τ 9) v space (j.isLt.trans fk) j.isLt
    (small i) r6 ((sv _ (by decide)).trans ((sw _ (by decide)).trans rb)) r8 r10
  have st := sv.trans sz
  exact ⟨z,.seq ev ez,mz.trans mv,st.st,(st _ (by decide)).trans cur,st _ (by decide),r4⟩

theorem encode_run (A : Matrix (Fin k) (Fin q) ℤ) (small : ∀ i j, 2*(A i j).natAbs<p)
    (pos : 0<k*q) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+k*q≤d) (fd : d+k*q*Q<radix U n) (raw : RawMatrix s a p A)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q)
    (rl : s.reg 27=k*q*Q) (rd : s.reg 28=d) (ra : s.reg 29=a) (rb : s.reg 30=b) :
    ∃ z, Exec U X Y tape encode s (encodeTime (k*q) Q) z ∧ Stable s z 21 ∧ Frame s z d (k*q*Q) ∧
      Rect z Q d (q*Q) Q (A.map (fun x => x*2^b)) := by
  let f (t : Fin (k*q)) := A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have flat (i : Fin (k*q)) : s.mem (a+i.val)=(f i : ZMod p).val := by
    have e := raw (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    change (finProdFinEquiv.symm i).2.val+q*(finProdFinEquiv.symm i).1.val=i.val at eq
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (q*_ ),eq] at e
    exact e
  obtain ⟨z,ez,sz,fz,oz⟩ := encode_flat U X Y tape s f (fun _ => small _ _) pos width space
    fa fd flat base rp rQ rl rd ra rb
  refine ⟨z,ez,sz,fz,fun i j => ?_⟩
  have e := oz (finProdFinEquiv (i,j))
  unfold f at e
  rw [Equiv.symm_apply_apply,mul_comm ((2:ℤ)^b)] at e
  rw [show d+i.val*(q*Q)+j.val*Q=d+(j.val+q*i.val)*Q by ring]
  exact e

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramMarshal
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b k q N src len dst shift : ℕ} [NeZero p] {s z : Data}
def Preset (s z : Data) :=
  ∀ j, (j<2 ∨ j=9 ∨ 21<j) → (j<27 ∨ 30<j) → z.reg j=s.reg j

omit [NeZero p] in
theorem Preset.st (h : Preset s z) : Stable s z 30 := fun j hj => h j (by omega) (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem marshal_run (A : Matrix (Fin k) (Fin q) ℤ) (small : ∀ i j, 2*(A i j).natAbs<p)
    (pos : 0<k*q) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+k*q≤d) (fd : d+k*q*Q<radix U n) (prec : b<Q) (raw : RawMatrix s a p A)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q) (rk : s.reg 141=k)
    (rs : s.reg src=a) (rl : s.reg len=q) (rd : s.reg dst=d) (rb : s.reg shift=b)
    (hs : src<27) (hd : 30<dst) (hb : shift<27 ∨ 30<shift) :
    ∃ z, Exec U X Y tape (marshal src len dst shift) s (marshalTime k q Q) z ∧
      Preset s z ∧ Frame s z d (k*q*Q) ∧ Rect z Q d (q*Q) Q (A.map (fun x => x*2^b)) := by
  let v := calculate U X Y tape s (marshalOps src len dst shift)
  have ev : Exec U X Y tape (straight (marshalOps src len dst shift)) s 5 v := straight_exec U X Y _ _ _
  have sv (j : ℕ) (hj : j<27 ∨ 30<j) : v.reg j=s.reg j := by
    simp only [v,marshalOps,calculate,Prim.eval,Data.write,if_false,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega,show j≠30 by omega]
  have le := Nat.le_mul_of_pos_left Q pos
  have regs : v.reg 27=k*q*Q ∧ v.reg 28=d ∧ v.reg 29=a ∧ v.reg 30=b := by
    simp (config:={decide:=true}) only [v,marshalOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rk,rl,rQ,rd,rs,rb,base.2.2,add_zero,and_self,show dst≠27 by omega,
      show src≠27 by omega,show src≠28 by omega,show shift≠27 by omega,show shift≠28 by omega,
      show shift≠29 by omega,Nat.mod_eq_of_lt (show k*q<radix U n by omega),
      Nat.mod_eq_of_lt (show k*q*Q<radix U n by omega),Nat.mod_eq_of_lt (show d<radix U n by omega),
      Nat.mod_eq_of_lt (show a<radix U n by omega),Nat.mod_eq_of_lt (show b<radix U n by omega)]
  obtain ⟨r27,r28,r29,r30⟩ := regs
  obtain ⟨z,ez,sz,fz,out⟩ := encode_run U X Y (dropTape tape 5) v A small pos width space fa fd raw
    ⟨base.1,base.2.1,base.2.2⟩ ((sv _ (by decide)).trans rp) ((sv _ (by decide)).trans rQ)
    r27 r28 r29 r30
  exact ⟨z,.seq ev ez,fun j hj hj' => (sz _ hj).trans (sv _ hj'),fz,out⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.PColExact
section
namespace XYSort.RAM.PCols
open Finset Blocks Matrix PJ.GP GramBatch
variable {n M q m : ℕ} {good J : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
def samples (g : Fin M → Fin q → ℤ) (rows : Fin m → Fin M) :
    Matrix (Fin m) (Fin q) ℤ := Matrix.of fun i => g (rows i)

theorem pivot_kernel (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) :
    pivot g J * kernel g J = den g J • (1 : Matrix (Fin J.card) (Fin J.card) ℤ) := by
  unfold kernel; rw [←Matrix.mul_assoc]
  exact Matrix.mul_adjugate (gramZ g (J.orderEmbOfFin rfl))

theorem product_eq (basis : PivotBasis (ratRows g) good J α)
    {rows : Fin m → Fin M} (mem : ∀ i, rows i ∈ good) (i : Fin m) (j : Fin J.card) :
    (((samples g rows * kernel g J) i j : ℤ) : ℝ) =
      (α (rows i) (J.orderEmbOfFin rfl j) : ℝ) * den g J := by
  let a := fun b => (α (rows i) (J.orderEmbOfFin rfl b) : ℝ)
  have expansion (t : Fin q) : ((samples g rows i t:ℤ) : ℝ) =
      ∑ b, a b * ((pivot g J b t:ℤ) : ℝ) := by
    have z := congrFun (basis.expansion _ (mem i)) t
    rw [←sum_coe_sort J,←(J.orderIsoOfFin rfl).toEquiv.sum_comp] at z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratRows] at z
    have h := congrArg (Rat.cast (K:=ℝ)) z.symm
    simp only [Rat.cast_intCast,Rat.cast_sum,Rat.cast_mul] at h
    exact h
  rw [Matrix.mul_apply,Int.cast_sum]
  simp only [Int.cast_mul,expansion,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  have eq (b : Fin J.card) : (∑ x, (pivot g J b x:ℝ)*(kernel g J x j:ℝ)) =
      if b=j then (den g J:ℝ) else 0 := by
    have h := congrArg (fun B : Matrix (Fin J.card) (Fin J.card) ℤ => (B b j : ℝ))
      (pivot_kernel g J)
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply] using h
  simp only [←Finset.mul_sum,eq,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  rfl

theorem den_bounds (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    0<den g J ∧ (den g J:ℝ)<2^(q*(10*ell n)+1) := by
  obtain ⟨ind,b,_⟩ := Gram.data basis hn mass
  refine ⟨Gram.delta_pos ind _ le_rfl,(Gram.bits_range ind _ le_rfl).2.trans_le ?_⟩
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.add_le_add_right ((Gram.bits_bound ind b _ le_rfl).trans
    (Nat.mul_le_mul_right _ basis.size)) _

theorem den_size (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    (den g J).natAbs<2^ratioHeight n q := by
  obtain ⟨pos,h⟩ := den_bounds basis hn mass
  have hp : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have lt : |(den g J:ℝ)|<2^ratioHeight n q := by
    rw [abs_of_pos (by exact_mod_cast pos)]
    apply h.trans_le
    apply pow_le_pow_right₀ (by norm_num)
    unfold ratioHeight
    nlinarith
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at lt
  exact_mod_cast lt

theorem product_size {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
    (v : Valid A n (Hpar n) (digitDepth n) digitRounds good time g c)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    {rows : Fin m → Fin M} (mem : ∀ i, rows i ∈ good) (i : Fin m) (j : Fin A.P.card) :
    ((samples g rows * kernel g A.P) i j).natAbs < 2^ratioHeight n q := by
  let u := A.P.orderEmbOfFin rfl j
  have hp : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  obtain ⟨pos,h⟩ := den_bounds v.basis hn mass
  have coef : |(A.α (rows i) u:ℝ)| ≤ 2^(q*(5*ell n+3)) := by
    rcases le_or_gt u (rows i) with le|gt
    · apply (v.coeff _ (mem i) _ (mem_filter.mpr ⟨A.P.orderEmbOfFin_mem rfl j,le⟩)).trans
      apply pow_le_pow_right₀ (by norm_num)
      apply le_trans _ v.weights
      apply sum_le_sum_of_subset
      intro z hz
      exact mem_range.mpr ((mem_Icc.mp hz).2.trans_lt (v.rowBin _ (mem i)))
    rw [v.basis.causal _ _ (.inr gt),Rat.cast_zero,abs_zero]
    positivity
  have lt : |((samples g rows * kernel g A.P) i j:ℝ)| < 2^ratioHeight n q := by
    rw [product_eq v.basis mem,abs_mul,abs_of_pos (show (0:ℝ)<den g A.P by exact_mod_cast pos)]
    apply lt_of_lt_of_le (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos coef h (by exact_mod_cast pos.le) (by positivity))
    rw [←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold ratioHeight
    nlinarith [Nat.mul_le_mul_left q hp]
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at lt
  exact_mod_cast lt

end XYSort.RAM.PCols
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

theorem index_inj {i i' : Fin x} {j j' : Fin y} (h : index i j=index i' j') :
    (i,j)=(i',j') := by
  have eq := index_parts i j
  rw [h] at eq
  have eq' := index_parts i' j'
  exact Prod.ext (Fin.ext (eq.1.symm.trans eq'.1)) (Fin.ext (eq.2.symm.trans eq'.2))

end XYSort.RAM.FP.Update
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

-- Solutions.SchurViews
section
namespace XYSort.RAM.FP.Grid
open MS Schur Matrix
variable {n x y p l : ℕ} {g : Grid} {s : Data} {A : Matrix (Fin x) (Fin y) ℤ} {M : SquareZ n}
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

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

end XYSort.RAM.FP.GB
end

-- Solutions.RecoverySpace
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def permute (D : HeavyData n M K) (T : RoundTape n) :=
  (orderedSrc D T).trans (sources D T).equivFin

theorem matrix_eq (i : Fin M) (j : Fin (sources D T).card) :
    matrixRows tag P Q D T hp i j = inputs tag P Q D T hp i (permute D T j) := by
  have eq : coordOf (sources D T) (permute D T j)=(orderedSrc D T j).val := by
    simp [coordOf,permute]
  rw [inputs,Cross.compactInputs,eq]
  rfl

theorem Selection.mass (h : Selection tag P Q D T hp J α) (i : Fin M)
    (hi : i∈goodRows tag P Q D T hp) : Forest.mass (matrixRows tag P Q D T hp i) ≤ n^4 := by
  have eq : Forest.mass (matrixRows tag P Q D T hp i) = Forest.mass (inputs tag P Q D T hp i) := by
    unfold Forest.mass
    simp only [matrix_eq]
    exact (permute D T).sum_comp (fun j => (inputs tag P Q D T hp i j).natAbs)
  exact eq.trans_le ((Nat.le_add_right _ _).trans (h.system.mass i hi))

end XYSort.RAM.Request
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
theorem Phase.big (h : Phase S K n U) : 5000≤n := (by decide : 5000 ≤ 2^1000).trans h.hn

end XYSort.RAM.FP.GB
end

-- Solutions.PColLocation
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
theorem Site.location (h : Site n s A e rank) (v : V) : Located s D :=
  ⟨h.piv.list,fun _ => h.bins _,fun j => h.id _ (v.rowBin _ (v.basis.subset
    (A.P.orderEmbOfFin_mem rfl j))),fun j => h.pos (A.P.orderIsoOfFin rfl j),
    fun _ => h.ptr _,fun j => h.col (A.P.orderIsoOfFin rfl j)⟩

end
variable {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {sub : J⊆F}
local notation "A" => (Bins.plan L α w rep r)
theorem site_of {e : Order A n} (hm : M≤n^2) (piv : PJ.Output s n J)
    (built : Bins.Built n s L) (tab : Tables n s A good) (nums : Numbered n s L sub e) :
    Site n s A e (fun j => (pidx sub j).val) := by
  have fm : F.card≤M := by simpa using card_le_univ F
  refine ⟨piv,L.size.trans (fm.trans hm),fun j => (pidx sub j).isLt.trans_le (fm.trans hm),
    built.boundary.2.1,tab.ids,?_,fun j => built.boundary.2.2 _,?_⟩
  · intro j
    have h := built.list.inverse (pidx sub j)
    erw [pidx_time sub] at h
    exact h
  · intro j
    exact nums.pivot _ j (pkey n A j) rfl

end XYSort.RAM.PCols
end

-- Solutions.GramParts
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
theorem SurveyFrame.pivots (f : SurveyFrame n s z) (hn : 5000≤n) (hm : M≤n^2)
    (out : PJ.Output s n J) : PJ.Output z n J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  have size : J.card≤M := by simpa using card_le_univ J
  constructor
  · intro i; exact (f _ (by unfold PJ.flags;omega)).trans (out.flag i)
  · exact (f _ (by unfold PJ.flags;omega)).trans out.count
  · intro i; exact (f _ (by unfold PJ.listBase;omega)).trans (out.list i)

theorem SurveyFrame.blank (f : SurveyFrame n s z) (hn : 5000≤n) (hm : M≤n^2)
    (old : Recovered U s B D T hp G J α) :
    ∀ i, 247*n^5≤ i → i<300*n^5 → z.mem i=0 := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  intro i hi hj
  exact (f _ (by omega)).trans (old.fresh _ (by omega) (by omega) (by omega) (by omega))

end
end XYSort.RAM.Request
end

-- Solutions.RecoveredPlan
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Cut.Columns
open scoped Classical
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem Recovered.extended (recov : Recovered U s B D T hp G J α)
    (hn : 16≤n) (hs : sourceLimit n≤2*n) :
    System P Q D T (goodRows tag P Q D T hp) (G ∪ J) (transforms tag P Q D T hp) := by
  have h := recov.selection
  have bound := h.system.inputCount
  have sys := h.system.transfer recov.gaps.1 (recov.gaps.2.1.trans (by omega)) hn hs
  exact sys.addPivots recov.gaps.2.1 (h.basis.size.trans (by omega)) hn hs

end XYSort.RAM.Request
end

-- Solutions.GramSample
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
theorem Sampled.matrix (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) :
    Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val
      (matrixRows tag P Q D T hp) C₀ :=
  {h.input with basis := old.selection.order}

theorem Sampled.site (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (hn : 5000≤n) (hm : M≤n^2) :
    PCols.Site n z A₀ e (fun j => (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j).val) :=
  PCols.site_of hm (h.survey.frame.pivots hn hm old.pivots) h.survey.built h.survey.tab h.survey.nums

end
end XYSort.RAM.Request
end

-- Solutions.PColFit
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
theorem Site.space_of_cols {T : ℕ} (h : Site n s A e rank) (v : V) (large : 50000≤n) (hm : M≤n^2)
    (rad : 500*n^5<T) (sp : Bounds n (physical n A c R e))
    (hp : A.P.card≤2*n) (hg : Fintype.card G ≤12*n) : Space D T := by
  have hn : 5000≤n := by omega
  have jm : A.P.card≤M := by simpa using card_le_univ A.P
  have le := h.size
  have small : 5000*n^2≤n^4 := by
    rw [show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have high : 100*n^4≤n^5 := by
    rw [pow_succ' n 4]
    exact Nat.mul_le_mul_right _ (by omega)
  have pb (j : Fin A.P.card) : (D).bin j<n^2 :=
    (v.rowBin _ (v.basis.subset (A.P.orderEmbOfFin_mem rfl j))).trans_le le
  refine ⟨hn,hm,jm.trans hm,small,high,rad,sp,?_,pb,fun j => lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) ((D).bin j)) (pb j),
    fun j => h.num _,?_⟩
  · intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    change R.id i<n^2
    rw [←R.label i j]
    exact lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) (A.bin (R.row i j))) ((v.rowBin _ (mem_sdiff.mp (R.mem i j)).1).trans_le le)
  · intro j

    let u := A.P.orderIsoOfFin rfl j
    let b := A.block (Hpar n) u
    have bd := A.total_cols (Hpar n) digitRounds (fun _ : Unit => b) (fun _ _ _ => Subsingleton.elim _ _)
    simp only [Fintype.sum_unique] at bd
    have le : 50000*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ large
    have mid : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
    have co : (e b (pkey n A u)).val < (A.cols (Hpar n) digitRounds b).card := Fin.isLt _
    change (e b (pkey n A u)).val+1<T
    have final := co.trans_le bd
    unfold digitRounds at final ⊢
    omega

end
end XYSort.RAM.PCols
end

-- Solutions.PColRead
section
namespace XYSort.RAM.PCols
open MS Finset
variable {n M k : ℕ} {D : Model n M k} {s z : Data}
def Pres (s z : Data) := ∀ j, j≤2 ∨ j=9 ∨ 12≤j → z.reg j=s.reg j

def Found (n i b c : ℕ) (s : Data) := s.reg 3=i ∧ s.reg 4=n^5 ∧ s.reg 6=b ∧ s.reg 8=c+1

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem read_run (sp : Space D (radix P n)) (h : Located s D) (base : Base n s)
    (j : Fin k) (cur : s.reg 2=1+j.val) :
    ∃ z, Exec P X Y tape (straight readOps) s 30 z ∧ Pres s z ∧ z.mem=s.mem ∧
      Found n j.val (D.block j) (D.column j) z := by
  have pos := sp.top
  have b := sp.bin j
  have d := sp.block j
  have r := sp.rank j
  have c := sp.column j
  have addr := sp.place j
  have word := h.col j
  unfold Cut.Columns.pivotAddress at word
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have sub : (1+j.val+radix P n-1)%radix P n=j.val := by
    rw [show 1+j.val+radix P n-1=j.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub' : (1+D.rank j+radix P n-1)%radix P n=D.rank j := by
    rw [show 1+D.rank j+radix P n-1=D.rank j+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f0 : n^2<radix P n := by omega
  have f1 : n^4<radix P n := by omega
  have f2 : n^5<radix P n := by omega
  have f3 : 29<radix P n := by omega
  have f4 : 29*n^5<radix P n := by omega
  have f5 : 29*n^5+j.val<radix P n := by omega
  have f6 : (D.event j).val<radix P n := by omega
  have f7 : 223<radix P n := by omega
  have f8 : 223*n^5<radix P n := by omega
  have f9 : 223*n^5+(D.event j).val<radix P n := by omega
  have f10 : D.bin j<radix P n := by omega
  have f11 : 243<radix P n := by omega
  have f12 : 243*n^5<radix P n := by omega
  have f13 : 243*n^5+D.bin j<radix P n := by omega
  have f14 : D.block j<radix P n := by omega
  have f15 : 217<radix P n := by omega
  have f16 : 217*n^5<radix P n := by omega
  have f17 : 217*n^5+(D.event j).val<radix P n := by omega
  have f18 : 1+D.rank j<radix P n := by omega
  have f19 : 219<radix P n := by omega
  have f20 : 219*n^5<radix P n := by omega
  have f21 : 219*n^5+D.rank j<radix P n := by omega
  have f22 : Bins.record n (D.rank j)<radix P n := by omega
  have f23 : 30<radix P n := by omega
  have f24 : 30*n^5<radix P n := by omega
  have f25 : Bins.record n (D.rank j)+1<radix P n := by omega
  have f26 : 30*n^5+(Bins.record n (D.rank j)+1)<radix P n := by omega
  refine ⟨_,straight_exec P X Y readOps tape s,?_,rfl,?_⟩
  · intro l hl
    simp only [readOps,calculate,Prim.eval,Data.write,if_false,
      show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,
      show l≠8 by omega,show l≠10 by omega]
  · unfold Found
    simp (config:={decide:=true}) only [readOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      cur,base.1,base.2.1,sub,sub',h.event j,h.bins j,h.id j,h.rank j,h.ptr j,word,
      Nat.mod_eq_of_lt c,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,
      Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14,Nat.mod_eq_of_lt f15,
      Nat.mod_eq_of_lt f16,Nat.mod_eq_of_lt f17,Nat.mod_eq_of_lt f18,Nat.mod_eq_of_lt f19,
      Nat.mod_eq_of_lt f20,Nat.mod_eq_of_lt f21,Nat.mod_eq_of_lt f22,Nat.mod_eq_of_lt f23,
      Nat.mod_eq_of_lt f24,Nat.mod_eq_of_lt f25,Nat.mod_eq_of_lt f26,and_self]

end XYSort.RAM.PCols
end

-- Solutions.PColMark
section
namespace XYSort.RAM.PCols
open MS Finset
variable {n M k : ℕ} {D : Model n M k} {s z : Data}
def Wrote (s z : Data) (D : Model n M k) (j : Fin k) :=
  ∀ x, z.mem x = if x=block n j.val then D.block j else if x=col n j.val then D.column j+1 else
    if x=mark n (D.block j) then 1 else s.mem x

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem write_run (sp : Space D (radix P n)) (j : Fin k)
    (one : s.reg 1=1) (h : Found n j.val (D.block j) (D.column j) s) :
    ∃ z, Exec P X Y tape (straight writeOps) s 10 z ∧ Pres s z ∧ Wrote s z D j := by
  have pos := sp.top
  have d := sp.block j
  obtain ⟨r3,r4,r6,r8⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f0 : 260<radix P n := by omega
  have f1 : 260*n^5<radix P n := by omega
  have f2 : 260*n^5+D.block j<radix P n := by omega
  have f3 : 261*n^5<radix P n := by omega
  have f4 : 261*n^5+j.val<radix P n := by omega
  have f5 : 262*n^5<radix P n := by omega
  have f6 : 262*n^5+j.val<radix P n := by omega
  refine ⟨_,straight_exec P X Y writeOps tape s,?_,?_⟩
  · intro l hl
    simp only [writeOps,calculate,Prim.eval,Data.write,if_false,Data.store,
      show l≠10 by omega,show l≠11 by omega]
  · intro x
    simp (config:={decide:=true}) only [writeOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      Data.store,mark,col,block,r3,r4,r6,r8,one,show 260*n^5+n^5=261*n^5 by omega,
      show 261*n^5+n^5=262*n^5 by omega,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6]
    rfl

theorem visit_run (sp : Space D (radix P n)) (j : Fin k)
    (h : Located s D) (base : Base n s) (cur : s.reg 2=1+j.val) (old : Seen s D j.val) :
    ∃ z, Exec P X Y tape visit s 40 z ∧ Pres s z ∧ Frame s z (260*n^5) (3*n^5) ∧
      Seen z D (j.val+1) := by
  obtain ⟨a,ea,sa,ma,d⟩ := read_run P X Y tape s sp h base j cur
  obtain ⟨z,ez,sz,m⟩ := write_run P X Y (dropTape tape 30) a sp j
    ((sa _ (by decide)).trans base.2.1) d
  unfold Wrote mark block col at m
  rw [ma] at m
  have size := sp.pivots
  have high := sp.high
  have small := sp.small
  have d := sp.block j
  refine ⟨z,.seq ea ez,fun l hl => (sz _ hl).trans (sa _ hl),?_,?_,?_⟩
  · intro x hx;rw [m,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · intro x hx
    have step : (∃ i : Fin k, i.val<j.val+1 ∧ D.block i=x) ↔
        x=D.block j ∨ (∃ i : Fin k, i.val<j.val ∧ D.block i=x) := by
      constructor
      · rintro ⟨i,hi,rfl⟩
        by_cases eq : i=j
        · exact Or.inl (by rw [eq])
        · exact Or.inr ⟨i,by omega,rfl⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨j,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
    rw [m,if_neg (by unfold mark;omega),if_neg (by unfold mark;omega),old.1 x hx]
    unfold mark
    simp only [Nat.add_left_cancel_iff]
    simp only [step]
    by_cases he : x=D.block j <;> simp [he]
  · intro i hi
    by_cases e : i=j
    · subst i;unfold col block
      rw [m,m,if_pos rfl,if_neg (by omega),if_pos rfl]
      exact ⟨rfl,rfl⟩
    · have prior := old.2 i (by omega)
      unfold col block at prior ⊢
      rw [m,m,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact prior

end XYSort.RAM.PCols
end

-- Solutions.PColFlags
section
namespace XYSort.RAM.PCols
open MS Finset
variable {n M k : ℕ} {D : Model n M k} {s z : Data}
def Hold (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 30≤j ∧ j≠142 → z.reg j=s.reg j

theorem Hold.base (h : Hold s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

theorem Hold.trans {a : Data} (h : Hold s a) (k : Hold a z) :
    Hold s z := fun j p => (k j p).trans (h j p)

theorem markers_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Space D (radix P n)) (h : Located s D) (base : Base n s)
    (len : s.reg 141=k) (blank : ∀ x<n^2, s.mem (mark n x)=0) :
    ∃ t≤43*k+3, ∃ z, Exec P X Y tape markers s t z ∧ Hold s z ∧
      Frame s z (260*n^5) (3*n^5) ∧ Marked z D := by
  have small := sp.small
  have tall := sp.top
  have high := sp.high
  have rad := sp.rad
  have num := sp.pivots
  let a := s.write (radix P n) 2 1
  let I (i : ℕ) (b : Data) := Hold s b ∧ Frame s b (260*n^5) (3*n^5) ∧ Seen b D i
  have init : I 0 a := by
    refine ⟨?_,fun _ _ => rfl,?_,fun _ e => False.elim (by omega)⟩
    · intro j hj;simp only [a,Data.write,show j≠2 by omega,if_false]
    · intro x hx
      simp only [a,Data.write,blank _ hx,Nat.not_lt_zero,false_and,exists_false,if_false]
  obtain ⟨t,z,ez,_,ht,_,_,_,keep,f,seen⟩ := exec_range_bounds P X Y (dropTape tape 1)
    a visit I (fun _ => 0) (fun _ => 40) (cur:=2) (last:=141) (one:=1) (base:=1) (m:=k)
    (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
    (by change s.reg 141=_;omega) base.2.1 init (by
      rintro i hi b w cur last one ⟨keep,f,old⟩
      obtain ⟨c,ec,kc,fc,sc⟩ := visit_run P X Y w b sp ⟨i,hi⟩
        (h.move sp (fun j hj => f j (Or.inl hj))) (keep.base base) cur old
      refine ⟨40,c,ec,Nat.zero_le _,le_rfl,(kc _ (by decide)).trans cur,
        (kc _ (by decide)).trans last,(kc _ (by decide)).trans one,
        ?_,fun j hj => (fc _ hj).trans (f j hj),sc⟩
      intro j hj
      simp only [Data.write,show j≠2 by omega,if_false]
      exact (kc _ (by omega)).trans (keep _ hj))
  rw [rangeCost_const] at ht
  exact ⟨1+t,by omega,z,.seq (.prim (.const 2 1)) ez,keep,f,fun x hx => by
    simpa using seen.1 x hx,fun j => seen.2 j j.isLt⟩

end XYSort.RAM.PCols
end

-- Solutions.PColCopy
section
namespace XYSort.RAM.PCols
open MS BlockDraw Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def Guard (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j ∧ j≠142 → z.reg j=s.reg j

def Config (D : Model n M k) (i : Fin D.F.ℓ) (s : Data) :=
  s.reg 12=pool n+off n D.F i.val ∧ s.reg 13=242*n^5+D.id i*n^2 ∧ s.reg 14=265*n^5

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem copy_step (sp : Space D (radix P n)) (i : Fin D.F.ℓ) (act : D.live (D.id i))
    (j : Fin (D.draws i)) (h : Samples s D) (cfg : Config D i s)
    (one : s.reg 1=1) (cur : s.reg 10=1+j.val) (idx : s.reg 142=D.off i.val+j.val) :
    ∃ z, Exec P X Y tape (straight copyOps) s 8 z ∧
      (∀ k, k≠2 → k≠3 → k≠142 → z.reg k=s.reg k) ∧
      z.reg 142=D.off i.val+(j.val+1) ∧
      ∀ l, z.mem l=if l=listAddr n (D.off i.val+j.val) then (D.stamp i j).val else s.mem l := by
  have lo := sp.top;have := sp.high;have := sp.rad;have := sp.rows
  have e := (D.step_le i act).trans (D.bound sp.bounds)
  have u := sp.row i (D.y i j)
  have hi : j.val<D.draws i := j.isLt
  have stop : off n D.F i.val+D.draws i≤capacity n := sp.bounds.endpos i
  have := cap_bound n
  have g := (h.calls i).2.2 j
  have v := h.atRow i (D.y i j)
  unfold elt at v
  rw [←add_assoc] at g v
  obtain ⟨p,q,r⟩ := cfg
  have a : (1+j.val+radix P n-1)%radix P n=j.val := by
    rw [show 1+j.val+radix P n-1=j.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have b : pool n+off n D.F i.val+j.val<radix P n := by unfold pool out;omega
  have c : 242*n^5+D.id i*n^2+(D.y i j).val<radix P n := by omega
  have d : (D.y i j).val<radix P n := by omega
  have f : (D.F.row i (D.y i j)).val<radix P n := by omega
  have t : 265*n^5+(D.off i.val+j.val)<radix P n := by omega
  have w : D.off i.val+j.val+1<radix P n := by omega
  refine ⟨_,straight_exec P X Y copyOps tape s,?_,?_,?_⟩
  · intro l hl hd hk
    simp only [copyOps,calculate,Prim.eval,Data.write,Data.store,if_neg hl,if_neg hd,if_neg hk]
  · simp (config:={decide:=true}) only [copyOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,one,Nat.mod_eq_of_lt w,←add_assoc]
  · intro l
    simp (config:={decide:=true}) only [copyOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,cur,p,q,r,one,a,g,v,listAddr,Model.stamp,Nat.mod_eq_of_lt b,
      Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt t]
    rfl

set_option maxHeartbeats 1400000 in
theorem copy_run (sp : Space D (radix P n)) (i : Fin D.F.ℓ) (act : D.live (D.id i))
    (h : Samples s D) (b : Base n s) (cfg : Config D i s)
    (start : s.reg 10=1) (stop : s.reg 11=D.draws i) (idx : s.reg 142=D.off i.val) :
    ∃ t≤11*D.draws i+2, ∃ z, Exec P X Y tape copy s t z ∧ Guard s z ∧
      z.reg 142=D.off i.val+D.draws i ∧ Frame s z (listAddr n (D.off i.val)) (D.draws i) ∧
      ∀ j : Fin (D.draws i), z.mem (listAddr n (D.off i.val+j.val))=(D.stamp i j).val := by
  have := sp.top;have := sp.high;have := sp.rad
  have e := (D.step_le i act).trans (D.bound sp.bounds)
  let I (t : ℕ) (z : Data) := Guard s z ∧ Config D i z ∧ z.reg 142=D.off i.val+t ∧
    Frame s z (listAddr n (D.off i.val)) (D.draws i) ∧
    ∀ j : Fin (D.draws i), j.val<t → z.mem (listAddr n (D.off i.val+j.val))=(D.stamp i j).val
  obtain ⟨t,z,ez,_,ht,_,_,_,kz,_,iz,fz,wz⟩ := exec_range_bounds P X Y tape s
    (straight copyOps) I (fun _ => 0) (fun _ => 8) (cur:=10) (last:=11) (one:=1) (base:=1) (m:=D.draws i)
    (by decide) (by decide) (by omega) (by omega) start (by omega) b.2.1
    ⟨fun _ _ => rfl,cfg,idx,fun _ _ => rfl,fun _ e => False.elim (by omega)⟩ (by
      rintro j hj a w cur last one ⟨ka,ca,ia,fa,wa⟩
      obtain ⟨v,ev,kv,iv,mv⟩ := copy_step P X Y w a sp i act ⟨j,hj⟩
        (h.move sp (fun x hx => fa _ (.inl (by unfold listAddr;omega)))) ca one cur ia
      refine ⟨8,v,ev,by decide,le_rfl,(kv _ (by decide) (by decide) (by decide)).trans cur,
        (kv _ (by decide) (by decide) (by decide)).trans last,(kv _ (by decide) (by decide) (by decide)).trans one,
        ?_,?_,iv,?_,?_⟩
      · intro x hx
        simp only [Data.write,if_neg (show x≠10 by omega)]
        exact (kv _ (by omega) (by omega) (by omega)).trans (ka x hx)
      · exact ⟨(kv _ (by decide) (by decide) (by decide)).trans ca.1,
          (kv _ (by decide) (by decide) (by decide)).trans ca.2.1,
          (kv _ (by decide) (by decide) (by decide)).trans ca.2.2⟩
      · intro x hx
        change v.mem x=_
        rw [mv,if_neg (by unfold listAddr at *;dsimp;omega),fa _ hx]
      · intro l hl
        change v.mem _=_
        by_cases eq : l.val=j
        · have : l=⟨j,hj⟩ := Fin.ext eq
          subst l;rw [mv,if_pos rfl]
        rw [mv,if_neg (by unfold listAddr;dsimp;omega),wa _ (by omega)])
  rw [rangeCost_const] at ht
  exact ⟨t,ht,z,ez,kz,iz,fz,fun j => wz j j.isLt⟩

end XYSort.RAM.PCols
end

-- Solutions.PColDir
section
namespace XYSort.RAM.PCols
open MS BlockDraw Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def FoundDir (D : Model n M k) (i : Fin D.F.ℓ) (s : Data) :=
  s.reg 3=n^2 ∧ s.reg 4=n^5 ∧ s.reg 5=D.id i ∧ s.reg 8=i.val ∧
  s.reg 6=dir n i.val ∧ (s.reg 7≠0 ↔ D.live (D.id i))

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem dir_run (sp : Space D (radix P n)) (h : Samples s D) (flags : Marked s D) (base : Base n s)
    (i : Fin D.F.ℓ) (cur : s.reg 25=1+i.val) :
    ∃ z, Exec P X Y tape (straight dirOps) s 16 z ∧ Stable s z 8 ∧ z.mem=s.mem ∧
      FoundDir D i z := by
  have := sp.top;have := sp.high;have := sp.rad;have := sp.bounds.num
  have hi := sp.ids i
  have id := h.id i
  have mk := flags.1 _ hi
  have sub : (1+i.val+radix P n-1)%radix P n=i.val := by
    rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have i0 : i.val<radix P n := by omega
  have f0 : n^2<radix P n := by omega
  have f1 : n^4<radix P n := by omega
  have f2 : n^5<radix P n := by omega
  have f3 : 240<radix P n := by omega
  have f4 : 240*n^5<radix P n := by omega
  have f5 : aid n i.val<radix P n := by unfold aid;omega
  have f6 : D.id i<radix P n := by omega
  have f7 : 263<radix P n := by omega
  have f8 : 263*n^5<radix P n := by omega
  have f9 : dir n i.val<radix P n := by unfold dir;omega
  have f10 : 260<radix P n := by omega
  have f11 : 260*n^5<radix P n := by omega
  have f12 : mark n (D.id i)<radix P n := by unfold mark;omega
  have f13 : 1<radix P n := by omega
  refine ⟨_,straight_exec P X Y dirOps tape s,?_,rfl,?_⟩
  · intro l hl
    simp only [dirOps,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠8 by omega,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,
      show l≠5 by omega,show l≠6 by omega,show l≠7 by omega]
  · unfold aid at id f5
    unfold mark at mk f12
    unfold dir at f9
    unfold FoundDir Model.live
    simp (config:={decide:=true}) only [dirOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,if_false,
      base.2.2,add_zero,Nat.mod_eq_of_lt i0,apply_ite (fun k => k%radix P n),Nat.zero_mod,base.1,base.2.1,cur,
      sub,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,id,mk,
      aid,dir,mark,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,and_self]
    split <;> simp_all

set_option maxHeartbeats 1400000 in
theorem open_run (sp : Space D (radix P n)) (h : Samples s D) (base : Base n s)
    (i : Fin D.F.ℓ) (d : FoundDir D i s) (act : D.live (D.id i)) (idx : s.reg 142=D.off i.val) :
    ∃ z, Exec P X Y tape (straight openOps) s 15 z ∧ Stable s z 14 ∧
      Config D i z ∧ z.reg 10=1 ∧ z.reg 11=D.draws i ∧ z.reg 142=D.off i.val ∧
      ∀ l, z.mem l=if l=dir n i.val then 1+D.off i.val else s.mem l := by
  have := sp.top;have := sp.high;have := sp.rad;have := sp.bounds.num
  have hi := sp.ids i
  have e := (D.step_le i act).trans (D.bound sp.bounds)
  have endpos : off n D.F i.val+D.draws i≤capacity n := sp.bounds.endpos i
  have := cap_bound n
  have low : D.id i*n^2≤n^4 := (Nat.mul_le_mul_right _ hi.le).trans_eq (by ring)
  obtain ⟨r3,r4,r5,r8,r6,_⟩ := d
  have src : s.mem (201*n^5+i.val)=pool n+off n D.F i.val := (h.calls i).1
  have len : s.mem (201*n^5+i.val+n^2)=D.draws i := by rw [add_right_comm];exact (h.calls i).2.1
  have f0 : D.off i.val+1<radix P n := by omega
  have f1 : 1<radix P n := by omega
  have f2 : 201<radix P n := by omega
  have f3 : 201*n^5<radix P n := by omega
  have f4 : 201*n^5+i.val<radix P n := by omega
  have f5 : 201*n^5+i.val+n^2<radix P n := by omega
  have f6 : D.draws i<radix P n := by omega
  have f7 : pool n+off n D.F i.val<radix P n := by unfold pool out;omega
  have f8 : 242<radix P n := by omega
  have f9 : 242*n^5<radix P n := by omega
  have f10 : D.id i*n^2<radix P n := by omega
  have f11 : 242*n^5+D.id i*n^2<radix P n := by omega
  have f12 : 265<radix P n := by omega
  have f13 : 265*n^5<radix P n := by omega
  refine ⟨_,straight_exec P X Y openOps tape s,?_,?_⟩
  · intro l hl
    simp only [openOps,calculate,Prim.eval,Data.write,Data.store,if_false,
      show l≠2 by omega,show l≠10 by omega,show l≠12 by omega,
      show l≠11 by omega,show l≠13 by omega,show l≠5 by omega,
      show l≠14 by omega]
  · have n₁ : 201*n^5+i.val≠dir n i.val := by unfold dir;omega
    have n₂ : 201*n^5+i.val+n^2≠dir n i.val := by unfold dir;omega
    unfold Config
    simp (config:={decide:=true}) only [openOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,if_false,
      base.2.1,idx,r3,
      r4,r5,r6,
      r8,if_neg n₁,if_neg n₂,src,len,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,and_self]
    simp [add_comm (D.off i.val) 1]

end XYSort.RAM.PCols
end

-- Solutions.PColGather
section
namespace XYSort.RAM.PCols
open MS Finset BlockDraw
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def charge (D : Model n M k) (i : ℕ) :=
  36+11*(if h : i<D.F.ℓ then D.draws ⟨i,h⟩ else 0)

structure Added (s z : Data) (D : Model n M k) (i : Fin D.F.ℓ) : Prop where
  frame : Frame s z (263*n^5) (3*n^5)
  start : z.mem (dir n i.val) = if ∃ j, D.block j=D.id i then 1+D.off i.val else 0
  same : ∀ l : Fin D.F.ℓ, l < i → z.mem (dir n l.val)=s.mem (dir n l.val)
  prev : ∀ j<D.off i.val, z.mem (listAddr n j)=s.mem (listAddr n j)
  list : D.live (D.id i) → ∀ j : Fin (D.draws i),
    z.mem (listAddr n (D.off i.val+j.val))=(D.stamp i j).val

theorem Added.next {i : Fin D.F.ℓ} (h : Added s z D i) (old : Packed s D i.val) :
    Packed z D (i.val+1) := by
  constructor
  · intro l hl
    by_cases e : l=i
    · subst l;exact h.start
    · rw [h.same _ (by omega),old.1 _ (by omega)]
  · intro l hl act j
    by_cases e : l=i
    · subst l;exact h.list act j
    have prev := D.off_mono (show l.val+1 ≤ i.val by omega)
    rw [D.off_step l,if_pos act] at prev
    rw [h.prev _ (by omega)]
    exact old.2 l (by omega) act j

set_option maxHeartbeats 1100000 in
theorem one_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Space D (radix P n)) (h : Samples s D) (flags : Marked s D)
    (base : Base n s) (i : Fin D.F.ℓ) (cur : s.reg 25=1+i.val) (idx : s.reg 142=D.off i.val) :
    ∃ t ≤ charge D i.val, ∃ z, Exec P X Y tape one s t z ∧ Guard s z ∧
      z.reg 142=D.off (i.val+1) ∧ Added s z D i := by
  obtain ⟨a,ea,ka,ma,d⟩ := dir_run P X Y tape s sp h flags base i cur
  have zero := (ka _ (by decide)).trans base.2.2
  have flag := d.2.2.2.2.2
  have addr := d.2.2.2.2.1
  have ix := (ka _ (by decide)).trans idx
  have high := sp.high
  have small := sp.small
  have num := sp.bounds.num
  unfold charge
  rw [dif_pos i.isLt]
  by_cases act : D.live (D.id i)
  · have go : ¬a.reg 7≤a.reg 9 := by have := flag.mpr act;omega
    have eq := (D.step_le i act).trans (D.bound sp.bounds)
    let w := dropTape (dropTape tape 16) 1
    obtain ⟨b,eb,kb,cfg,first,stop,len,wr⟩ := open_run P X Y w a sp
      (h.move sp (fun _ _ => congrFun ma _)) (by
        exact ⟨(ka _ (by decide)).trans base.1,(ka _ (by decide)).trans base.2.1,zero⟩) i d act ix
    rw [ma] at wr
    have inp := h.move (z:=b) sp (fun j _ => by rw [wr,if_neg (by unfold dir;omega)])
    have bb : Base n b := ⟨(kb _ (by decide)).trans ((ka _ (by decide)).trans base.1),
      (kb _ (by decide)).trans ((ka _ (by decide)).trans base.2.1),(kb _ (by decide)).trans zero⟩
    obtain ⟨t,ht,z,ez,kz,out,fz,all⟩ := copy_run P X Y (dropTape w 15) b sp i act inp bb cfg first stop len
    have iout := D.off_step i;rw [if_pos act] at iout; rw [←iout] at out
    refine ⟨16+(1+(15+t)+1),by change _≤36+11*D.draws i;omega,z,.seq ea (.ifFalse go (.seq eb ez)),
      fun j hj => (kz j hj).trans ((kb _ (by omega)).trans (ka _ (by omega))),
      out,?_,?_,?_,?_,fun _ j => all j⟩
    · intro x hx;rw [fz _ (by unfold listAddr;omega),wr,if_neg (by unfold dir;omega)]
    · unfold Model.live at act; rw [fz _ (by unfold listAddr dir;omega),wr,if_pos rfl,if_pos act]
    · intro l hl;rw [fz _ (by unfold listAddr dir;omega),wr,if_neg (by unfold dir;omega)]
    · intro j hj;rw [fz _ (by unfold listAddr;omega),wr,if_neg (by unfold listAddr dir;omega)]
  · have low : a.reg 7≤a.reg 9 := by have := mt flag.mp act;omega
    have stop : a.reg 142=D.off (i.val+1) := by rw [ix,D.off_step,if_neg act,add_zero]
    refine ⟨18,by omega,_,.seq ea (.ifTrue low (.prim (.store 6 9))),
      fun j hj => ka _ (by omega),stop,?_,?_,?_,?_,fun e => (act e).elim⟩
    · intro j hj; simp only [Prim.eval,Data.store,addr,ma,if_neg
        (show j≠dir n i.val by unfold dir;omega)]
    · unfold Model.live at act; simp only [Prim.eval,Data.store,addr,ma,if_true,zero,if_neg act]
    · intro l hl; simp only [Prim.eval,Data.store,addr,ma,if_neg
        (show dir n l.val≠dir n i.val by unfold dir;omega)]
    · intro j hj; simp only [Prim.eval,Data.store,addr,ma,if_neg
        (show listAddr n j≠dir n i.val by unfold listAddr dir;omega)]

end XYSort.RAM.PCols
end

-- Solutions.PColList
section
namespace XYSort.RAM.PCols
open MS Finset BlockDraw
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
theorem sum_charge (D : Model n M k) (v : ℕ) (hv : v≤D.F.ℓ) :
    rangeCost (charge D) v = 39*v+11*off n D.F v := by
  induction v with
  | zero => simp [rangeCost,off_zero]
  | succ i ih =>
    have eq : off n D.F (i+1)=off n D.F i + D.draws ⟨i,hv⟩ := off_next _ _ ⟨i,hv⟩
    rw [rangeCost_succ,ih (by omega),charge,dif_pos (show i<D.F.ℓ from hv),eq]
    omega

theorem Marked.move (h : Marked s D) (sp : Space D R)
    (mem : ∀ j<263*n^5, z.mem j=s.mem j) : Marked z D := by
  have num := sp.pivots
  have small := sp.small
  have high := sp.high
  refine ⟨fun x hx => (mem _ (by unfold mark;omega)).trans (h.1 x hx),
    fun j => ⟨(mem _ (by unfold col;omega)).trans (h.2 j).1,
      (mem _ (by unfold block;omega)).trans (h.2 j).2⟩⟩

theorem Packed.ready (h : Packed s D D.F.ℓ) (marks : Marked s D) : Ready s D := by
  refine ⟨marks,fun i => h.1 i i.isLt,?_⟩
  intro t
  obtain ⟨i,act,j,rfl⟩ := D.covered t
  rw [D.time_index]
  exact h.2 i i.isLt act j

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1500000 in
theorem pack_run (sp : Space D (radix P n)) (h : Samples s D) (marked : Marked s D)
    (base : Base n s) (len : s.reg 38=D.F.ℓ) :
    ∃ t≤50*n^2+4, ∃ z, Exec P X Y tape pack s t z ∧ Hold s z ∧
      Frame s z (263*n^5) (3*n^5) ∧ z.reg 142=D.total ∧ Ready z D := by
  have tall := sp.top
  have high := sp.high
  have rad := sp.rad
  have num := sp.bounds.num
  let a := (s.write (radix P n) 25 1).write (radix P n) 142 0
  let I (i : ℕ) (z : Data) := Hold s z ∧ Frame s z (263*n^5) (3*n^5) ∧ z.reg 142=D.off i ∧ Packed z D i
  have init : I 0 a := by
    refine ⟨?_,fun _ _ => rfl,by rw [D.off_zero];exact Nat.zero_mod _,fun _ e => False.elim (by omega),
      fun _ e => False.elim (by omega)⟩
    intro j hj;simp only [a,Data.write,if_neg (show j≠25 by omega),if_neg (show j≠142 by omega)]
  obtain ⟨t,z,ez,_,ht,_,_,_,keep,f,idx,rows⟩ := exec_range_bounds P X Y (dropTape (dropTape tape 1) 1)
    a one I (fun _ => 0) (charge D) (cur:=25) (last:=38) (one:=1) (base:=1) (m:=D.F.ℓ)
    (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
    (by change s.reg 38=_;omega) base.2.1 init (by
      rintro i hi b w cur last one ⟨keep,f,old,rows⟩
      obtain ⟨l,hl,c,ec,kc,ic,out⟩ := one_run P X Y w b sp
        (h.move sp (fun j hj => f j (Or.inl (by omega)))) (marked.move sp (fun j hj => f j (Or.inl hj)))
        (keep.base base) ⟨i,hi⟩ cur old
      refine ⟨l,c,ec,Nat.zero_le _,hl,(kc _ (by decide)).trans cur,(kc _ (by decide)).trans last,
        (kc _ (by decide)).trans one,?_,fun j hj => (out.frame _ hj).trans (f j hj),ic,?_⟩
      · intro j hj
        simp only [Data.write,show j≠25 by omega,if_false]
        exact (kc _ (by omega)).trans (keep _ hj)
      exact out.next rows)
  rw [sum_charge _ _ le_rfl,off_end] at ht
  have := sp.bounds.fits
  have := cap_bound n
  exact ⟨1+(1+t),by omega,z,.seq (.prim (.const 25 1)) (.seq (.prim (.const 142 0)) ez),keep,f,idx,
    rows.ready (marked.move sp (fun j hj => f j (Or.inl hj)))⟩

theorem gather_run (sp : Space D (radix P n)) (h : Samples s D) (loc : Located s D)
    (base : Base n s) (len : s.reg 38=D.F.ℓ) (pivots : s.reg 141=k)
    (blank : ∀ x<n^2, s.mem (mark n x)=0) :
    ∃ t≤100*n^2, ∃ z, Exec P X Y tape gather s t z ∧ Hold s z ∧
      Frame s z (260*n^5) (6*n^5) ∧ z.reg 142=D.total ∧ Ready z D := by
  obtain ⟨t,ht,a,ea,ka,fa,ma⟩ := markers_run P X Y tape s sp loc base pivots blank
  obtain ⟨u,hu,z,ez,kz,fz,c,r⟩ := pack_run P X Y (dropTape tape t) a sp
    (h.move sp (fun j hj => fa j (Or.inl hj))) ma (ka.base base) ((ka _ (by decide)).trans len)
  have := sp.pivots
  have : 0<n^2 := Nat.pow_pos (by have := sp.hn;omega)
  exact ⟨t+u,by omega,z,.seq ea ez,ka.trans kz,
    fun j hj => (fz _ (by omega)).trans (fa _ (by omega)),c,r⟩

end XYSort.RAM.PCols
end

-- Solutions.PColRoom
section
namespace XYSort.RAM.PCols
open MS FP Fast FP.GB Cross Filter
variable {n K k q x p m N : ℕ} {S : Scheme}
theorem Span.order (h : Span S K n x q k m N) : 0<x+q := by have := h.rows;omega

theorem Span.top (h : Span S K n x q k m N) : 2*n^10+2<N := by
  have := h.hn
  have top := h.word
  have big : 5000*n^10≤n^11 := by rw [pow_succ' n 10];exact Nat.mul_le_mul_right _ h.hn
  have : 0<n^10 := by positivity
  omega

theorem extent {w a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val*(b*w)+j.val*w+w ≤ a*b*w := by
  rw [←mul_assoc,←add_mul,←Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have h := Nat.mul_le_mul_right b (show i.val+1≤a from i.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem Span.mul_bound {a b : ℕ} (h : Span S K n x q k m N) (ha : a≤2*n) (hb : b≤2*n) :
    a*b*K^m≤n^5 := by
  have le := Nat.mul_le_mul (Nat.mul_le_mul ha hb) h.small
  rw [show 2*n*(2*n)*n=4*n^3 by ring] at le
  have := h.hn
  have hi : 4*n^3≤n^5 := by
    rw [show n^5=n^2*n^3 by ring];exact Nat.mul_le_mul_right _ (by nlinarith)
  exact le.trans hi

theorem Span.stride (h : Span S K n x q k m N) {b : ℕ} (hb : b≤2*n) : b*K^m<N := by
  have := h.hn; have := h.word
  have t := h.mul_bound (show 1≤2*n by omega) hb
  rw [one_mul] at t
  exact t.trans_lt ((Nat.pow_le_pow_right (by omega) (by decide : 5≤11)).trans_lt h.word)

theorem Span.below {a b t : ℕ} (h : Span S K n x q k m N)
    (ha : a≤2*n) (hb : b≤2*n) (ht : t≤312*n^5) :
    GridMul.Below (Grid.row t b (K^m)) a b (K^m) (n^6) N := by
  have := h.hn
  have st := h.stride (show 1≤2*n by omega)
  rw [one_mul] at st
  refine ⟨h.stride hb,st,?_⟩
  intro i j
  have wide := (extent (w:=K^m) i j).trans (h.mul_bound ha hb)
  have big : 5000*n^5≤n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ h.hn
  change t+i.val*(b*K^m)+j.val*K^m+K^m≤n^6
  omega

theorem Span.room (h : Span S K n x q k m N) :
    GridMul.Room S K (depth S.n (x+q)) m x q k
      (Grid.row (310*n^5) q (K^m)) (Grid.row (312*n^5) k (K^m))
      (Grid.row (311*n^5) k (K^m)) (n^6) N := by
  have dep := (depth_bounds S.hn h.order).2.1
  have := h.count; have := h.pos; have := h.dim; have := h.src
  exact ⟨h.enough,h.rows,by omega,h.pos,by omega,by omega,by omega,
    h.below (by omega) h.src (by omega),h.below h.src (by omega) le_rfl,
    h.below (by omega) (by omega) (by omega), Grid.row_free _ _ _ le_rfl,h.area⟩

theorem Span.layout (h : Span S K n x q k m N) :
    0<n ∧ n≤n^2 ∧ n^2≤n^4 ∧ 5000*n^4≤n^5 ∧ 5000*n^5≤n^6 ∧ n^6<N ∧ n^10<N ∧
    5000<N ∧ x*q≤n^5 ∧ x*q*K^m≤n^5 ∧ x*k*K^m≤n^5 ∧ q*k*K^m≤n^5 := by
  obtain ⟨a,b,c,d,e,f,g,l,r,u⟩ := cap_powers h.hn
  have := h.hn;have := h.word
  have xl := h.count
  have bq := h.mul_bound (show x≤2*n by omega) h.src
  exact ⟨by omega,by omega,by omega,d,e,by omega,by omega,by omega,
    (Nat.le_mul_of_pos_right _ h.width).trans bq,bq,h.mul_bound (by omega) (h.dim.trans h.src),
    h.mul_bound h.src (h.dim.trans h.src)⟩

theorem Span.fit (h : Span S K n x q k m N) : S.R^depth S.n (x+q)*K^m<N := by
  have := h.area;unfold GridMul.size at this;omega

end XYSort.RAM.PCols
end

-- Solutions.PColMarshal
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP
variable {n K k q x m : ℕ} {S : Scheme} {s z : Data}
structure Before (s : Data) (x q k m w : ℕ) : Prop where
  qreg : s.reg 81=q
  wreg : s.reg 140=w
  kreg : s.reg 141=k
  xreg : s.reg 142=x
  mreg : s.reg 147=m

structure Middle (s : Data) (x q k m w : ℕ) : Prop where
  order : s.reg 122=x+q
  prec : s.reg 124=w
  wreg : s.reg 140=w
  xreg : s.reg 142=x
  kreg : s.reg 143=k
  mreg : s.reg 147=m
  qreg : s.reg 148=q

def Saves (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=140 ∨ j=142 ∨ (145≤j ∧ j≠148) → z.reg j=s.reg j

theorem Saves.base (h : Saves s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1350000 in
theorem preOps_run (h : Span S K n x q k m (radix P n)) (b : Base n s)
    (r : Before s x q k m (K^m)) :
    ∃ z, Exec P X Y tape (straight preOps) s 13 z ∧ Saves s z ∧ z.mem=s.mem ∧
      Middle z x q k m (K^m) ∧ z.reg 22=24*n^5 ∧ z.reg 23=n^10 ∧ z.reg 144=310*n^5 ∧ z.reg 141=x := by
  obtain ⟨hn,v1,v2,v3,v4,v5,v6,v7,_⟩ := h.layout
  have := h.small; have := h.count; have := h.src; have := h.dim
  let z := calculate P X Y tape s preOps
  have keep : Saves s z := by
    intro l hl
    simp only [z,preOps,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠23 by omega,show l≠22 by omega,
      show l≠144 by omega,show l≠148 by omega,show l≠143 by omega,
      show l≠141 by omega,show l≠122 by omega,show l≠124 by omega]
  have f0 : n^2<radix P n := by omega
  have f1 : n^4<radix P n := by omega
  have f2 : n^5<radix P n := by omega
  have f3 : 24<radix P n := by omega
  have f4 : 24*n^5<radix P n := by omega
  have f5 : 310<radix P n := by omega
  have f6 : 310*n^5<radix P n := by omega
  have f7 : q<radix P n := by omega
  have f8 : k<radix P n := by omega
  have f9 : x<radix P n := by omega
  have f10 : x+q<radix P n := by omega
  have f11 : K^m<radix P n := by omega
  have result : z.reg 122=x+q ∧ z.reg 124=K^m ∧ z.reg 143=k ∧ z.reg 148=q ∧
      z.reg 22=24*n^5 ∧ z.reg 23=n^10 ∧ z.reg 144=310*n^5 ∧ z.reg 141=x := by
    simp (config:={decide:=true}) only [preOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      z,b.1,b.2.2,
      r.wreg,r.xreg,r.kreg,
      r.qreg,add_zero,show n*n=n^2 by ring,
      show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,show n^5*n^5=n^10 by ring,
      Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,
      Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,
      Nat.mod_eq_of_lt f11,and_self]
  obtain ⟨a,c,d,e,rest⟩ := result
  exact ⟨z,straight_exec P X Y _ _ _,keep,rfl,⟨a,c,(keep _ (by decide)).trans r.wreg,
    (keep _ (by decide)).trans r.xreg,d,(keep _ (by decide)).trans r.mreg,e⟩,rest⟩

set_option maxHeartbeats 1200000 in
theorem prepare_run (h : Span S K n x q k m (radix P n)) (b : Base n s)
    (r : Before s x q k m (K^m)) (A : Matrix (Fin x) (Fin q) ℤ)
    (small : ∀ i j, 2*(A i j).natAbs<n^10) (raw : RawMatrix s (24*n^5) (n^10) A) :
    ∃ z, Exec P X Y tape prepare s (preTime x q (K^m)) z ∧ Saves s z ∧
      Frame s z (310*n^5) (x*q*K^m) ∧ Middle z x q k m (K^m) ∧
      Rect z (K^m) (310*n^5) (q*K^m) (K^m) A := by
  obtain ⟨a,ea,sa,ma,t,l,p,u,xr⟩ := preOps_run P X Y tape s h b r
  obtain ⟨hn,v1,v2,v3,v4,v5,v6,v7,v8,v9,_⟩ := h.layout
  have : NeZero (n^10) := ⟨by positivity⟩
  have ab := sa.base b
  have ca : RawMatrix a (24*n^5) (n^10) A := fun i j => (congrFun ma _).trans (raw i j)
  obtain ⟨z,ez,st,f,out⟩ := marshal_run P X Y (dropTape tape 13) a A small
    (Nat.mul_pos h.rows (h.pos.trans_le h.dim)) h.width h.top
    (show 24*n^5+x*q≤310*n^5 by omega) (by omega) h.width ca ab p t.wreg xr l t.qreg u ab.2.2
    (by decide) (by decide) (by decide)
  have eq : A.map (fun z => z*2^0)=A := by ext;simp
  rw [eq] at out
  exact ⟨z,.seq ea ez,fun j hj => (st.st j (by omega)).trans (sa j hj),
    fun j hj => (f j hj).trans (congrFun ma _),
    ⟨(st.st _ (by decide)).trans t.order,(st.st _ (by decide)).trans t.prec,
      (st.st _ (by decide)).trans t.wreg,(st.st _ (by decide)).trans t.xreg,
      (st.st _ (by decide)).trans t.kreg,(st.st _ (by decide)).trans t.mreg,
      (st.st _ (by decide)).trans t.qreg⟩,out⟩

end XYSort.RAM.PCols
end

-- Solutions.PColGrid
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP
variable {n K k q x m : ℕ} {S : Scheme}
local notation "d" => (depth (Scheme.n S) (x+q))
structure Processed (s : Data) (x q k m w : ℕ) : Prop where
  wreg : s.reg 140=w
  xreg : s.reg 142=x
  kreg : s.reg 143=k
  mreg : s.reg 147=m
  qreg : s.reg 148=q

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
theorem gridOps_run (h : Span S K n x q k m (radix P n)) (b : Base n s)
    (r : Processed s x q k m (K^m)) (rd : s.reg 100=d) (rl : s.reg 101=S.R^d*K^m) :
    ∃ z, Exec P X Y tape (straight gridOps) s 23 z ∧ Stable s z 101 ∧ z.mem=s.mem ∧
      GridMul.Args z S K d m x q k (Grid.row (310*n^5) q (K^m)) (Grid.row (312*n^5) k (K^m))
        (Grid.row (311*n^5) k (K^m)) (n^6) := by
  obtain ⟨hn,v1,v2,v3,v4,v5,v6,v7,_⟩ := h.layout
  have := h.small;have := h.count;have := h.src;have := h.dim
  have lm := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h.enough.hk m)
  have ld := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left S.hn d)
  have nr := (Nat.le_mul_of_pos_left S.n (show 0<S.n by have := S.hn;omega)).trans S.width
  have fd := ld.trans_le ((Nat.pow_le_pow_left nr d).trans (Nat.le_mul_of_pos_right _ h.width))
  have dl := fd.trans h.fit
  have qu := h.stride h.src;have ku := h.stride (h.dim.trans h.src)
  let z := calculate P X Y tape s gridOps
  have keep : Stable s z 101 := by
    intro l hl
    simp only [z,gridOps,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠80 by omega,show l≠81 by omega,
      show l≠82 by omega,show l≠83 by omega,show l≠84 by omega,
      show l≠85 by omega,show l≠86 by omega,show l≠87 by omega,
      show l≠88 by omega,show l≠89 by omega,show l≠90 by omega,
      show l≠91 by omega,show l≠92 by omega,show l≠93 by omega,
      show l≠94 by omega,show l≠95 by omega,show l≠96 by omega]
  have f0 : n^2<radix P n := by omega
  have f1 : n^4<radix P n := by omega
  have f2 : n^5<radix P n := by omega
  have f3 : 310<radix P n := by omega
  have f4 : 310*n^5<radix P n := by omega
  have f5 : 311<radix P n := by omega
  have f6 : 311*n^5<radix P n := by omega
  have f7 : 312<radix P n := by omega
  have f8 : 312*n^5<radix P n := by omega
  have f9 : q<radix P n := by omega
  have f10 : k<radix P n := by omega
  have f11 : x<radix P n := by omega
  have f12 : K^m<radix P n := by omega
  have f13 : m<radix P n := by omega
  refine ⟨z,straight_exec P X Y _ _ _,keep,rfl,?_⟩
  constructor
  all_goals
    try unfold Grid.Args
    simp (config:={decide:=true}) only [gridOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      z,Grid.row,b.1,
      b.2.2,r.wreg,r.xreg,
      r.kreg,r.mreg,r.qreg,
      rd,rl,add_zero,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      show n^5*n=n^6 by ring,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt qu,
      Nat.mod_eq_of_lt ku,Nat.mod_eq_of_lt dl,Nat.mod_eq_of_lt h.fit,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,and_self]

set_option maxHeartbeats 1100000 in
theorem product_run (h : Span S K n x q k m (radix P n)) (b : Base n s)
    (r : Middle s x q k m (K^m)) (A : Matrix (Fin x) (Fin q) ℤ) (B : Matrix (Fin q) (Fin k) ℤ)
    (a : Rect s (K^m) (310*n^5) (q*K^m) (K^m) A)
    (u : Rect s (K^m) (312*n^5) (k*K^m) (K^m) B) :
    ∃ t≤prodTime S K x q m, ∃ z, Exec P X Y tape (product S K) s t z ∧ Stable s z 101 ∧
      (∀ j<n^6, j<311*n^5 ∨ 312*n^5≤j → z.mem j=s.mem j) ∧
      Rect z (K^m) (311*n^5) (k*K^m) (K^m) (A*B) := by
  obtain ⟨v,ev,mv,sv,rd,rl⟩ := GridMul.measure_correct P X Y tape s S b h.order h.width h.fit r.order r.prec
  let tape' := dropTape tape (GridMul.measureCost d)
  have bv := FM.base_keep b sv
  obtain ⟨w,ew,sw,mw,arg⟩ := gridOps_run P X Y tape' v h bv
    ⟨(sv _ (by decide)).trans r.wreg,(sv _ (by decide)).trans r.xreg,
     (sv _ (by decide)).trans r.kreg,(sv _ (by decide)).trans r.mreg,
     (sv _ (by decide)).trans r.qreg⟩ rd rl
  have aw : Rect w (K^m) (310*n^5) (q*K^m) (K^m) A := by
    intro i j l hl;rw [mw,mv];exact a i j l hl
  have uw : Rect w (K^m) (312*n^5) (k*K^m) (K^m) B := by
    intro i j l hl;rw [mw,mv];exact u i j l hl
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := GridMul.mul_correct P X Y (dropTape tape' 23) w
    (FM.base_keep bv sw) arg h.room aw uw
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left ht _) _,z,.seq ev (.seq ew ez),
    fun j hj => (sz _ (by omega)).trans ((sw _ hj).trans (sv _ hj)),?_,out⟩
  intro j hj out
  rw [fz j (.inl hj) ?_,mw,mv]
  intro i l
  have lim := (extent (w:=K^m) i l).trans h.layout.2.2.2.2.2.2.2.2.2.2.1
  unfold Grid.atCell
  dsimp only [Grid.row]
  omega

end XYSort.RAM.PCols
end

-- Solutions.PColProduct
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
def ReadOnly (n : ℕ) (s z : Data) := ∀ j<n^6, (j<24*n^5 ∨ 25*n^5≤j) →
  (j<100*n^5 ∨ 102*n^5≤j) → (j<310*n^5 ∨ 312*n^5≤j) → z.mem j=s.mem j

def Keep (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=140 ∨ j=142 ∨ j=147 ∨ 149≤j → z.reg j=s.reg j

theorem rect_move {a : ℕ} (A : Matrix (Fin x) (Fin q) ℤ) (z : Data)
    (old : Rect s m a (q*m) m A) (eq : ∀ j, a≤j → j<a+x*q*m → z.mem j=s.mem j) :
    Rect z m a (q*m) m A := by
  intro i j l hl
  have e := extent (w:=m) i j
  exact (eq _ (by omega) (by omega)).trans (old i j l hl)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1200000 in
theorem execute_run (h : Span S K n x q k m (radix U n)) (b : Base n s)
    (r : Before s x q k m (K^m)) (hm : M≤n^2) (hc : matchingCount n≤n)
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {G : Vertex n → Fin q → ℤ} {rows : Fin x → Fin M}
    (old : Compiled s tag P Q G) (out : ∀ i : Fin x, s.mem (265*n^5+i.val)=(rows i).val)
    (small : ∀ i j, 2*(PJ.Row P Q (output G) (rows i) j).natAbs<n^10)
    (B : Matrix (Fin q) (Fin k) ℤ) (u : Rect s (K^m) (312*n^5) (k*K^m) (K^m) B) :
    ∃ t≤executeTime S K n x q m, ∃ z, Exec U X Y tape (execute S K) s t z ∧
      Keep s z ∧ ReadOnly n s z ∧ Processed z x q k m (K^m) ∧
      Rect z (K^m) (311*n^5) (k*K^m) (K^m) (samples (PJ.Row P Q (output G)) rows * B) := by
  obtain ⟨hn,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩ := h.layout
  have ht := h.top
  obtain ⟨l,hl,a,ea,sa,rq,_,fa,raw⟩ := rawSamples_run U X Y tag P Q G rows h.hn h.src
    (h.count.trans v1) hm hc (by omega) tape s b old out r.qreg r.xreg
  have ra : Before a x q k m (K^m) :=
    ⟨rq,(sa _ (by decide)).trans r.wreg,(sa _ (by decide)).trans r.kreg,
      (sa _ (by decide)).trans r.xreg,(sa _ (by decide)).trans r.mreg⟩
  let A := samples (PJ.Row P Q (output G)) rows
  obtain ⟨v,ev,sv,fv,rv,va⟩ := prepare_run U X Y (dropTape tape l) a h (FM.base_keep b sa) ra A small raw
  have vb := rect_move B v u (by
    intro j lo hi;rw [fv _ (by omega),fa _ (by omega) (by omega)])
  obtain ⟨t,ht,z,ez,sz,fz,res⟩ := product_run U X Y
    (dropTape (dropTape tape l) (preTime x q (K^m))) v h (sv.base (FM.base_keep b sa)) rv A B va vb
  refine ⟨_,Nat.add_le_add hl (Nat.add_le_add_left ht _),z,.seq ea (.seq ev ez),?_,?_,?_,res⟩
  · intro j hj;rw [sz j (by omega),sv j (by omega),sa j (by omega)]
  · intro j hj c1 c2 c3
    rw [fz _ hj (by omega),fv _ (by omega),fa _ c2 (by omega)]
  · exact ⟨(sz _ (by decide)).trans rv.wreg,(sz _ (by decide)).trans rv.xreg,
      (sz _ (by decide)).trans rv.kreg,(sz _ (by decide)).trans rv.mreg,(sz _ (by decide)).trans rv.qreg⟩

end XYSort.RAM.PCols
end

-- Solutions.PColSession
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
structure Cache (s z : Data) : Prop where
  rows : z.reg 149=s.reg 34
  gaps : z.reg 150=s.reg 35
  num : z.reg 151=s.reg 38

structure Low (s : Data) (R : ℕ) : Prop where
  rows : s.reg 34<R
  gaps : s.reg 35<R
  num : s.reg 38<R

def Stored (s z : Data) := ∀ j, j<149 ∨ 151<j → z.reg j=s.reg j

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem save_run (b : Base n s) (low : Low s (radix U n)) :
    ∃ z, Exec U X Y tape (straight saveOps) s 3 z ∧ Stored s z ∧ z.mem=s.mem ∧ Cache s z := by
  let z := calculate U X Y tape s saveOps
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro l hl
    simp only [z,saveOps,calculate,Prim.eval,Data.write,if_false,show l≠149 by omega,
      show l≠150 by omega,show l≠151 by omega]
  · constructor <;> simp (config:={decide:=true}) only [z,saveOps,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,b.2.2,add_zero,Nat.mod_eq_of_lt low.rows,
      Nat.mod_eq_of_lt low.gaps,Nat.mod_eq_of_lt low.num]

theorem restore_run (h : Span S K n x q k m (radix U n)) (b : Base n s) (low : Low s (radix U n))
    (r : Before s x q k m (K^m)) (a v : Data) (sa : Stored s a) (ca : Cache s a)
    (sv : Keep a v) (t : Processed v x q k m (K^m)) :
    ∃ z, Exec U X Y tape (straight restoreOps) v 5 z ∧ Retain s z ∧ z.mem=v.mem := by
  let z := calculate U X Y tape v restoreOps
  have a9 := (sa _ (by decide)).trans b.2.2
  have v9 := (sv _ (by decide)).trans a9
  have v1 : v.reg 149=s.reg 34 := (sv _ (by decide)).trans ca.rows
  have v2 : v.reg 150=s.reg 35 := (sv _ (by decide)).trans ca.gaps
  have v3 : v.reg 151=s.reg 38 := (sv _ (by decide)).trans ca.num
  have hn := h.hn; have := h.src;have := h.dim
  have big := h.word
  have u := Nat.le_self_pow (by decide : 11≠0) n
  have qf : q<radix U n := by
    have := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤11)
    have : 2*n≤n^2 := by nlinarith
    omega
  have kf := h.dim.trans_lt qf
  have regs : z.reg 34=s.reg 34 ∧ z.reg 35=s.reg 35 ∧ z.reg 38=s.reg 38 ∧ z.reg 81=q ∧ z.reg 141=k := by
    simp (config:={decide:=true}) only [z,restoreOps,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,v9,v1,v2,v3,t.qreg,t.kreg,add_zero,Nat.mod_eq_of_lt low.rows,
      Nat.mod_eq_of_lt low.gaps,Nat.mod_eq_of_lt low.num,Nat.mod_eq_of_lt qf,Nat.mod_eq_of_lt kf,and_self]
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl⟩
  intro j hj
  by_cases a : j=34
  · subst j;exact regs.1
  by_cases c : j=35
  · subst j;exact regs.2.1
  by_cases d : j=38
  · subst j;exact regs.2.2.1
  by_cases e : j=81
  · subst j;exact regs.2.2.2.1.trans r.qreg.symm
  by_cases f : j=141
  · subst j;exact regs.2.2.2.2.trans r.kreg.symm
  simp only [z,restoreOps,calculate,Prim.eval,Data.write,if_neg a,if_neg c,if_neg d,if_neg e,if_neg f]
  exact (sv _ (by omega)).trans (sa _ (by omega))

set_option maxHeartbeats 1300000 in
theorem session_run (h : Span S K n x q k m (radix U n)) (b : Base n s) (low : Low s (radix U n))
    (r : Before s x q k m (K^m)) (hm : M≤n^2) (hc : matchingCount n≤n)
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {G : Vertex n → Fin q → ℤ} {rows : Fin x → Fin M}
    (old : Compiled s tag P Q G) (out : ∀ i : Fin x, s.mem (265*n^5+i.val)=(rows i).val)
    (small : ∀ i j, 2*(PJ.Row P Q (output G) (rows i) j).natAbs<n^10)
    (B : Matrix (Fin q) (Fin k) ℤ) (u : Rect s (K^m) (312*n^5) (k*K^m) (K^m) B) :
    ∃ t≤sessionTime S K n x q m, ∃ z, Exec U X Y tape (session S K) s t z ∧
      Retain s z ∧ ReadOnly n s z ∧
      Rect z (K^m) (311*n^5) (k*K^m) (K^m) (samples (PJ.Row P Q (output G)) rows * B) := by
  obtain ⟨a,ea,sa,ma,ca⟩ := save_run U X Y tape s b low
  have ba : Base n a := ⟨(sa _ (by decide)).trans b.1,(sa _ (by decide)).trans b.2.1,(sa _ (by decide)).trans b.2.2⟩
  have ra : Before a x q k m (K^m) := ⟨(sa _ (by decide)).trans r.qreg,(sa _ (by decide)).trans r.wreg,
    (sa _ (by decide)).trans r.kreg,(sa _ (by decide)).trans r.xreg,(sa _ (by decide)).trans r.mreg⟩
  have oa := old.copy (by have := h.hn;omega) hm
    (z:=a) (fun _ _ => congrFun ma _) (fun _ _ _ => congrFun ma _) (fun _ _ _ => congrFun ma _)
  obtain ⟨l,hl,v,ev,sv,fv,t,res⟩ := execute_run U X Y (dropTape tape 3) a h ba ra hm hc oa
    (fun i => (congrFun ma _).trans (out i)) small B (rect_move B a u fun _ _ _ => congrFun ma _)
  obtain ⟨z,ez,sz,mz⟩ := restore_run U X Y (dropTape (dropTape tape 3) l) s h b low r a v sa ca sv t
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_right hl _) _,z,.seq ea (.seq ev ez),sz,
    fun j hj hp hq hr => (congrFun mz j).trans ((fv j hj hp hq hr).trans (congrFun ma _)),
    rect_move _ z res fun _ _ _ => congrFun mz _⟩

end XYSort.RAM.PCols
end

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem Ready.move {R : ℕ} (h : Ready s D) (sp : Space D R)
    (mem : ∀ i, 260*n^5≤ i → i<266*n^5 → z.mem i=s.mem i) : Ready z D := by
  have := sp.high; have := sp.small;have := sp.pivots;have := sp.bounds.num
  have := D.bound sp.bounds
  exact ⟨⟨fun i hi => (mem _ (by unfold mark;omega) (by unfold mark;omega)).trans (h.marked.1 i hi),
    fun j => ⟨(mem _ (by unfold col;omega) (by unfold col;omega)).trans (h.marked.2 j).1,
      (mem _ (by unfold block;omega) (by unfold block;omega)).trans (h.marked.2 j).2⟩⟩,
    fun i => (mem _ (by unfold dir;omega) (by unfold dir;omega)).trans (h.offsets i),
    fun t => (mem _ (by unfold listAddr;omega) (by unfold listAddr;omega)).trans (h.times t)⟩

theorem Model.pos (h : 0<D.total) : 0<k := by
  obtain ⟨_,⟨j,_⟩,_,_⟩ := D.covered ⟨0,h⟩
  exact Nat.zero_lt_of_lt j.isLt

structure Source (N : ℕ) (s : Data) (D : Model n M k) (q m w : ℕ) (B : Matrix (Fin q) (Fin k) ℤ) : Prop where
  base : Base n s
  low : Low s N
  len : s.reg 38=D.F.ℓ
  rk : s.reg 141=k
  rq : s.reg 81=q
  details : 0<k → s.reg 140=w ∧ s.reg 147=m ∧ Rect s w (312*n^5) (k*w) w B
  calls : Samples s D
  whereAt : Located s D
  blank : ∀ i<n^2, s.mem (mark n i)=0

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1600000 in
theorem build_run (S : Scheme) (K : ℕ) (sp : Space D (radix U n))
    (span : 0<D.total → Span S K n D.total q k m (radix U n)) (hc : matchingCount n≤n)
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {G : Vertex n → Fin q → ℤ}
    (old : Compiled s tag P Q G)
    (small : ∀ i j, 2*(PJ.Row P Q (output G) (D.time i) j).natAbs<n^10)
    (B : Matrix (Fin q) (Fin k) ℤ) (src : Source (radix U n) s D q m (K^m) B) :
    ∃ t≤buildTime S K n D.total q m, ∃ z, Exec U X Y tape (build S K) s t z ∧
      Retain s z ∧ FrameOut n s z ∧ Ready z D ∧
      Rect z (K^m) (311*n^5) (k*K^m) (K^m) (samples (PJ.Row P Q (output G)) D.time * B) := by
  obtain ⟨l,hl,a,ea,sa,fa,rx,va⟩ :=
    gather_run U X Y tape s sp src.calls src.whereAt src.base src.len src.rk src.blank
  have b := sa.base src.base
  unfold buildTime
  by_cases empty : D.total=0
  · rw [if_pos empty]
    refine ⟨l+(1+0),by omega,a,.seq ea (.ifTrue (by have := b.2.2;omega) .skip),
      fun j hj => sa j (by omega), fun j _ _ _ hj _ => fa j (by omega),va,?_⟩
    intro i;have := i.isLt;omega
  have hpos : 0<D.total := by omega
  have h := span hpos
  have hn := h.hn
  have hi := h.layout.2.2.2.2.1
  obtain ⟨rw',rm,ub⟩ := src.details (Model.pos hpos)
  have ra : Before a D.total q k m (K^m) := ⟨(sa _ (by decide)).trans src.rq,
    (sa _ (by decide)).trans rw',(sa _ (by decide)).trans src.rk,rx,(sa _ (by decide)).trans rm⟩
  have la : Low a (radix U n) := ⟨(sa _ (by decide)).trans_lt src.low.rows,
    (sa _ (by decide)).trans_lt src.low.gaps,(sa _ (by decide)).trans_lt src.low.num⟩
  have lb : n≤n^5 := Nat.le_self_pow (by decide) _
  have oa := old.copy (by omega) sp.rows (z:=a)
    (fun j jh => fa _ (by omega)) (fun j _ jh => fa _ (by unfold sizePtr at jh;omega))
    (fun j _ jh => fa _ (by unfold sizePtr at jh;omega))
  have ba := rect_move B a ub (fun j lo _ => fa _ (by omega))
  obtain ⟨t,ht,z,ez,sz,fz,res⟩ := session_run U X Y (dropTape (dropTape tape l) 1) a
    h b la ra sp.rows hc oa va.times small B ba
  rw [if_neg empty]
  refine ⟨l+(1+t+1),by omega,z,.seq ea (.ifFalse (by have := b.2.2;omega) ez),
    fun j hj => (sz _ hj).trans (sa _ (by omega)),?_,?_,res⟩
  · intro j hj m1 m2 m3 m4
    rw [fz j hj m1 m2 m4,fa j (by omega)]
  · exact va.move sp (fun j lo hi => fz _ (by omega) (by omega) (by omega) (by omega))

end XYSort.RAM.PCols
end

-- Solutions.PColFrozen
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q x m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem power_limit (hn : 5000≤n) (hk : k≤n^2) (hw : 0<k → W≤n) :
    k*W≤n^5 ∧ (0<k → k*W+W≤n^5) ∧ 5000*n^5≤n^6 := by
  have ⟨a,b,c,e,f,_⟩ := cap_powers hn
  have l (pos : 0<k) : k*W+W≤n^5 := by
    have u := (Nat.mul_le_mul hk (hw pos)).trans_eq (show n^2*n=n^3 by ring)
    have := hw pos;omega
  refine ⟨?_,l,f⟩
  by_cases pos : 0<k
  · exact (Nat.le_add_right _ _).trans (l pos)
  · simp [show k=0 by omega]

section
variable {l : ℕ} {G : Type} [Fintype G] {good : Finset (Fin M)} {time : G → Fin M}
    {A : Plan M G} {c : Fin M → G → ℤ} {g : Fin M → Fin q → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "L" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
set_option maxHeartbeats 480000 in
theorem fractions (v : V) (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    Fractions L q (den g A.P) (samples g (L).time * kernel g A.P) := by
  have good' (i : Fin (L).total) := model_good (R:=R) (e:=e) (rank:=rank) (y:=y) i
  refine ⟨(den_bounds v.basis hn mass).1,den_size v.basis hn mass,product_size v hn mass good',?_,?_⟩
  · intro i j same
    obtain ⟨x,eq,_⟩ := model_columns (R:=R) (e:=e) (rank:=rank) (y:=y) i j same
    exact eq.symm.trans_lt x.isLt
  · intro i act r j same x hx
    rw [product_eq v.basis good',Model.time_index]
    have p : (den g A.P : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (den_bounds v.basis hn mass).1)
    rw [mul_div_cancel_right₀ _ p]
    exact (model_entry (R:=R) (e:=e) (rank:=rank) (y:=y) v i j same x hx (y i r)).symm

end
end XYSort.RAM.PCols
end

-- Solutions.PColFinal
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem small_entry {u : Fin q → ℤ} (hn : 5000≤n) (hu : Forest.mass u ≤ n^4)
    (j : Fin q) : 2*(u j).natAbs < n^10 := by
  have h : (u j).natAbs ≤ Forest.mass u :=
    single_le_sum (f:=fun j => (u j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hp : 0<n^4 := by positivity
  obtain ⟨_,_,_,a,b,c,d,e,f,_⟩ := cap_powers hn
  omega

section
variable {l : ℕ} {G : Type} [Fintype G] {good : Finset (Fin M)} {time : G → Fin M}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {V : Vertex n → Fin q → ℤ}
local notation "L" => (model n A c R e y rank)
local notation "g" => (PJ.Row P Q (output V))
local notation "C" => (arena S K n q (Finset.card (Plan.P A)))
set_option maxHeartbeats 1500000 in
theorem run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (ad : Admissible S K n) (hf : capFactor S K≤U.factor)
    (hq : q≤sourceLimit n) (hc : matchingCount n≤n) (sp : Space L (radix U n))
    (v : Valid A n (Hpar n) (digitDepth n) digitRounds good time g c)
    (mass : ∀ t∈good, Forest.mass (g t)≤n^4) (hw : A.w=Gram.weights n g A.P)
    (old : Compiled s tag P Q V)
    (src : Source (radix U n) s L q (C).m (C).q (kernel g A.P))
    (d : 0<A.P.card → Code s (C).q (300*n^5+A.P.card*(C).q) (den g A.P)) :
    ∃ t≤buildFactor S K*n^2, ∃ z, Exec U X Y tape (build S K) s t z ∧
      Retain s z ∧ FrameOut n s z ∧ Frozen z L q (C).q := by
  have hn := sp.hn
  have dim := v.basis.size
  have lim := model_total (R:=R) (e:=e) (y:=y) (rank:=rank) v (by omega) mass hw
  have hspan (h : 0<(L).total) := ad.span U hf q A.P.card _ hq (Model.pos h) dim h lim
  have cost := ad.cost q A.P.card _ hq dim (fun h => Model.pos (D:=L) h) lim
  have small (i : Fin (L).total) := small_entry hn (mass _ (model_good (y:=y) (rank:=rank) i))
  obtain ⟨t,ht,z,ez,sz,fz,ready,rect⟩ := build_run U X Y tape s S K sp hspan hc old small
    (kernel g A.P) src
  refine ⟨t,ht.trans cost,z,ez,sz,fz,_,_,fractions v (by omega) mass,⟨ready,?_,rect⟩⟩
  intro pos j hj
  obtain ⟨_,le,b⟩ := power_limit hn sp.pivots (fun h => ad.width q _ hq h dim)
  have := le pos
  exact (fz _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (d pos j hj)

end
end XYSort.RAM.PCols
end

-- Solutions.GramPivot
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
theorem Supported.large (h : Supported S H n U) : 50000≤n :=
  (by decide : 50000≤2^1000).trans h.hn

theorem Supported.rad (h : Supported S H n U) : 500*n^5<radix U n := by
  have hn := h.toPhase.big
  obtain ⟨a,b,c,d,f,_⟩ := cap_powers hn
  exact lt_of_le_of_lt (by omega) h.sp.rad

theorem Sampled.pcolSource (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (hn : 5000≤n) (hm : M≤n^2) (cap : 500*n^5<radix U n) :
    PCols.Source (radix U n) z m₀ q₀ (a₀).m (a₀).q (PCols.kernel g₀ J) ∧
    (0<J.card → FP.Code z (a₀).q (300*n^5+J.card*(a₀).q) (PCols.den g₀ J)) := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  have count : (G∪J).card≤M := by simpa using card_le_univ (G∪J)
  have lenVal : z.reg 38=l := h.part.length
  have small : l≤n^2 := h.bounds.num
  have low : PCols.Low z (radix U n) := by
    have := h.survey.rows
    have := h.survey.built.count
    constructor <;> omega
  have valid := h.matrix old
  refine ⟨⟨h.survey.base,low,lenVal,h.rank,h.source,?_,PCols.model_samples h.part h.calls,
    (h.site old hn hm).location valid,?_⟩,?_⟩
  · intro pos
    change 0<J.card at pos
    have hw := h.width
    have hd := h.depth
    have t := h.survey.keep.target
    simp only [fullWidth,fullDepth,if_neg pos.ne'] at hw hd t
    exact ⟨hw,hd,t⟩
  · intro i hi
    exact h.survey.frame.blank hn hm old _ (by unfold PCols.mark;omega) (by unfold PCols.mark;omega)
  · intro pos
    change 0<J.card at pos
    have code := h.survey.keep.dets J.card le_rfl
    simp only [fullWidth,if_neg pos.ne'] at code
    exact code



end
end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
set_option maxHeartbeats 1400000 in
theorem solution (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) :
    ∃ t≤PCols.buildFactor S H*n^2, ∃ z, Exec U X Y tape (PCols.build S H) v t z ∧
      PCols.Retain v z ∧ PCols.FrameOut n v z ∧ PCols.Frozen z m₀ q₀ (a₀).q := by
  have hn := ph.large
  have val := h.matrix old
  have qle := old.selection.system.inputCount.le
  have cnt := (old.extended (by omega) ph.few).gapCount
  have site := h.site old (by omega) hm
  have space : PCols.Space m₀ (radix U n) :=
    site.space_of_cols val hn hm ph.rad h.bounds (old.selection.basis.size.trans old.small)
      (by simpa only [Fintype.card_coe] using cnt)
  obtain ⟨src,d⟩ := h.pcolSource old (by omega) hm ph.rad
  exact PCols.run U X Y tape v ph.ad ph.hf qle ph.hc space val old.selection.mass rfl
    h.survey.keep.compiled src d
end
end
