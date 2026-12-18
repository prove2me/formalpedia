-- Prove2me | solution 1 for FullyConnectedAreaLaw.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:02:42.167503+00:00
-- url     : https://prove2.me/submissions/b5bb0884-d506-4c99-8088-76e66590beb3

import Theorems.hex_4f.hex_b1.Thm_QAlgorithms_Arunachalam_vnEntropy_subadditive
import Theorems.hex_8b.hex_3d.Thm_FullyConnectedAreaLaw_lemma_2
import Theorems.hex_13.hex_a4.Thm_FullyConnectedAreaLaw_proposition_1
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw
namespace W56A

open Classical

variable {n d : ℕ}

/-- restriction of a configuration to `i^c` -/
def rst (i : Fin n) (x : Cfg n d) : {j : Fin n // j ≠ i} → Fin d := fun j => x j.1

lemma glue1_self (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) :
    glue1 i s b i = s := by simp [glue1]

lemma glue1_ne (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) (j : Fin n)
    (hj : j ≠ i) : glue1 i s b j = b ⟨j, hj⟩ := by simp [glue1, hj]

lemma glue1_rst (i : Fin n) (x : Cfg n d) : glue1 i (x i) (rst i x) = x := by
  funext j; by_cases hj : j = i
  · subst hj; simp [glue1]
  · simp [glue1, hj, rst]

lemma rst_glue1 (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) :
    rst i (glue1 i s b) = b := by
  funext j; simp [rst, glue1, j.2]

/-- splitting a configuration at site `i` -/
def eSplit (i : Fin n) : Fin d × ({j : Fin n // j ≠ i} → Fin d) ≃ Cfg n d where
  toFun p := glue1 i p.1 p.2
  invFun x := (x i, rst i x)
  left_inv p := by simp [glue1_self, rst_glue1]
  right_inv x := glue1_rst i x

lemma sum_cfg {M : Type*} [AddCommMonoid M] (i : Fin n) (f : Cfg n d → M) :
    ∑ x, f x = ∑ s, ∑ b, f (glue1 i s b) := by
  rw [← (eSplit i).sum_comp, Fintype.sum_prod_type]; rfl

lemma siteOp_glue (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (s t : Fin d)
    (b b' : {j : Fin n // j ≠ i} → Fin d) :
    siteOp i u (glue1 i s b) (glue1 i t b') = if b = b' then u s t else 0 := by
  unfold siteOp
  by_cases h : b = b'
  · subst h; rw [if_pos (fun j hj => by rw [glue1_ne _ _ _ _ hj, glue1_ne _ _ _ _ hj]), if_pos rfl,
      glue1_self, glue1_self]
  · rw [if_neg h, if_neg]
    intro hc; apply h; funext j
    have := hc j.1 j.2
    rwa [glue1_ne _ _ _ _ j.2, glue1_ne _ _ _ _ j.2] at this

lemma siteOp_mulVec (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (v : Vec n d) (s : Fin d)
    (b : {j : Fin n // j ≠ i} → Fin d) :
    (siteOp i u *ᵥ v) (glue1 i s b) = ∑ t, u s t * v (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' => by rw [siteOp_glue, if_neg (Ne.symm hb'), zero_mul])
    (by simp), siteOp_glue, if_pos rfl]

lemma siteOp_mul (i : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  ext x y
  rw [← glue1_rst i x, ← glue1_rst i y]
  simp only [Matrix.mul_apply]
  rw [sum_cfg i]
  simp only [siteOp_glue, Matrix.mul_apply]
  by_cases h : rst i x = rst i y
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (rst i x) (fun b' _ hb' => by rw [if_neg (Ne.symm hb'), zero_mul])
      (by simp), if_pos rfl, if_pos h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b' _ => ?_
    by_cases h1 : rst i x = b'
    · subst h1; rw [if_neg h, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma siteOp_one (i : Fin n) : siteOp i (1 : Matrix (Fin d) (Fin d) ℂ) = (1 : Op n d) := by
  ext x y
  simp only [siteOp, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (funext fun j => by by_cases hj : j = i; · subst hj; exact h2
                                       · exact h1 j hj) h
    · rfl
    · rfl

lemma siteOp_add (i : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (A + B) = siteOp i A + siteOp i B := by
  ext x y; simp only [siteOp, Matrix.add_apply]; split_ifs <;> simp

lemma siteOp_smul (i : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext x y; simp only [siteOp, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma siteOp_sub (i : Fin n) (A B : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (A - B) = siteOp i A - siteOp i B := by
  ext x y; simp only [siteOp, Matrix.sub_apply]; split_ifs <;> simp

lemma siteOp_ct (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  ext x y
  simp only [siteOp, Matrix.conjTranspose_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, if_pos (fun j hj => (h j hj).symm)]
  · rw [if_neg h, if_neg (fun h' => h fun j hj => (h' j hj).symm), star_zero]


section norms
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vnorm_eq (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]; unfold vnorm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_norm_sq]

lemma vnorm_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_sq (v : ι → ℂ) : vnorm v ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  unfold vnorm; rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_norm_sq]

lemma mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) : vnorm (A *ᵥ v) ≤ opNorm A * vnorm v := by
  rw [vnorm_eq, vnorm_eq, opNorm, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

lemma opNorm_le_of {A : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, vnorm (A *ᵥ v) ≤ C * vnorm v) : opNorm A ≤ C := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have := h (WithLp.ofLp x)
  rw [vnorm_eq, vnorm_eq, WithLp.toLp_ofLp] at this
  exact this

lemma opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A := norm_nonneg _

lemma inner_eq (v w : ι → ℂ) :
    inner v w = @Inner.inner ℂ _ _ (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) := by
  rw [EuclideanSpace.inner_toLp_toLp]; unfold inner dotProduct
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_comm]

lemma inner_le (v w : ι → ℂ) : ‖inner v w‖ ≤ vnorm v * vnorm w := by
  rw [inner_eq, vnorm_eq, vnorm_eq]; exact norm_inner_le_norm _ _

lemma inner_mulVec (A : Matrix ι ι ℂ) (v w : ι → ℂ) :
    inner v (A *ᵥ w) = inner (Aᴴ *ᵥ v) w := by
  unfold inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
    star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma inner_self_eq (v : ι → ℂ) : inner v v = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  rw [vnorm_sq]; unfold inner
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

lemma opNorm_mul_le (A B : Matrix ι ι ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_add_le (A B : Matrix ι ι ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_add]; exact norm_add_le _ _

lemma opNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm; rw [map_smul]; exact norm_smul _ _

lemma opNorm_sub_le (A B : Matrix ι ι ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opNorm_one_le : opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  refine opNorm_le_of zero_le_one fun v => by simp

end norms


section site2

lemma sq_le_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

lemma opNorm_siteOp_le (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (siteOp i u) ≤ opNorm u := by
  refine opNorm_le_of (opNorm_nonneg u) fun v => ?_
  refine sq_le_of_sq (vnorm_nonneg _) (mul_nonneg (opNorm_nonneg u) (vnorm_nonneg v)) ?_
  rw [mul_pow, vnorm_sq, vnorm_sq, sum_cfg i, sum_cfg i, Finset.sum_comm,
    Finset.sum_comm (f := fun s b => ‖v (glue1 i s b)‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := mulVec_le u (fun t => v (glue1 i t b))
  have h2 : vnorm (u *ᵥ fun t => v (glue1 i t b)) ^ 2 ≤
      (opNorm u * vnorm (fun t => v (glue1 i t b))) ^ 2 :=
    pow_le_pow_left₀ (vnorm_nonneg _) h1 2
  rw [mul_pow, vnorm_sq, vnorm_sq] at h2
  simp only [siteOp_mulVec]
  simpa [Matrix.mulVec, dotProduct] using h2

lemma expect_siteOp (i : Fin n) (X : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) :
    expect (siteOp i X) Ω = (X * siteState Ω i).trace := by
  unfold expect inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, siteState,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma expect_siteOp_inv (i : Fin n) (X u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d)
    (hu : star u * u = 1) (hinv : u * siteState Ω i * star u = siteState Ω i) :
    expect (siteOp i (star u * X * u)) Ω = expect (siteOp i X) Ω := by
  rw [expect_siteOp, expect_siteOp]
  have e1 : star u * X * u * siteState Ω i = (star u * X) * (u * siteState Ω i) := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, show u * siteState Ω i * (star u * X) =
    (u * siteState Ω i * star u) * X by simp only [Matrix.mul_assoc], hinv,
    Matrix.trace_mul_comm]

end site2


section pme

/-- the partial matrix element `⟨a|H|b⟩_i ⊗ 1_i` -/
def pme (i : Fin n) (a b : Fin d) (H : Op n d) : Op n d :=
  Matrix.of fun x y => if x i = y i then H (glue1 i a (rst i x)) (glue1 i b (rst i y)) else 0

lemma pme_glue (i : Fin n) (a b : Fin d) (H : Op n d) (s t : Fin d)
    (β β' : {j : Fin n // j ≠ i} → Fin d) :
    pme i a b H (glue1 i s β) (glue1 i t β') = if s = t then H (glue1 i a β) (glue1 i b β') else 0 := by
  simp [pme, glue1_self, rst_glue1]

lemma op_ext (i : Fin n) {M N : Op n d}
    (h : ∀ s t β β', M (glue1 i s β) (glue1 i t β') = N (glue1 i s β) (glue1 i t β')) : M = N := by
  ext x y; rw [← glue1_rst i x, ← glue1_rst i y]; exact h _ _ _ _

lemma mul_glue (i : Fin n) (M N : Op n d) (s t : Fin d) (β β' : {j : Fin n // j ≠ i} → Fin d) :
    (M * N) (glue1 i s β) (glue1 i t β') =
      ∑ s', ∑ γ, M (glue1 i s β) (glue1 i s' γ) * N (glue1 i s' γ) (glue1 i t β') := by
  rw [Matrix.mul_apply, sum_cfg i]

lemma decomp (i : Fin n) (H : Op n d) :
    H = ∑ a, ∑ b, siteOp i (Matrix.single a b 1) * pme i a b H := by
  refine op_ext i fun s t β β' => ?_
  simp only [Matrix.sum_apply, mul_glue, siteOp_glue, pme_glue, Matrix.single_apply]
  simp [ite_and, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma siteOp_pme_comm (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) (H : Op n d) :
    siteOp i u * pme i a b H = pme i a b H * siteOp i u := by
  refine op_ext i fun s t β β' => ?_
  simp only [mul_glue, siteOp_glue, pme_glue]
  rw [Finset.sum_comm, Finset.sum_eq_single β (fun γ _ hγ => Finset.sum_eq_zero fun s' _ => by
    simp [Ne.symm hγ]) (by simp)]
  rw [Finset.sum_comm, Finset.sum_eq_single β' (fun γ _ hγ => Finset.sum_eq_zero fun s' _ => by
    simp [hγ]) (by simp)]
  rw [Finset.sum_eq_single t (fun s' _ hs' => by simp [hs']) (by simp)]
  rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [Ne.symm hs']) (by simp)]
  simp [mul_comm]

lemma pme_ct (i : Fin n) (a b : Fin d) (H : Op n d) : (pme i a b H)ᴴ = pme i b a Hᴴ := by
  refine op_ext i fun s t β β' => ?_
  simp only [Matrix.conjTranspose_apply, pme_glue]
  by_cases h : s = t
  · subst h; simp
  · simp [h, Ne.symm h]

lemma pme_add (i : Fin n) (a b : Fin d) (H K : Op n d) :
    pme i a b (H + K) = pme i a b H + pme i a b K := by
  ext x y; simp only [pme, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma pme_smul (i : Fin n) (a b : Fin d) (c : ℂ) (H : Op n d) :
    pme i a b (c • H) = c • pme i a b H := by
  ext x y; simp only [pme, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma pme_sum (i : Fin n) (a b : Fin d) {α : Type*} (s : Finset α) (H : α → Op n d) :
    pme i a b (∑ z ∈ s, H z) = ∑ z ∈ s, pme i a b (H z) := by
  ext x y; simp only [pme, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp

end pme


section pme2

lemma opNorm_pme_le (i : Fin n) (a b : Fin d) (H : Op n d) : opNorm (pme i a b H) ≤ opNorm H := by
  refine opNorm_le_of (opNorm_nonneg H) fun v => ?_
  refine sq_le_of_sq (vnorm_nonneg _) (mul_nonneg (opNorm_nonneg H) (vnorm_nonneg v)) ?_
  rw [mul_pow, vnorm_sq, vnorm_sq, sum_cfg i, sum_cfg i, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  set W : Vec n d := fun x => if x i = b then v (glue1 i s (rst i x)) else 0 with hW
  have hHW : ∀ β, (H *ᵥ W) (glue1 i a β) = (pme i a b H *ᵥ v) (glue1 i s β) := by
    intro β
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_cfg i, sum_cfg i]
    rw [Finset.sum_eq_single b (fun t _ ht => Finset.sum_eq_zero fun β' _ => by
      simp [hW, glue1_self, ht]) (by simp)]
    rw [Finset.sum_eq_single s (fun t _ ht => Finset.sum_eq_zero fun β' _ => by
      rw [pme_glue, if_neg (Ne.symm ht), zero_mul]) (by simp)]
    refine Finset.sum_congr rfl fun β' _ => ?_
    simp [hW, glue1_self, rst_glue1, pme_glue]
  have h1 : ∑ β, ‖(pme i a b H *ᵥ v) (glue1 i s β)‖ ^ 2 ≤ vnorm (H *ᵥ W) ^ 2 := by
    rw [vnorm_sq, sum_cfg i]
    simp_rw [← hHW]
    exact Finset.single_le_sum (f := fun t => ∑ β, ‖(H *ᵥ W) (glue1 i t β)‖ ^ 2)
      (fun t _ => Finset.sum_nonneg fun β _ => by positivity) (Finset.mem_univ a)
  have h2 : vnorm (H *ᵥ W) ^ 2 ≤ (opNorm H * vnorm W) ^ 2 :=
    pow_le_pow_left₀ (vnorm_nonneg _) (mulVec_le H W) 2
  have h3 : vnorm W ^ 2 = ∑ β, ‖v (glue1 i s β)‖ ^ 2 := by
    rw [vnorm_sq, sum_cfg i]
    rw [Finset.sum_eq_single b (fun t _ ht => Finset.sum_eq_zero fun β' _ => by
      simp [hW, glue1_self, ht]) (by simp)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [hW, glue1_self, rst_glue1]
  calc ∑ β, ‖(pme i a b H *ᵥ v) (glue1 i s β)‖ ^ 2 ≤ (opNorm H * vnorm W) ^ 2 := h1.trans h2
    _ = opNorm H ^ 2 * ∑ β, ‖v (glue1 i s β)‖ ^ 2 := by rw [mul_pow, h3]

/-- an operator supported away from `i` acts diagonally in the site-`i` index -/
lemma supp_glue {G : Op n d} {Z : Finset (Fin n)} (hG : IsSupportedOn G Z) (i : Fin n)
    (hi : i ∉ Z) : ∃ K : ({j : Fin n // j ≠ i} → Fin d) → ({j : Fin n // j ≠ i} → Fin d) → ℂ,
      ∀ s t β β', G (glue1 i s β) (glue1 i t β') = if s = t then K β β' else 0 := by
  obtain ⟨oZ, hoZ⟩ := hG
  refine ⟨fun β β' => if h : 0 < d then G (glue1 i ⟨0, h⟩ β) (glue1 i ⟨0, h⟩ β') else 0,
    fun s t β β' => ?_⟩
  simp only [dif_pos (Fin.pos s)]
  have hZi : ∀ j : ↥Z, j.1 ≠ i := fun j h => hi (h ▸ j.2)
  rw [hoZ, hoZ]
  have hval : ∀ (s' : Fin d) (γ : {j : Fin n // j ≠ i} → Fin d),
      (fun j : ↥Z => glue1 i s' γ j) = (fun j : ↥Z => γ ⟨j.1, hZi j⟩) := by
    intro s' γ; funext j; rw [glue1_ne _ _ _ _ (hZi j)]
  simp only [hval]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl]
    congr 1
    apply propext
    constructor
    · intro h j hj
      by_cases hji : j = i
      · subst hji; simp [glue1_self]
      · rw [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji]
        have := h j hj; rwa [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji] at this
    · intro h j hj
      by_cases hji : j = i
      · subst hji; simp [glue1_self]
      · rw [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji]
        have := h j hj; rwa [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji] at this
  · rw [if_neg hst, if_neg]
    intro h
    have := h i hi
    rw [glue1_self, glue1_self] at this
    exact hst this

lemma siteOp_comm_supp (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) {G : Op n d}
    {Z : Finset (Fin n)} (hG : IsSupportedOn G Z) (hi : i ∉ Z) :
    siteOp i u * G = G * siteOp i u := by
  obtain ⟨K, hK⟩ := supp_glue hG i hi
  refine op_ext i fun s t β β' => ?_
  simp only [mul_glue, siteOp_glue, hK]
  rw [Finset.sum_comm, Finset.sum_eq_single β (fun γ _ hγ => Finset.sum_eq_zero fun s' _ => by
    simp [Ne.symm hγ]) (by simp)]
  rw [Finset.sum_comm, Finset.sum_eq_single β' (fun γ _ hγ => Finset.sum_eq_zero fun s' _ => by
    simp [hγ]) (by simp)]
  rw [Finset.sum_eq_single t (fun s' _ hs' => by simp [hs']) (by simp)]
  rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [Ne.symm hs']) (by simp)]
  simp [mul_comm]

end pme2


section supp

lemma pme_supp {H : Op n d} {Z : Finset (Fin n)} (hH : IsSupportedOn H Z) (i : Fin n) (hi : i ∈ Z)
    (a b : Fin d) : IsSupportedOn (pme i a b H) (Z.erase i) := by
  obtain ⟨oZ, hoZ⟩ := hH
  refine ⟨fun α β => oZ (fun j : ↥Z => if h : j.1 = i then a else α ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩)
    (fun j : ↥Z => if h : j.1 = i then b else β ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩),
    fun x y => ?_⟩
  simp only [pme, Matrix.of_apply]
  rw [hoZ]
  have e1 : (fun j : ↥Z => glue1 i a (rst i x) j) =
      (fun j : ↥Z => if h : j.1 = i then a else
        (fun j : ↥(Z.erase i) => x j) ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩) := by
    funext j; by_cases h : j.1 = i
    · simp [h, glue1_self]
    · simp [h, glue1_ne _ _ _ _ h, rst]
  have e2 : (fun j : ↥Z => glue1 i b (rst i y) j) =
      (fun j : ↥Z => if h : j.1 = i then b else
        (fun j : ↥(Z.erase i) => y j) ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩) := by
    funext j; by_cases h : j.1 = i
    · simp [h, glue1_self]
    · simp [h, glue1_ne _ _ _ _ h, rst]
  rw [e1, e2]
  by_cases hc : ∀ j, j ∉ Z.erase i → x j = y j
  · rw [if_pos hc, if_pos (hc i (by simp)), if_pos]
    intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    rw [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji]
    exact hc j (by simp [hj])
  · rw [if_neg hc]
    by_cases hxi : x i = y i
    · rw [if_pos hxi, if_neg]
      intro h; apply hc; intro j hj
      by_cases hji : j = i
      · subst hji; exact hxi
      · have hjZ : j ∉ Z := by simpa [hji] using hj
        have := h j hjZ
        rwa [glue1_ne _ _ _ _ hji, glue1_ne _ _ _ _ hji] at this
    · rw [if_neg hxi]

lemma single_site {H : Op n d} (i : Fin n) (hH : IsSupportedOn H {i}) :
    ∃ o : Matrix (Fin d) (Fin d) ℂ, H = siteOp i o := by
  obtain ⟨oZ, hoZ⟩ := hH
  refine ⟨fun s t => oZ (fun _ => s) (fun _ => t), ?_⟩
  ext x y
  rw [hoZ]
  simp only [siteOp, Finset.mem_singleton]
  have e : ∀ z : Cfg n d, (fun j : ↥({i} : Finset (Fin n)) => z j) = (fun _ => z i) := by
    intro z; funext j; have := Finset.mem_singleton.mp j.2; rw [this]
  rw [e x, e y]

end supp


section ineq
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma expect_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) : expect (A + B) v = expect A v + expect B v := by
  unfold expect inner; rw [Matrix.add_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_add]

lemma expect_sub (A B : Matrix ι ι ℂ) (v : ι → ℂ) : expect (A - B) v = expect A v - expect B v := by
  unfold expect inner; rw [Matrix.sub_mulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_sub]

lemma expect_smul (c : ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) : expect (c • A) v = c * expect A v := by
  unfold expect inner; rw [Matrix.smul_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; simp; ring

lemma expect_one (v : ι → ℂ) (hv : vnorm v = 1) : expect 1 v = 1 := by
  unfold expect; rw [Matrix.one_mulVec, inner_self_eq, hv]; simp

lemma expect_herm_real {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (v : ι → ℂ) :
    ((expect A v).re : ℂ) = expect A v := by
  have h : star (expect A v) = expect A v := by
    unfold expect
    conv_rhs => rw [inner_mulVec, hA]
    unfold inner; rw [star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_comm]
  have := Complex.conj_eq_iff_re.mp h
  exact this

lemma vnorm_sq_inner (w : ι → ℂ) : (vnorm w ^ 2 : ℝ) = (inner w w).re := by
  rw [inner_self_eq, Complex.ofReal_re]

/-- the variance as a squared norm -/
lemma var_eq {G : Matrix ι ι ℂ} (hG : Gᴴ = G) (v : ι → ℂ) (hv : vnorm v = 1) :
    vnorm ((G - ((expect G v).re : ℂ) • 1) *ᵥ v) ^ 2 =
      (expect (G * G) v).re - (expect G v).re ^ 2 := by
  set g : ℝ := (expect G v).re with hg
  have hGt : (G - (g : ℂ) • 1)ᴴ = G - (g : ℂ) • 1 := by
    rw [Matrix.conjTranspose_sub, hG, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have e : (G - (g : ℂ) • 1) * (G - (g : ℂ) • 1) =
      G * G - (2 * (g : ℂ)) • G + ((g : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    module
  have hE : expect G v = (g : ℂ) := (expect_herm_real hG v).symm
  rw [vnorm_sq_inner]
  have h2 : inner ((G - (g : ℂ) • 1) *ᵥ v) ((G - (g : ℂ) • 1) *ᵥ v) =
      expect ((G - (g : ℂ) • 1) * (G - (g : ℂ) • 1)) v := by
    unfold expect
    conv_lhs => rw [← hGt]
    rw [← inner_mulVec, hGt, Matrix.mulVec_mulVec]
  rw [h2, e, expect_add, expect_sub, expect_smul, expect_smul, expect_one v hv, hE]
  have hg2 : ((g : ℂ) ^ 2).re = g ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hg2]
  norm_num
  ring

lemma opNorm_ct (A : Matrix ι ι ℂ) : opNorm Aᴴ = opNorm A := by
  unfold opNorm; rw [← Matrix.star_eq_conjTranspose, map_star,
    ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint.norm_map _

lemma opNorm_proj_le {P : Matrix ι ι ℂ} (hH : Pᴴ = P) (hP : P * P = P) : opNorm P ≤ 1 := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P
  have hT : star T * T = T := by
    rw [← map_star, Matrix.star_eq_conjTranspose, hH, ← map_mul, hP]
  have h := CStarRing.norm_star_mul_self (x := T)
  rw [hT] at h
  by_cases h0 : ‖T‖ = 0
  · rw [h0]; exact zero_le_one
  · have : ‖T‖ = 1 := by
      have := mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
      exact this
    rw [this]

end ineq


section three
set_option linter.unusedSectionVars false

lemma ketbra_proj (e : Fin d → ℂ) (he : star e ⬝ᵥ e = 1) :
    (Matrix.vecMulVec e (star e))ᴴ = Matrix.vecMulVec e (star e) ∧
    Matrix.vecMulVec e (star e) * Matrix.vecMulVec e (star e) = Matrix.vecMulVec e (star e) := by
  constructor
  · ext i j; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have : ∑ x, e i * star (e x) * (e x * star (e j)) = e i * star (e j) * (star e ⬝ᵥ e) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [this, he, mul_one]

lemma ketbra_proj' (e : Fin d → ℂ) (he : star e ⬝ᵥ e = 1) :
    (1 - Matrix.vecMulVec e (star e))ᴴ = 1 - Matrix.vecMulVec e (star e) ∧
    (1 - Matrix.vecMulVec e (star e)) * (1 - Matrix.vecMulVec e (star e)) =
      1 - Matrix.vecMulVec e (star e) := by
  obtain ⟨h1, h2⟩ := ketbra_proj e he
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero]

lemma siteOp_mulVec_le (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) (v : Vec n d) :
    vnorm (siteOp i A *ᵥ v) ≤ opNorm A * vnorm v :=
  (mulVec_le _ v).trans (mul_le_mul_of_nonneg_right (opNorm_siteOp_le i A) (vnorm_nonneg v))

lemma three_term (i : Fin n) (Y : Matrix (Fin d) (Fin d) ℂ) (e : Fin d → ℂ)
    (he : star e ⬝ᵥ e = 1) (hY : star e ⬝ᵥ (Y *ᵥ e) = 0) (G : Op n d) (hGH : Gᴴ = G)
    (hcomm : ∀ A, siteOp i A * G = G * siteOp i A) (φ : Vec n d) :
    ‖inner φ ((siteOp i Y * G) *ᵥ φ)‖ ≤
      3 * opNorm Y * vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ φ) * vnorm (G *ᵥ φ) := by
  set P := Matrix.vecMulVec e (star e) with hPdef
  set Q := 1 - P with hQdef
  obtain ⟨hPH, hPP⟩ := ketbra_proj e he
  have hQH : Qᴴ = Q := by rw [hQdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQQ : Q * Q = Q := by
    rw [hQdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hPn : opNorm P ≤ 1 := opNorm_proj_le hPH hPP
  have hQn : opNorm Q ≤ 1 := opNorm_proj_le hQH hQQ
  have hPYP : P * Y * P = 0 := by
    ext a b
    simp only [hPdef, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have : ∑ x, (∑ y, e a * star (e y) * Y y x) * (e x * star (e b)) =
        e a * star (e b) * (star e ⬝ᵥ (Y *ᵥ e)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_; ring
    rw [this, hY, mul_zero]
  have hdec : Y = P * Y * Q + Q * Y * P + Q * Y * Q := by
    have h1 : Y = (P + Q) * Y * (P + Q) := by
      rw [hQdef, add_sub_cancel, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [h1]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPYP, zero_add]
    abel
  set q := vnorm (siteOp i Q *ᵥ φ)
  set g := vnorm (G *ᵥ φ)
  have hq : 0 ≤ q := vnorm_nonneg _
  have hg : 0 ≤ g := vnorm_nonneg _
  have hY0 : 0 ≤ opNorm Y := opNorm_nonneg Y
  -- term 1
  have t1 : ‖inner φ ((siteOp i (P * Y * Q) * G) *ᵥ φ)‖ ≤ opNorm Y * q * g := by
    have e1 : siteOp i (P * Y * Q) * G = (siteOp i (P * Y) * G) * siteOp i Q := by
      rw [← siteOp_mul, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
    rw [e1, ← Matrix.mulVec_mulVec, inner_mulVec]
    have e2 : (siteOp i (P * Y) * G)ᴴ = siteOp i (P * Y)ᴴ * G := by
      rw [Matrix.conjTranspose_mul, hGH, siteOp_ct, hcomm]
    rw [e2]
    calc ‖inner ((siteOp i (P * Y)ᴴ * G) *ᵥ φ) (siteOp i Q *ᵥ φ)‖
        ≤ vnorm ((siteOp i (P * Y)ᴴ * G) *ᵥ φ) * q := inner_le _ _
      _ ≤ (opNorm Y * g) * q := by
          refine mul_le_mul_of_nonneg_right ?_ hq
          rw [← Matrix.mulVec_mulVec]
          refine (siteOp_mulVec_le i _ _).trans (mul_le_mul_of_nonneg_right ?_ hg)
          rw [opNorm_ct]
          exact (opNorm_mul_le P Y).trans (by nlinarith [opNorm_nonneg P])
      _ = opNorm Y * q * g := by ring
  -- terms 2, 3
  have t23 : ∀ Z : Matrix (Fin d) (Fin d) ℂ, opNorm Z ≤ opNorm Y →
      ‖inner φ ((siteOp i (Q * Z) * G) *ᵥ φ)‖ ≤ opNorm Y * q * g := by
    intro Z hZ
    rw [← siteOp_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, inner_mulVec, siteOp_ct, hQH]
    calc ‖inner (siteOp i Q *ᵥ φ) ((siteOp i Z * G) *ᵥ φ)‖ ≤ q * vnorm ((siteOp i Z * G) *ᵥ φ) :=
          inner_le _ _
      _ ≤ q * (opNorm Y * g) := by
          refine mul_le_mul_of_nonneg_left ?_ hq
          rw [← Matrix.mulVec_mulVec]
          exact (siteOp_mulVec_le i _ _).trans (mul_le_mul_of_nonneg_right hZ hg)
      _ = opNorm Y * q * g := by ring
  have t2 := t23 (Y * P) ((opNorm_mul_le Y P).trans (by nlinarith [opNorm_nonneg P]))
  have t3 := t23 (Y * Q) ((opNorm_mul_le Y Q).trans (by nlinarith [opNorm_nonneg Q]))
  conv_lhs => rw [hdec]
  rw [siteOp_add, siteOp_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec, Matrix.add_mulVec]
  have hadd : ∀ a b c : Vec n d, inner φ (a + b + c) = inner φ a + inner φ b + inner φ c := by
    intro a b c; unfold inner; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd]
  calc _ ≤ ‖inner φ ((siteOp i (P * Y * Q) * G) *ᵥ φ)‖ +
        ‖inner φ ((siteOp i (Q * Y * P) * G) *ᵥ φ)‖ +
        ‖inner φ ((siteOp i (Q * Y * Q) * G) *ᵥ φ)‖ := norm_add₃_le
    _ ≤ opNorm Y * q * g + opNorm Y * q * g + opNorm Y * q * g := by
        rw [Matrix.mul_assoc Q Y P, Matrix.mul_assoc Q Y Q]
        exact add_le_add (add_le_add t1 t2) t3
    _ = 3 * opNorm Y * q * g := by ring

end three


section termdiff
set_option linter.unusedSectionVars false

lemma star_siteOp (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) :
    star (siteOp i u) = siteOp i (star u) := by
  rw [Matrix.star_eq_conjTranspose, siteOp_ct, Matrix.star_eq_conjTranspose]

lemma vnorm_unitary (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1)
    (v : Vec n d) : vnorm (siteOp i u *ᵥ v) = vnorm v := by
  have h : vnorm (siteOp i u *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    rw [vnorm_sq_inner, vnorm_sq_inner, inner_mulVec, Matrix.mulVec_mulVec, siteOp_ct,
      ← Matrix.star_eq_conjTranspose, siteOp_mul, hu, siteOp_one, Matrix.one_mulVec]
  have := vnorm_nonneg (siteOp i u *ᵥ v)
  have := vnorm_nonneg v
  nlinarith [sq_nonneg (vnorm (siteOp i u *ᵥ v) - vnorm v)]

lemma vnorm_proj_sq (i : Fin n) (Q : Matrix (Fin d) (Fin d) ℂ) (hQH : Qᴴ = Q) (hQQ : Q * Q = Q)
    (v : Vec n d) : vnorm (siteOp i Q *ᵥ v) ^ 2 = (expect (siteOp i Q) v).re := by
  rw [vnorm_sq_inner, inner_mulVec, Matrix.mulVec_mulVec, siteOp_ct, hQH, siteOp_mul, hQQ]
  unfold expect
  rw [inner_mulVec, siteOp_ct, hQH]

lemma vnorm_proj_inv (i : Fin n) (Q u : Matrix (Fin d) (Fin d) ℂ) (hQH : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hu : star u * u = 1) (Ω : Vec n d) (hinv : u * siteState Ω i * star u = siteState Ω i) :
    vnorm (siteOp i Q *ᵥ (siteOp i u *ᵥ Ω)) = vnorm (siteOp i Q *ᵥ Ω) := by
  have h : vnorm (siteOp i Q *ᵥ (siteOp i u *ᵥ Ω)) ^ 2 = vnorm (siteOp i Q *ᵥ Ω) ^ 2 := by
    rw [vnorm_proj_sq i Q hQH hQQ, vnorm_proj_sq i Q hQH hQQ]
    congr 1
    rw [← expect_siteOp_inv i Q u Ω hu hinv]
    unfold expect
    have e1 : (siteOp i (star u))ᴴ = siteOp i u := by
      rw [siteOp_ct, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [← siteOp_mul, ← siteOp_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      inner_mulVec (siteOp i (star u)), e1]
  have := vnorm_nonneg (siteOp i Q *ᵥ (siteOp i u *ᵥ Ω))
  have := vnorm_nonneg (siteOp i Q *ᵥ Ω)
  nlinarith [sq_nonneg (vnorm (siteOp i Q *ᵥ (siteOp i u *ᵥ Ω)) - vnorm (siteOp i Q *ᵥ Ω))]

lemma term_diff (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1) (Ω : Vec n d)
    (hinv : u * siteState Ω i * star u = siteState Ω i) (X : Matrix (Fin d) (Fin d) ℂ)
    (G : Op n d) (hGH : Gᴴ = G) (hcomm : ∀ A, siteOp i A * G = G * siteOp i A)
    (e : Fin d → ℂ) (he : star e ⬝ᵥ e = 1) :
    ‖expect (star (siteOp i u) * (siteOp i X * G) * siteOp i u) Ω - expect (siteOp i X * G) Ω‖ ≤
      6 * opNorm (X - (star e ⬝ᵥ (X *ᵥ e)) • 1) *
        vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) *
        vnorm ((G - ((expect G Ω).re : ℂ) • 1) *ᵥ Ω) := by
  set x0 : ℂ := star e ⬝ᵥ (X *ᵥ e) with hx0
  set Xt := X - x0 • (1 : Matrix (Fin d) (Fin d) ℂ) with hXt
  set g0 : ℂ := ((expect G Ω).re : ℂ) with hg0
  set Gt := G - g0 • (1 : Op n d) with hGt
  set U := siteOp i u with hU
  have hGtH : Gtᴴ = Gt := by
    rw [hGt, Matrix.conjTranspose_sub, hGH, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hg0, Complex.star_def, Complex.conj_ofReal]
  have hGtc : ∀ A, siteOp i A * Gt = Gt * siteOp i A := by
    intro A; rw [hGt, Matrix.mul_sub, Matrix.sub_mul, hcomm, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hXt0 : star e ⬝ᵥ (Xt *ᵥ e) = 0 := by
    rw [hXt, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, he, smul_eq_mul, mul_one, ← hx0, sub_self]
  have hUU : star U * U = 1 := by rw [hU, star_siteOp, siteOp_mul, hu, siteOp_one]
  have hdec : siteOp i X * G = siteOp i Xt * Gt + x0 • Gt + g0 • siteOp i Xt +
      (x0 * g0) • (1 : Op n d) := by
    have e1 : siteOp i X = siteOp i Xt + x0 • (1 : Op n d) := by
      rw [hXt, siteOp_sub, siteOp_smul, siteOp_one, sub_add_cancel]
    have e2 : G = Gt + g0 • (1 : Op n d) := by rw [hGt, sub_add_cancel]
    rw [e1]; conv_lhs => rw [e2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_add]
    rw [mul_comm g0 x0]
    abel
  have hconjGt : star U * Gt * U = Gt := by
    rw [Matrix.mul_assoc, ← hGtc u, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hconjX : star U * siteOp i Xt * U = siteOp i (star u * Xt * u) := by
    rw [hU, star_siteOp, siteOp_mul, siteOp_mul]
  have hconj1 : star U * (1 : Op n d) * U = 1 := by rw [Matrix.mul_one, hUU]
  have hsplit : expect (star U * (siteOp i X * G) * U) Ω - expect (siteOp i X * G) Ω =
      expect (star U * (siteOp i Xt * Gt) * U) Ω - expect (siteOp i Xt * Gt) Ω := by
    rw [hdec]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, expect_add,
      expect_smul]
    rw [hconjGt, show star U * siteOp i Xt * U = siteOp i (star u * Xt * u) from hconjX,
      hconj1, expect_siteOp_inv i Xt u Ω hu hinv]
    ring
  rw [hsplit]
  have hq := vnorm_proj_inv i (1 - Matrix.vecMulVec e (star e)) u (ketbra_proj' e he).1
    (ketbra_proj' e he).2 hu Ω hinv
  have hb1 : ‖expect (siteOp i Xt * Gt) Ω‖ ≤
      3 * opNorm Xt * vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) *
        vnorm (Gt *ᵥ Ω) :=
    three_term i Xt e he hXt0 Gt hGtH hGtc Ω
  have hb2 : ‖expect (star U * (siteOp i Xt * Gt) * U) Ω‖ ≤
      3 * opNorm Xt * vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) *
        vnorm (Gt *ᵥ Ω) := by
    have e1 : expect (star U * (siteOp i Xt * Gt) * U) Ω =
        inner (U *ᵥ Ω) ((siteOp i Xt * Gt) *ᵥ (U *ᵥ Ω)) := by
      unfold expect
      have : (star U)ᴴ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inner_mulVec (star U), this]
    rw [e1]
    have h3 := three_term i Xt e he hXt0 Gt hGtH hGtc (U *ᵥ Ω)
    have hGU : vnorm (Gt *ᵥ (U *ᵥ Ω)) = vnorm (Gt *ᵥ Ω) := by
      rw [Matrix.mulVec_mulVec, ← hGtc u, ← Matrix.mulVec_mulVec, vnorm_unitary i u hu]
    rw [hq, hGU] at h3
    exact h3
  calc _ ≤ ‖expect (star U * (siteOp i Xt * Gt) * U) Ω‖ + ‖expect (siteOp i Xt * Gt) Ω‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith

end termdiff


section basis
set_option linter.unusedSectionVars false

/-- the two single-site operators attached to the ordered pair `(p, q)` -/
def X1 (p q : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if p = q then Matrix.single p p 1 else Matrix.single p q 1 + Matrix.single q p 1
def X2 (p q : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if p = q then Matrix.single p p 1 else (-Complex.I) • (Matrix.single p q 1 - Matrix.single q p 1)

/-- the coefficient operators -/
def C1 (i : Fin n) (p q : Fin d) (H : Op n d) : Op n d :=
  if p = q then pme i p p H else (1/2 : ℂ) • (pme i p q H + pme i q p H)
def C2 (i : Fin n) (p q : Fin d) (H : Op n d) : Op n d :=
  if p = q then pme i p p H else (Complex.I / 2) • (pme i p q H - pme i q p H)

lemma pair_id (i : Fin n) (p q : Fin d) (H : Op n d) :
    siteOp i (X1 p q) * C1 i p q H + siteOp i (X2 p q) * C2 i p q H =
      siteOp i (Matrix.single p q 1) * pme i p q H + siteOp i (Matrix.single q p 1) * pme i q p H := by
  by_cases h : p = q
  · subst h; simp [X1, X2, C1, C2]
  · have hI : (-Complex.I) * (Complex.I / 2) = 1 / 2 := by
      rw [neg_mul, mul_div_assoc', Complex.I_mul_I]; ring
    simp only [X1, X2, C1, C2, if_neg h]
    rw [show siteOp i ((-Complex.I) • (Matrix.single p q 1 - Matrix.single q p 1)) *
        ((Complex.I / 2) • (pme i p q H - pme i q p H)) = (1/2 : ℂ) •
        (siteOp i (Matrix.single p q 1 - Matrix.single q p 1) * (pme i p q H - pme i q p H)) by
      rw [siteOp_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI]]
    simp only [siteOp_add, siteOp_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.mul_smul]
    module

lemma decomp2 (i : Fin n) (H : Op n d) :
    H = ∑ p, ∑ q, (1/2 : ℂ) • (siteOp i (X1 p q) * C1 i p q H + siteOp i (X2 p q) * C2 i p q H) := by
  simp_rw [pair_id, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => (1/2 : ℂ) • (siteOp i (Matrix.single q p 1) * pme i q p H))]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ← add_smul]
  norm_num
  exact decomp i H

lemma C1_ct (i : Fin n) (p q : Fin d) {H : Op n d} (hH : Hᴴ = H) : (C1 i p q H)ᴴ = C1 i p q H := by
  unfold C1
  split_ifs
  · rw [pme_ct, hH]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, pme_ct, pme_ct, hH, add_comm]
    congr 1; simp

lemma C2_ct (i : Fin n) (p q : Fin d) {H : Op n d} (hH : Hᴴ = H) : (C2 i p q H)ᴴ = C2 i p q H := by
  unfold C2
  split_ifs
  · rw [pme_ct, hH]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, pme_ct, pme_ct, hH]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.conj_I]; ring
    rw [this, neg_smul, ← smul_neg, neg_sub]

lemma C1_add (i : Fin n) (p q : Fin d) (H K : Op n d) : C1 i p q (H + K) = C1 i p q H + C1 i p q K := by
  unfold C1; split_ifs
  · exact pme_add _ _ _ _ _
  · rw [pme_add, pme_add]; module
lemma C2_add (i : Fin n) (p q : Fin d) (H K : Op n d) : C2 i p q (H + K) = C2 i p q H + C2 i p q K := by
  unfold C2; split_ifs
  · exact pme_add _ _ _ _ _
  · rw [pme_add, pme_add]; module

lemma C1_sum (i : Fin n) (p q : Fin d) {α : Type*} (s : Finset α) (H : α → Op n d) :
    C1 i p q (∑ z ∈ s, H z) = ∑ z ∈ s, C1 i p q (H z) := by
  unfold C1; split_ifs
  · exact pme_sum _ _ _ _ _
  · rw [pme_sum, pme_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
lemma C2_sum (i : Fin n) (p q : Fin d) {α : Type*} (s : Finset α) (H : α → Op n d) :
    C2 i p q (∑ z ∈ s, H z) = ∑ z ∈ s, C2 i p q (H z) := by
  unfold C2; split_ifs
  · exact pme_sum _ _ _ _ _
  · rw [pme_sum, pme_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

lemma C1_comm (i : Fin n) (p q : Fin d) (H : Op n d) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i A * C1 i p q H = C1 i p q H * siteOp i A := by
  unfold C1; split_ifs
  · exact siteOp_pme_comm _ _ _ _ _
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, siteOp_pme_comm,
      siteOp_pme_comm]
lemma C2_comm (i : Fin n) (p q : Fin d) (H : Op n d) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i A * C2 i p q H = C2 i p q H * siteOp i A := by
  unfold C2; split_ifs
  · exact siteOp_pme_comm _ _ _ _ _
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, siteOp_pme_comm,
      siteOp_pme_comm]

lemma C1_norm (i : Fin n) (p q : Fin d) (H : Op n d) : opNorm (C1 i p q H) ≤ opNorm H := by
  unfold C1; split_ifs
  · exact opNorm_pme_le _ _ _ _
  · rw [opNorm_smul]
    have := (opNorm_add_le _ _).trans (add_le_add (opNorm_pme_le i p q H) (opNorm_pme_le i q p H))
    have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by simp
    rw [h2]; linarith
lemma C2_norm (i : Fin n) (p q : Fin d) (H : Op n d) : opNorm (C2 i p q H) ≤ opNorm H := by
  unfold C2; split_ifs
  · exact opNorm_pme_le _ _ _ _
  · rw [opNorm_smul]
    have := (opNorm_sub_le _ _).trans (add_le_add (opNorm_pme_le i p q H) (opNorm_pme_le i q p H))
    have h2 : ‖Complex.I / 2‖ = 1/2 := by simp
    rw [h2]; linarith

lemma supp_add {A B : Op n d} {Z : Finset (Fin n)} (hA : IsSupportedOn A Z)
    (hB : IsSupportedOn B Z) : IsSupportedOn (A + B) Z := by
  obtain ⟨oA, hoA⟩ := hA
  obtain ⟨oB, hoB⟩ := hB
  refine ⟨oA + oB, fun x y => ?_⟩
  rw [Matrix.add_apply, hoA, hoB]; split_ifs <;> simp

lemma supp_sub {A B : Op n d} {Z : Finset (Fin n)} (hA : IsSupportedOn A Z)
    (hB : IsSupportedOn B Z) : IsSupportedOn (A - B) Z := by
  obtain ⟨oA, hoA⟩ := hA
  obtain ⟨oB, hoB⟩ := hB
  refine ⟨oA - oB, fun x y => ?_⟩
  rw [Matrix.sub_apply, hoA, hoB]; split_ifs <;> simp

lemma supp_smul {A : Op n d} {Z : Finset (Fin n)} (c : ℂ) (hA : IsSupportedOn A Z) :
    IsSupportedOn (c • A) Z := by
  obtain ⟨oA, hoA⟩ := hA
  refine ⟨c • oA, fun x y => ?_⟩
  rw [Matrix.smul_apply, hoA]; split_ifs <;> simp

lemma C1_supp {H : Op n d} {Z : Finset (Fin n)} (hH : IsSupportedOn H Z) (i : Fin n) (hi : i ∈ Z)
    (p q : Fin d) : IsSupportedOn (C1 i p q H) (Z.erase i) := by
  unfold C1; split_ifs
  · exact pme_supp hH i hi _ _
  · exact supp_smul _ (supp_add (pme_supp hH i hi _ _) (pme_supp hH i hi _ _))
lemma C2_supp {H : Op n d} {Z : Finset (Fin n)} (hH : IsSupportedOn H Z) (i : Fin n) (hi : i ∈ Z)
    (p q : Fin d) : IsSupportedOn (C2 i p q H) (Z.erase i) := by
  unfold C2; split_ifs
  · exact pme_supp hH i hi _ _
  · exact supp_smul _ (supp_sub (pme_supp hH i hi _ _) (pme_supp hH i hi _ _))

end basis


section bnorm
set_option linter.unusedSectionVars false

lemma opNorm_le_one_of_ct_mul {T P : Matrix (Fin d) (Fin d) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hT : Tᴴ * T = P) : opNorm T ≤ 1 := by
  have h1 := opNorm_proj_le hP hPP
  have h2 : opNorm T * opNorm T = opNorm P := by
    unfold opNorm
    rw [← hT, map_mul, ← Matrix.star_eq_conjTranspose, map_star]
    exact (CStarRing.norm_star_mul_self).symm
  nlinarith [opNorm_nonneg T]

lemma sprods (p q : Fin d) (h : p ≠ q) :
    Matrix.single q q (1:ℂ) * Matrix.single p p 1 = 0 ∧
    Matrix.single p p (1:ℂ) * Matrix.single q q 1 = 0 ∧
    Matrix.single p q (1:ℂ) * Matrix.single p q 1 = 0 ∧
    Matrix.single q p (1:ℂ) * Matrix.single q p 1 = 0 ∧
    Matrix.single p q (1:ℂ) * Matrix.single q p 1 = Matrix.single p p 1 ∧
    Matrix.single q p (1:ℂ) * Matrix.single p q 1 = Matrix.single q q 1 ∧
    Matrix.single p p (1:ℂ) * Matrix.single p p 1 = Matrix.single p p 1 ∧
    Matrix.single q q (1:ℂ) * Matrix.single q q 1 = Matrix.single q q 1 := by
  refine ⟨Matrix.single_mul_single_of_ne (1:ℂ) q q p (Ne.symm h) (1:ℂ),
    Matrix.single_mul_single_of_ne (1:ℂ) p p q h (1:ℂ),
    Matrix.single_mul_single_of_ne (1:ℂ) p q p (Ne.symm h) (1:ℂ),
    Matrix.single_mul_single_of_ne (1:ℂ) q p q h (1:ℂ), ?_, ?_, ?_, ?_⟩ <;>
  simp [Matrix.single_mul_single_same]

lemma two_proj (p q : Fin d) (h : p ≠ q) :
    (Matrix.single p p (1:ℂ) + Matrix.single q q 1)ᴴ = Matrix.single p p 1 + Matrix.single q q 1 ∧
    (Matrix.single p p (1:ℂ) + Matrix.single q q 1) * (Matrix.single p p 1 + Matrix.single q q 1) =
      Matrix.single p p 1 + Matrix.single q q 1 := by
  obtain ⟨h1, h2, -, -, -, -, h7, h8⟩ := sprods p q h
  constructor
  · simp [Matrix.conjTranspose_add, Matrix.conjTranspose_single]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h7, h8, add_zero, zero_add]

lemma X1_norm (p q : Fin d) : opNorm (X1 p q) ≤ 1 := by
  unfold X1; split_ifs with h
  · exact opNorm_proj_le (by simp [Matrix.conjTranspose_single])
      (by simp [Matrix.single_mul_single_same])
  · obtain ⟨hH, hP⟩ := two_proj p q h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sprods p q h
    refine opNorm_le_one_of_ct_mul hH hP ?_
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h3, h4, h5, h6]
    abel

lemma X2_norm (p q : Fin d) : opNorm (X2 p q) ≤ 1 := by
  unfold X2; split_ifs with h
  · exact opNorm_proj_le (by simp [Matrix.conjTranspose_single])
      (by simp [Matrix.single_mul_single_same])
  · obtain ⟨hH, hP⟩ := two_proj p q h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sprods p q h
    refine opNorm_le_one_of_ct_mul hH hP ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : star (-Complex.I) * (-Complex.I) = 1 := by simp [Complex.conj_I]
    rw [hI, one_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h3, h4,
      h5, h6]
    abel

lemma shift_norm (X : Matrix (Fin d) (Fin d) ℂ) (hX : opNorm X ≤ 1) (e : Fin d → ℂ)
    (he : vnorm e = 1) : opNorm (X - (star e ⬝ᵥ (X *ᵥ e)) • 1) ≤ 2 := by
  have h1 : ‖star e ⬝ᵥ (X *ᵥ e)‖ ≤ 1 := by
    have : star e ⬝ᵥ (X *ᵥ e) = inner e (X *ᵥ e) := by
      unfold inner dotProduct; rfl
    rw [this]
    calc ‖inner e (X *ᵥ e)‖ ≤ vnorm e * vnorm (X *ᵥ e) := inner_le _ _
      _ ≤ vnorm e * (opNorm X * vnorm e) :=
          mul_le_mul_of_nonneg_left (mulVec_le X e) (vnorm_nonneg e)
      _ ≤ 1 := by rw [he, one_mul, mul_one]; exact hX
  calc opNorm (X - (star e ⬝ᵥ (X *ᵥ e)) • 1) ≤ opNorm X + opNorm ((star e ⬝ᵥ (X *ᵥ e)) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
        opNorm_sub_le _ _
    _ ≤ 1 + 1 := by
        rw [opNorm_smul]
        refine add_le_add hX ?_
        calc ‖star e ⬝ᵥ (X *ᵥ e)‖ * opNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 * 1 :=
              mul_le_mul h1 opNorm_one_le (opNorm_nonneg _) zero_le_one
          _ = 1 := by ring
    _ = 2 := by norm_num

end bnorm


section dom
set_option linter.unusedSectionVars false

lemma siteState_herm (Ω : Vec n d) (i : Fin n) : (siteState Ω i).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteState, Matrix.of_apply, star_sum, star_mul',
    star_star]
  refine Finset.sum_congr rfl fun b _ => ?_; ring

lemma exists_dom (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (hd : 0 < d) :
    ∃ e : Fin d → ℂ, IsDominantVec ρ e := by
  classical
  set U : Matrix (Fin d) (Fin d) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hρ.eigenvalues with hlam
  have hD : star U * ρ * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hρ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hρU : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc ρ = (U * star U) * ρ * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * ρ * U) * star U := by noncomm_ring
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set e : Fin d → ℂ := fun s => U s k with he
  have hev : star U *ᵥ e = Pi.single k 1 := by
    funext j
    have := congrFun (congrFun hUU j) k
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, he, this, Matrix.one_apply, Pi.single_apply]
  -- ⟨v, ρ v⟩ = ∑ λ_j |(U* v)_j|²
  have hquad : ∀ v : Fin d → ℂ, expect ρ v = ∑ j, (lam j : ℂ) * ‖(star U *ᵥ v) j‖ ^ 2 := by
    intro v
    unfold expect inner
    rw [hρU]
    have : (U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U) *ᵥ v =
        U *ᵥ (Matrix.diagonal (fun j => (lam j : ℂ)) *ᵥ (star U *ᵥ v)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [this]
    have h2 : ∀ w : Fin d → ℂ, ∑ x, star (v x) * (U *ᵥ w) x = ∑ j, star ((star U *ᵥ v) j) * w j := by
      intro w
      have := inner_mulVec U v w
      unfold inner at this
      rw [this]; rfl
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, Complex.star_def]
    rw [mul_comm (starRingEnd ℂ _), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hnormU : ∀ v : Fin d → ℂ, vnorm (star U *ᵥ v) = vnorm v := by
    intro v
    have h : vnorm (star U *ᵥ v) ^ 2 = vnorm v ^ 2 := by
      rw [vnorm_sq_inner, vnorm_sq_inner, inner_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.star_eq_conjTranspose, star_star, hUU', Matrix.one_mulVec]
    have := vnorm_nonneg (star U *ᵥ v)
    have := vnorm_nonneg v
    nlinarith [sq_nonneg (vnorm (star U *ᵥ v) - vnorm v)]
  have hevn : vnorm e = 1 := by
    rw [← hnormU, hev]
    unfold vnorm
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hee : (expect ρ e).re = lam k := by
    rw [hquad, hev]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  refine ⟨e, hevn, fun v => ?_⟩
  rw [hee, hquad]
  rw [Complex.re_sum]
  have hv2 : vnorm v ^ 2 = ∑ j, ‖(star U *ᵥ v) j‖ ^ 2 := by rw [← hnormU, vnorm_sq]
  rw [hv2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : ((lam j : ℂ) * (‖(star U *ᵥ v) j‖ ^ 2 : ℝ)).re = lam j * ‖(star U *ᵥ v) j‖ ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast at this ⊢
  rw [this]
  exact mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ _)) (by positivity)

end dom


section model
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

lemma trace_ketbra (e : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.vecMulVec e (star e) * ρ).trace = expect ρ e := by
  unfold expect inner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring

lemma unit_dot (e : Fin d → ℂ) (he : vnorm e = 1) : star e ⬝ᵥ e = 1 := by
  have h1 := inner_self_eq e
  rw [he] at h1
  have : star e ⬝ᵥ e = inner e e := by unfold inner dotProduct; rfl
  rw [this, h1]; simp

lemma Q_bound (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (i : Fin n) (δ : ℝ) (hrob : IsRobustAt (ham h) Ω i δ) (e : Fin d → ℂ)
    (he : IsDominantVec (siteState Ω i) e) :
    vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) ^ 2 ≤ 2 * δ / Δ := by
  have hp := (proposition_1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs i δ hrob e he).2
  obtain ⟨hQH, hQQ⟩ := ketbra_proj' e (unit_dot e he.1)
  rw [vnorm_proj_sq i _ hQH hQQ, expect_siteOp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, trace_ketbra, Complex.sub_re]
  exact hp

end model


section varb
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

lemma supp_zero (Z : Finset (Fin n)) : IsSupportedOn (0 : Op n d) Z :=
  ⟨0, fun x y => by split_ifs <;> simp⟩

lemma opNorm_eq_zero' {A : Op n d} (hA : opNorm A ≤ 0) : A = 0 := by
  have h0 : opNorm A = 0 := le_antisymm hA (opNorm_nonneg A)
  unfold opNorm at h0
  have := norm_eq_zero.mp h0
  exact (Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)).injective
    (this.trans (map_zero (Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ))).symm)

/-- the interaction terms at site `i` -/
def Tset (i : Fin n) : Finset (Finset (Fin n)) := Finset.univ.filter fun Z => i ∈ Z ∧ Z ≠ {i}

lemma exists_other (i : Fin n) {Z : Finset (Fin n)} (hZ : Z ∈ Tset i) : ∃ j ∈ Z, j ≠ i := by
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
  by_contra hc
  push Not at hc
  apply hZ.2
  ext j; constructor
  · intro hj; rw [Finset.mem_singleton]; exact hc j hj
  · intro hj; rw [Finset.mem_singleton] at hj; subst hj; exact hZ.1

lemma sum_insert_bij (i i' : Fin n) (hii : i' ≠ i) (f : Finset (Fin n) → ℝ) :
    ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Fin n) => i' ∈ Z ∧ i ∉ Z), f (insert i Z) =
      ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z), f Z := by
  refine Finset.sum_nbij' (fun Z => insert i Z) (fun Z => Z.erase i) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hZ ⊢
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hZ.1⟩
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hZ ⊢
    exact ⟨Finset.mem_erase.mpr ⟨hii, hZ.2⟩, Finset.notMem_erase _ _⟩
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hZ
    exact Finset.erase_insert hZ.2
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hZ
    exact Finset.insert_erase hZ.1
  · intro Z _; rfl

lemma sum_T_bij (i : Fin n) {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M) :
    ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Fin n) => i ∉ Z ∧ Z.Nonempty), f (insert i Z) =
      ∑ Z ∈ Tset i, f Z := by
  refine Finset.sum_nbij' (fun Z => insert i Z) (fun Z => Z.erase i) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq, Tset] at hZ ⊢
    refine ⟨Finset.mem_insert_self _ _, fun h => ?_⟩
    obtain ⟨j, hj⟩ := hZ.2
    have : j ∈ ({i} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem hj
    rw [Finset.mem_singleton] at this
    exact hZ.1 (this ▸ hj)
  · intro Z hZ
    have hZ' := hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq, Tset] at hZ ⊢
    obtain ⟨j, hjZ, hji⟩ := exists_other i hZ'
    exact ⟨Finset.notMem_erase _ _, ⟨j, Finset.mem_erase.mpr ⟨hji, hjZ⟩⟩⟩
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
      Set.mem_setOf_eq] at hZ
    exact Finset.erase_insert hZ.1
  · intro Z hZ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Tset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hZ
    exact Finset.insert_erase hZ.1
  · intro Z _; rfl

end varb


section varb2
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

lemma herm_sum {α : Type*} (s : Finset α) (H : α → Op n d) (hH : ∀ z ∈ s, (H z)ᴴ = H z) :
    (∑ z ∈ s, H z)ᴴ = ∑ z ∈ s, H z := by
  rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl hH

lemma var_smul (G : Op n d) (c : ℝ) :
    (expect (((c:ℂ) • G) * ((c:ℂ) • G)) Ω).re - (expect ((c:ℂ) • G) Ω).re ^ 2 =
      c ^ 2 * ((expect (G * G) Ω).re - (expect G Ω).re ^ 2) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, expect_smul, expect_smul,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma g1_nonneg (hkac : KacBound g0 g1 h) (hn2 : 2 ≤ n) : 0 ≤ g1 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have := hkac.2 _ _ h01
  have hs : 0 ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) =>
      (⟨0, by omega⟩ : Fin n) ∈ Z ∧ (⟨1, by omega⟩ : Fin n) ∈ Z), opNorm (h Z) :=
    Finset.sum_nonneg fun Z _ => opNorm_nonneg _
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : 0 ≤ g1 / n := hs.trans this
  exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hn))

theorem var_bound (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) (i : Fin n) (hn2 : 2 ≤ n)
    (Cm : Op n d → Op n d)
    (hCsum : ∀ (s : Finset (Finset (Fin n))) (H : Finset (Fin n) → Op n d),
      Cm (∑ z ∈ s, H z) = ∑ z ∈ s, Cm (H z))
    (hCsmul : ∀ (c : ℂ) H, Cm (c • H) = c • Cm H)
    (hCn : ∀ H, opNorm (Cm H) ≤ opNorm H)
    (hCs : ∀ H Z, IsSupportedOn H Z → i ∈ Z → IsSupportedOn (Cm H) (Z.erase i))
    (hCh : ∀ H, Hᴴ = H → (Cm H)ᴴ = Cm H) :
    vnorm ((Cm (∑ Z ∈ Tset i, h Z) - ((expect (Cm (∑ Z ∈ Tset i, h Z)) Ω).re : ℂ) • 1) *ᵥ Ω) ^ 2
      ≤ (g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ := by
  have hΩ : vnorm Ω = 1 := hgs.1
  have hC0 : Cm 0 = 0 := by
    have := hCsmul 0 0; rwa [zero_smul, zero_smul] at this
  set G := Cm (∑ Z ∈ Tset i, h Z) with hGdef
  have hGH : Gᴴ = G := hCh _ (herm_sum _ _ fun Z _ => (hloc Z).1)
  rw [var_eq hGH Ω hΩ]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg1 := g1_nonneg hkac hn2
  rcases hg1.eq_or_lt with hg0 | hgpos
  · -- g1 = 0: all interaction terms vanish
    have hz : ∀ Z ∈ Tset i, h Z = 0 := by
      intro Z hZ
      obtain ⟨j, hjZ, hji⟩ := exists_other i hZ
      have hiZ : i ∈ Z := by
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hZ; exact hZ.1
      have hk := hkac.2 i j (Ne.symm hji)
      rw [← hg0, zero_div] at hk
      refine opNorm_eq_zero' ((Finset.single_le_sum (f := fun Z => opNorm (h Z))
        (fun Z _ => opNorm_nonneg _) (by simp [hiZ, hjZ])).trans hk)
    have hG0 : G = 0 := by
      rw [hGdef, Finset.sum_eq_zero hz, hC0]
    rw [hG0, Matrix.zero_mul]
    simp [expect, inner]
    rw [← hg0]; simp
  · -- g1 > 0
    set c : ℝ := (n : ℝ) / g1 with hc
    have hcpos : 0 < c := div_pos hn hgpos
    set a : Finset (Fin n) → Op n d := fun Z =>
      if i ∉ Z ∧ Z.Nonempty then (c : ℂ) • Cm (h (insert i Z)) else 0 with ha
    have hsumA : ∑ Z, a Z = (c : ℂ) • G := by
      rw [hGdef, hCsum, Finset.smul_sum, ← sum_T_bij i]
      rw [← Finset.sum_filter]
    have ha_supp : ∀ Z, IsSupportedOn (a Z) Z := by
      intro Z
      simp only [ha]
      split_ifs with hZ
      · have := hCs _ _ (hloc (insert i Z)).2.1 (Finset.mem_insert_self i Z)
        rw [Finset.erase_insert hZ.1] at this
        exact supp_smul _ this
      · exact supp_zero Z
    have ha_zero : ∀ Z : Finset (Fin n), ¬ (Z ⊆ Finset.univ.erase i ∧ Z.card ≤ k) → a Z = 0 := by
      intro Z hZ
      simp only [ha]
      split_ifs with hZ'
      · have hcard : k < (insert i Z).card := by
          rw [Finset.card_insert_of_notMem hZ'.1]
          by_contra hle
          apply hZ
          refine ⟨fun j hj => Finset.mem_erase.mpr ⟨fun hji => hZ'.1 (hji ▸ hj), Finset.mem_univ _⟩, ?_⟩
          omega
        rw [(hloc (insert i Z)).2.2 hcard, hC0, smul_zero]
      · rfl
    have ha_ext : ∀ i' ∈ Finset.univ.erase i,
        ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i' ∈ Z), opNorm (a Z) ≤ 1 := by
      intro i' hi'
      have hii : i' ≠ i := (Finset.mem_erase.mp hi').1
      calc ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i' ∈ Z), opNorm (a Z)
          ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i' ∈ Z),
              (if i ∉ Z then c * opNorm (h (insert i Z)) else 0) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            simp only [Finset.mem_filter] at hZ
            by_cases hiZ : i ∈ Z
            · have : a Z = 0 := by simp only [ha]; rw [if_neg (fun h => h.1 hiZ)]
              rw [this, if_neg (not_not.mpr hiZ)]; simp [opNorm]
            · have : a Z = (c : ℂ) • Cm (h (insert i Z)) := by
                simp only [ha]; rw [if_pos ⟨hiZ, ⟨i', hZ.2⟩⟩]
              rw [this, if_pos hiZ, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
              exact mul_le_mul_of_nonneg_left (hCn _) hcpos.le
        _ = c * ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i' ∈ Z ∧ i ∉ Z),
              opNorm (h (insert i Z)) := by
            rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
        _ = c * ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z),
              opNorm (h Z) := by
            rw [sum_insert_bij i i' hii (fun Z => opNorm (h Z))]
        _ ≤ c * (g1 / n) := mul_le_mul_of_nonneg_left (hkac.2 i i' (Ne.symm hii)) hcpos.le
        _ = 1 := by rw [hc]; field_simp
    have ha_herm : (∑ Z : Finset (Fin n), a Z).IsHermitian := by
      rw [hsumA]
      show ((c : ℂ) • G)ᴴ = (c : ℂ) • G
      rw [Matrix.conjTranspose_smul, hGH, Complex.star_def, Complex.conj_ofReal]
    have hl2 := (lemma_2 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs (Finset.univ.erase i) k a
      ha_supp ha_zero ha_ext ha_herm).1
    rw [hsumA, var_smul] at hl2
    have hcard : ((Finset.univ.erase i).card : ℝ) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      push_cast [show 1 ≤ n by omega]; ring
    rw [hcard] at hl2
    set V := (expect (G * G) Ω).re - (expect G Ω).re ^ 2
    have hc2 : c ^ 2 = (n / g1) ^ 2 := rfl
    rw [le_div_iff₀ hΔ]
    have : V * Δ ≤ (g1 / n) ^ 2 * (18 * (k:ℝ) ^ 2 * k * (k + k) * gbar g0 g1 * (n - 1)) := by
      have hcc : (g1 / n) ^ 2 * c ^ 2 = 1 := by rw [hc]; field_simp
      calc V * Δ = (g1 / n) ^ 2 * (c ^ 2 * V * Δ) := by
            rw [show (g1 / n) ^ 2 * (c ^ 2 * V * Δ) = ((g1 / n) ^ 2 * c ^ 2) * (V * Δ) by ring, hcc,
              one_mul]
        _ ≤ (g1 / n) ^ 2 * (18 * (k:ℝ) ^ 2 * k * (k + k) * gbar g0 g1 * (n - 1)) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
    calc V * Δ ≤ _ := this
      _ = (g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) := by ring

end varb2


section key
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

/-- the energy-shift functional -/
def dif (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) (M : Op n d) : ℂ :=
  expect (star (siteOp i u) * M * siteOp i u) Ω - expect M Ω

lemma dif_add (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) (A B : Op n d) :
    dif i u Ω (A + B) = dif i u Ω A + dif i u Ω B := by
  unfold dif; rw [Matrix.mul_add, Matrix.add_mul, expect_add, expect_add]; ring

lemma dif_zero (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) : dif i u Ω 0 = 0 := by
  unfold dif; simp [expect, inner]

lemma dif_sum (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) {α : Type*}
    (s : Finset α) (M : α → Op n d) : dif i u Ω (∑ z ∈ s, M z) = ∑ z ∈ s, dif i u Ω (M z) := by
  induction s using Finset.induction_on with
  | empty => simp [dif_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dif_add, ih]

lemma dif_smul (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) (c : ℂ) (M : Op n d) :
    dif i u Ω (c • M) = c * dif i u Ω M := by
  unfold dif; rw [Matrix.mul_smul, Matrix.smul_mul, expect_smul, expect_smul]; ring

lemma dif_site (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1) (Ω : Vec n d)
    (hinv : u * siteState Ω i * star u = siteState Ω i) (o : Matrix (Fin d) (Fin d) ℂ) :
    dif i u Ω (siteOp i o) = 0 := by
  unfold dif
  rw [star_siteOp, siteOp_mul, siteOp_mul, expect_siteOp_inv i o u Ω hu hinv, sub_self]

lemma dif_comm (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1) (Ω : Vec n d)
    (G : Op n d) (hc : siteOp i u * G = G * siteOp i u) : dif i u Ω G = 0 := by
  unfold dif
  rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, star_siteOp, siteOp_mul, hu, siteOp_one,
    Matrix.one_mul, sub_self]

lemma dif_ham (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1)
    (hinv : u * siteState Ω i * star u = siteState Ω i) (hloc : IsKLocalFamily k h) :
    dif i u Ω (ham h) = dif i u Ω (∑ Z ∈ Tset i, h Z) := by
  unfold ham
  rw [dif_sum, dif_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z => Z ∈ Tset i)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun Z => Z ∉ Tset i), add_zero]
  · congr 1; ext Z; simp
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tset, not_and, not_not] at hZ
    by_cases hiZ : i ∈ Z
    · have := hZ hiZ
      subst this
      obtain ⟨o, ho⟩ := single_site i (hloc {i}).2.1
      rw [ho]; exact dif_site i u hu Ω hinv o
    · exact dif_comm i u hu Ω _ (siteOp_comm_supp i u (hloc Z).2.1 hiZ)

lemma d_pos (hdn : d < n) (hΩ : vnorm Ω = 1) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exfalso
    subst hd
    have hn : 0 < n := hdn
    have : IsEmpty (Cfg n 0) := ⟨fun x => (x ⟨0, hn⟩).elim0⟩
    unfold vnorm at hΩ
    rw [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero] at hΩ
    exact zero_ne_one hΩ
  · exact hd

end key


section key2
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

lemma C1_smul (i : Fin n) (p q : Fin d) (c : ℂ) (H : Op n d) :
    C1 i p q (c • H) = c • C1 i p q H := by
  unfold C1; split_ifs
  · exact pme_smul _ _ _ _ _
  · rw [pme_smul, pme_smul, ← smul_add, smul_comm]
lemma C2_smul (i : Fin n) (p q : Fin d) (c : ℂ) (H : Op n d) :
    C2 i p q (c • H) = c • C2 i p q H := by
  unfold C2; split_ifs
  · exact pme_smul _ _ _ _ _
  · rw [pme_smul, pme_smul, ← smul_sub, smul_comm]

lemma vnorm_le_sqrt {v : Vec n d} {b : ℝ} (hv : vnorm v ^ 2 ≤ b) : vnorm v ≤ Real.sqrt b := by
  rw [← Real.sqrt_sq (vnorm_nonneg v)]; exact Real.sqrt_le_sqrt hv

lemma gbar_nonneg (hkac : KacBound g0 g1 h) (hn2 : 2 ≤ n) : 0 ≤ gbar g0 g1 := by
  have h0 : 0 ≤ g0 := (opNorm_nonneg _).trans (hkac.1 ⟨0, by omega⟩)
  unfold gbar; linarith [g1_nonneg hkac hn2]

/-- one term of the decomposition -/
lemma term_bound (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) (i : Fin n) (hn2 : 2 ≤ n)
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : star u * u = 1)
    (hinv : u * siteState Ω i * star u = siteState Ω i) (e : Fin d → ℂ) (he1 : vnorm e = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : opNorm X ≤ 1) (Cm : Op n d → Op n d)
    (hCsum : ∀ (s : Finset (Finset (Fin n))) (H : Finset (Fin n) → Op n d),
      Cm (∑ z ∈ s, H z) = ∑ z ∈ s, Cm (H z))
    (hCsmul : ∀ (c : ℂ) H, Cm (c • H) = c • Cm H)
    (hCn : ∀ H, opNorm (Cm H) ≤ opNorm H)
    (hCs : ∀ H Z, IsSupportedOn H Z → i ∈ Z → IsSupportedOn (Cm H) (Z.erase i))
    (hCh : ∀ H, Hᴴ = H → (Cm H)ᴴ = Cm H)
    (hCc : ∀ H (A : Matrix (Fin d) (Fin d) ℂ), siteOp i A * Cm H = Cm H * siteOp i A)
    (q : ℝ) (hq : vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) ≤ q) :
    ‖dif i u Ω (siteOp i X * Cm (∑ Z ∈ Tset i, h Z))‖ ≤
      12 * q * Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ) := by
  have hV := vnorm_le_sqrt (var_bound hdn hloc hkac hΔ hgs i hn2 Cm hCsum hCsmul hCn hCs hCh)
  have hGH : (Cm (∑ Z ∈ Tset i, h Z))ᴴ = Cm (∑ Z ∈ Tset i, h Z) :=
    hCh _ (herm_sum _ _ fun Z _ => (hloc Z).1)
  have ht := term_diff i u hu Ω hinv X (Cm (∑ Z ∈ Tset i, h Z)) hGH
    (fun A => hCc _ A) e (unit_dot e he1)
  have hs := shift_norm X hX e he1
  unfold dif
  refine ht.trans ?_
  have h0 := vnorm_nonneg (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω)
  have h1 := vnorm_nonneg ((Cm (∑ Z ∈ Tset i, h Z) -
    ((expect (Cm (∑ Z ∈ Tset i, h Z)) Ω).re : ℂ) • 1) *ᵥ Ω)
  have h2 := opNorm_nonneg (X - (star e ⬝ᵥ (X *ᵥ e)) • 1)
  calc 6 * opNorm (X - (star e ⬝ᵥ (X *ᵥ e)) • 1) *
        vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) *
        vnorm ((Cm (∑ Z ∈ Tset i, h Z) - ((expect (Cm (∑ Z ∈ Tset i, h Z)) Ω).re : ℂ) • 1) *ᵥ Ω)
      ≤ 6 * 2 * q * Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ) := by
        have hA : 6 * opNorm (X - (star e ⬝ᵥ (X *ᵥ e)) • 1) ≤ 6 * 2 := by linarith
        have hq0 : 0 ≤ q := h0.trans hq
        exact mul_le_mul (mul_le_mul hA hq h0 (by norm_num)) hV h1 (by positivity)
    _ = _ := by ring

end key2


section key3
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

theorem key (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) (i : Fin n) (δ : ℝ)
    (hrob : IsRobustAt (ham h) Ω i δ) (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinv : u * siteState Ω i * star u = siteState Ω i) :
    energyShift (ham h) Ω i u ≤ (d : ℝ) ^ 2 * (12 * Real.sqrt (2 * δ / Δ) *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ)) := by
  have hΩ : vnorm Ω = 1 := hgs.1
  have hd := d_pos hdn hΩ
  have hn2 : 2 ≤ n := by omega
  have hu' : star u * u = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  obtain ⟨e, he⟩ := exists_dom _ (siteState_herm Ω i) hd
  have hq := vnorm_le_sqrt (Q_bound hdn hloc hkac hΔ hgs i δ hrob e he)
  set B := 12 * Real.sqrt (2 * δ / Δ) *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ) with hB
  have hT1 : ∀ p q : Fin d, ‖dif i u Ω (siteOp i (X1 p q) * C1 i p q (∑ Z ∈ Tset i, h Z))‖ ≤ B :=
    fun p q => term_bound hdn hloc hkac hΔ hgs i hn2 u hu' hinv e he.1 (X1 p q) (X1_norm p q)
      (C1 i p q) (C1_sum i p q) (C1_smul i p q) (C1_norm i p q)
      (fun H Z hH hi => C1_supp hH i hi p q) (fun H hH => C1_ct i p q hH)
      (fun H A => C1_comm i p q H A) _ hq
  have hT2 : ∀ p q : Fin d, ‖dif i u Ω (siteOp i (X2 p q) * C2 i p q (∑ Z ∈ Tset i, h Z))‖ ≤ B :=
    fun p q => term_bound hdn hloc hkac hΔ hgs i hn2 u hu' hinv e he.1 (X2 p q) (X2_norm p q)
      (C2 i p q) (C2_sum i p q) (C2_smul i p q) (C2_norm i p q)
      (fun H Z hH hi => C2_supp hH i hi p q) (fun H hH => C2_ct i p q hH)
      (fun H A => C2_comm i p q H A) _ hq
  have hdef : energyShift (ham h) Ω i u = ‖dif i u Ω (ham h)‖ := rfl
  rw [hdef, dif_ham i u hu' hinv hloc]
  set Hint := ∑ Z ∈ Tset i, h Z with hHint
  rw [decomp2 i Hint, dif_sum]
  simp_rw [dif_sum, dif_smul, dif_add]
  calc ‖∑ p, ∑ q, (1/2 : ℂ) * (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint) +
          dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))‖
      ≤ ∑ p, ∑ q, ‖(1/2 : ℂ) * (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint) +
          dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ _p : Fin d, ∑ _q : Fin d, B := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul]
        have : ‖(1/2 : ℂ)‖ = 1/2 := by simp
        rw [this]
        have := norm_add_le (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint))
          (dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))
        linarith [hT1 p q, hT2 p q]
    _ = (d : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end key3


section final
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

lemma arith (hΔ : 0 < Δ) (hn2 : 2 ≤ n) (hg1 : 0 ≤ g1) (hgb : 0 ≤ gbar g0 g1) (δ : ℝ)
    (hδ : 0 ≤ δ) :
    (d : ℝ) ^ 2 * (12 * Real.sqrt (2 * δ / Δ) *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ)) ≤
    12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (2 * gbar g0 g1 / n) / Δ * Real.sqrt δ := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hA : 0 ≤ 2 * δ / Δ := by positivity
  have hV : 0 ≤ (g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ := by
    have : (0:ℝ) ≤ n - 1 := by linarith
    positivity
  have hG : 0 ≤ 2 * gbar g0 g1 / n := by positivity
  refine sq_le_of_sq (by positivity) (by unfold gammaK; positivity) ?_
  set X : ℝ := 10368 * (d:ℝ) ^ 4 * (k:ℝ) ^ 4 * g1 ^ 2 * gbar g0 g1 * δ / ((n:ℝ) ^ 2 * Δ ^ 2)
    with hX
  have hX0 : 0 ≤ X := by positivity
  have eL : ((d : ℝ) ^ 2 * (12 * Real.sqrt (2 * δ / Δ) *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ))) ^ 2 =
      X * (n - 1) := by
    simp only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hV]
    rw [hX]; field_simp; ring
  have eR : (12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (2 * gbar g0 g1 / n) / Δ *
      Real.sqrt δ) ^ 2 = X * n := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hG, Real.sq_sqrt hδ]
    rw [hX]; unfold gammaK; field_simp; ring
  rw [eL, eR]
  nlinarith

end final


section main
set_option linter.unusedSectionVars false
variable {k : ℕ}

theorem t1 (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) :
    deltaRob (ham h) Ω ≤
      (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (2 * gbar g0 g1 / n) := by
  have hΩ : vnorm Ω = 1 := hgs.1
  have hd := d_pos hdn hΩ
  have hn2 : 2 ≤ n := by omega
  have hg1 := g1_nonneg hkac hn2
  have hgb := gbar_nonneg hkac hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hG : 0 ≤ 2 * gbar g0 g1 / n := by positivity
  set Ct := 12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (2 * gbar g0 g1 / n) / Δ with hCt
  have hRHS : (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (2 * gbar g0 g1 / n) = Ct ^ 2 := by
    rw [hCt]; simp only [div_pow, mul_pow, Real.sq_sqrt hG]; ring
  have hRHS0 : 0 ≤ (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (2 * gbar g0 g1 / n) := by
    positivity
  unfold deltaRob
  set S := {δ : ℝ | ∃ i : Fin n, ∃ u ∈ Matrix.unitaryGroup (Fin d) ℂ,
    u * siteState Ω i * star u = siteState Ω i ∧ δ = energyShift (ham h) Ω i u} with hS
  by_cases hb : BddAbove S
  · have h0S : (0 : ℝ) ∈ S := by
      refine ⟨⟨0, by omega⟩, 1, one_mem _, by rw [Matrix.one_mul, star_one, Matrix.mul_one], ?_⟩
      unfold energyShift
      rw [siteOp_one, star_one, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero]
    have hne : S.Nonempty := ⟨0, h0S⟩
    have hδ0 : 0 ≤ sSup S := le_csSup hb h0S
    have hrob : ∀ i, IsRobustAt (ham h) Ω i (sSup S) :=
      fun i u hu hinv => le_csSup hb ⟨i, u, hu, hinv, rfl⟩
    have hle : sSup S ≤ Ct * Real.sqrt (sSup S) := by
      refine csSup_le hne ?_
      rintro δ ⟨i, u, hu, hinv, rfl⟩
      exact (key hdn hloc hkac hΔ hgs i (sSup S) (hrob i) u hu hinv).trans
        (arith hΔ hn2 hg1 hgb (sSup S) hδ0)
    rw [hRHS]
    rcases hδ0.eq_or_lt with hz | hpos
    · rw [← hz]; positivity
    · have hs : 0 < Real.sqrt (sSup S) := Real.sqrt_pos.mpr hpos
      have h1 : Real.sqrt (sSup S) * Real.sqrt (sSup S) ≤ Ct * Real.sqrt (sSup S) := by
        rw [Real.mul_self_sqrt hδ0]; exact hle
      have h2 : Real.sqrt (sSup S) ≤ Ct := le_of_mul_le_mul_right h1 hs
      calc sSup S = Real.sqrt (sSup S) ^ 2 := (Real.sq_sqrt hδ0).symm
        _ ≤ Ct ^ 2 := pow_le_pow_left₀ hs.le h2 2
  · rw [Real.sSup_of_not_bddAbove hb]
    exact hRHS0

end main


section remark
set_option linter.unusedSectionVars false
variable {k : ℕ} {g0 g1 : ℝ} {h : Finset (Fin n) → Op n d} {Ω : Vec n d} {E0 Δ : ℝ}

theorem key1 (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) (i : Fin n)
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinv : u * siteState Ω i * star u = siteState Ω i) :
    energyShift (ham h) Ω i u ≤ (d : ℝ) ^ 2 * (12 * 1 *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ)) := by
  have hΩ : vnorm Ω = 1 := hgs.1
  have hd := d_pos hdn hΩ
  have hn2 : 2 ≤ n := by omega
  have hu' : star u * u = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  obtain ⟨e, he⟩ := exists_dom _ (siteState_herm Ω i) hd
  have hq : vnorm (siteOp i (1 - Matrix.vecMulVec e (star e)) *ᵥ Ω) ≤ 1 := by
    obtain ⟨hQH, hQQ⟩ := ketbra_proj' e (unit_dot e he.1)
    refine (siteOp_mulVec_le i _ Ω).trans ?_
    rw [hΩ, mul_one]; exact opNorm_proj_le hQH hQQ
  set B := 12 * 1 *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ) with hB
  have hT1 : ∀ p q : Fin d, ‖dif i u Ω (siteOp i (X1 p q) * C1 i p q (∑ Z ∈ Tset i, h Z))‖ ≤ B :=
    fun p q => term_bound hdn hloc hkac hΔ hgs i hn2 u hu' hinv e he.1 (X1 p q) (X1_norm p q)
      (C1 i p q) (C1_sum i p q) (C1_smul i p q) (C1_norm i p q)
      (fun H Z hH hi => C1_supp hH i hi p q) (fun H hH => C1_ct i p q hH)
      (fun H A => C1_comm i p q H A) _ hq
  have hT2 : ∀ p q : Fin d, ‖dif i u Ω (siteOp i (X2 p q) * C2 i p q (∑ Z ∈ Tset i, h Z))‖ ≤ B :=
    fun p q => term_bound hdn hloc hkac hΔ hgs i hn2 u hu' hinv e he.1 (X2 p q) (X2_norm p q)
      (C2 i p q) (C2_sum i p q) (C2_smul i p q) (C2_norm i p q)
      (fun H Z hH hi => C2_supp hH i hi p q) (fun H hH => C2_ct i p q hH)
      (fun H A => C2_comm i p q H A) _ hq
  have hdef : energyShift (ham h) Ω i u = ‖dif i u Ω (ham h)‖ := rfl
  rw [hdef, dif_ham i u hu' hinv hloc]
  set Hint := ∑ Z ∈ Tset i, h Z with hHint
  rw [decomp2 i Hint, dif_sum]
  simp_rw [dif_sum, dif_smul, dif_add]
  calc ‖∑ p, ∑ q, (1/2 : ℂ) * (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint) +
          dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))‖
      ≤ ∑ p, ∑ q, ‖(1/2 : ℂ) * (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint) +
          dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ _p : Fin d, ∑ _q : Fin d, B := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul]
        have : ‖(1/2 : ℂ)‖ = 1/2 := by simp
        rw [this]
        have := norm_add_le (dif i u Ω (siteOp i (X1 p q) * C1 i p q Hint))
          (dif i u Ω (siteOp i (X2 p q) * C2 i p q Hint))
        linarith [hT1 p q, hT2 p q]
    _ = (d : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma arith1 (hΔ : 0 < Δ) (hn2 : 2 ≤ n) (hg1 : 0 ≤ g1) (hgb : 0 ≤ gbar g0 g1) :
    (d : ℝ) ^ 2 * (12 * 1 *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ)) ≤
    12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (gbar g0 g1 / (n * Δ)) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hV : 0 ≤ (g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ := by
    have : (0:ℝ) ≤ n - 1 := by linarith
    positivity
  have hG : 0 ≤ gbar g0 g1 / (n * Δ) := by positivity
  refine sq_le_of_sq (by positivity) (by unfold gammaK; positivity) ?_
  set X : ℝ := 5184 * (d:ℝ) ^ 4 * (k:ℝ) ^ 4 * g1 ^ 2 * gbar g0 g1 / ((n:ℝ) ^ 2 * Δ)
    with hX
  have hX0 : 0 ≤ X := by positivity
  have eL : ((d : ℝ) ^ 2 * (12 * 1 *
      Real.sqrt ((g1 / n) ^ 2 * (36 * (k : ℝ) ^ 4 * gbar g0 g1 * (n - 1)) / Δ))) ^ 2 =
      X * (n - 1) := by
    simp only [mul_pow, Real.sq_sqrt hV]
    rw [hX]; field_simp; ring
  have eR : (12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (gbar g0 g1 / (n * Δ))) ^ 2 =
      X * n := by
    simp only [mul_pow, Real.sq_sqrt hG]
    rw [hX]; unfold gammaK; field_simp; ring
  rw [eL, eR]
  nlinarith

theorem rS36 (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) :
    deltaRob (ham h) Ω ≤
      min ((12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (2 * gbar g0 g1 / n))
        (12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (gbar g0 g1 / (n * Δ))) := by
  refine le_min (t1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs) ?_
  have hΩ : vnorm Ω = 1 := hgs.1
  have hd := d_pos hdn hΩ
  have hn2 : 2 ≤ n := by omega
  have hg1 := g1_nonneg hkac hn2
  have hgb := gbar_nonneg hkac hn2
  unfold deltaRob
  refine csSup_le ⟨0, ⟨⟨0, by omega⟩, 1, one_mem _,
    by rw [Matrix.one_mul, star_one, Matrix.mul_one], by
      unfold energyShift
      rw [siteOp_one, star_one, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero]⟩⟩ ?_
  rintro δ ⟨i, u, hu, hinv, rfl⟩
  exact (key1 hdn hloc hkac hΔ hgs i u hu hinv).trans (arith1 hΔ hn2 hg1 hgb)

end remark

end W56A
end FullyConnectedAreaLaw

namespace FullyConnectedAreaLaw
namespace W56C

open Classical

section ent
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_cfc (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (cfc f ρ).trace = ∑ j, ((f (hρ.eigenvalues j) : ℝ) : ℂ) := by
  rw [hρ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  rw [show (star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)) * (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
    = 1 from Unitary.coe_star_mul_self _, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma vn_eq (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    StationarityTest.Supplement.vnEntropy ρ = ∑ j, Real.negMulLog (hρ.eigenvalues j) := by
  unfold StationarityTest.Supplement.vnEntropy
  rw [trace_cfc ρ hρ, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_re, Real.negMulLog]; ring

lemma g_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * (1 - Real.log x) ≤ y * (1 - Real.log y) := by
  have hly : Real.log y ≤ 0 := Real.log_nonpos (hx.trans hxy) hy
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; nlinarith [hx.trans hxy]
  · have hy0 : 0 < y := hpos.trans_le hxy
    have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hpos)
    rw [Real.log_div hy0.ne' hpos.ne'] at h1
    have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      have e : x * (y / x - 1) = y - x := by field_simp
      linarith
    nlinarith

lemma eta_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.negMulLog (1 - s) ≤ s := by
  rcases h1.eq_or_lt with h | h
  · rw [h, sub_self, Real.negMulLog_zero]; norm_num
  · have hpos : 0 < 1 - s := by linarith
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    unfold Real.negMulLog
    have h2 : -Real.log (1 - s) ≤ s / (1 - s) := by
      rw [div_eq_mul_inv]; nlinarith [mul_inv_cancel₀ hpos.ne']
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h3
    linarith

end ent


section site
set_option linter.unusedSectionVars false
variable {d : ℕ}

lemma rest_bound (lam : Fin d → ℝ) (k : Fin d) (h0 : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    ∑ j ∈ Finset.univ.erase k, Real.negMulLog (lam j) ≤
      (1 - lam k) * Real.log d - (1 - lam k) * Real.log (1 - lam k) := by
  have hsum : ∑ j ∈ Finset.univ.erase k, lam j = 1 - lam k := by
    rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
  set t := Finset.univ.erase k with ht
  set m := t.card with hm
  have hmd : m = d - 1 := by
    rw [hm, ht, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact k.elim0)
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have htE : t = ∅ := Finset.card_eq_zero.mp hm0
    rw [htE, Finset.sum_empty] at hsum ⊢
    rw [← hsum]; simp
  · set s := 1 - lam k with hsdef
    have hs0 : 0 ≤ s := by rw [← hsum]; exact Finset.sum_nonneg fun j _ => h0 j
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (m : ℝ)) (p := lam)
      (fun j _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, ← hm]; field_simp)
      (fun j _ => Set.mem_Ici.mpr (h0 j))
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum] at hJ
    have hJ' : ∑ j ∈ t, Real.negMulLog (lam j) ≤ m * Real.negMulLog (s / m) := by
      have := mul_le_mul_of_nonneg_left hJ hmR.le
      rwa [← mul_assoc, mul_one_div_cancel hmR.ne', one_mul, one_div, ← div_eq_inv_mul] at this
    refine hJ'.trans ?_
    have hlm : Real.log m ≤ Real.log d := by
      apply Real.log_le_log hmR
      have : (m : ℝ) = d - 1 := by rw [hmd]; push_cast [hd1]; ring
      linarith
    rcases hs0.eq_or_lt with hz | hpos
    · rw [← hz]; simp
    · unfold Real.negMulLog
      rw [Real.log_div hpos.ne' hmR.ne']
      have : (m : ℝ) * (-(s / m) * (Real.log s - Real.log m)) = s * Real.log m - s * Real.log s := by
        field_simp; ring
      rw [this]
      nlinarith

lemma quad (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (v : Fin d → ℂ) :
    expect ρ v = ∑ j, (hρ.eigenvalues j : ℂ) *
      ‖(star (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) j‖ ^ 2 := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hρU : ρ = U * Matrix.diagonal (fun j => (hρ.eigenvalues j : ℂ)) * star U := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    conv_lhs => rw [this]
    rfl
  unfold expect inner
  conv_lhs => rw [hρU]
  have e1 : (U * Matrix.diagonal (fun j => (hρ.eigenvalues j : ℂ)) * star U) *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun j => (hρ.eigenvalues j : ℂ)) *ᵥ (star U *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e1]
  have h2 : ∀ w : Fin d → ℂ, ∑ x, star (v x) * (U *ᵥ w) x = ∑ j, star ((star U *ᵥ v) j) * w j := by
    intro w
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.star_def]
  rw [mul_comm (starRingEnd ℂ _), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma normU (U : Matrix (Fin d) (Fin d) ℂ) (hU : U * star U = 1) (v : Fin d → ℂ) :
    ∑ j, ‖(star U *ᵥ v) j‖ ^ 2 = vnorm v ^ 2 := by
  have h : ∀ w : Fin d → ℂ, ∑ j, ‖w j‖ ^ 2 = (∑ j, star (w j) * w j).re := by
    intro w; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h, vnorm, Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)]
  have e : ∑ j, star ((star U *ᵥ v) j) * (star U *ᵥ v) j = ∑ x, star (v x) * v x := by
    have : ∀ w, ∑ j, star ((star U *ᵥ v) j) * w j = ∑ x, star (v x) * (U *ᵥ w) x := by
      intro w
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.star_apply, star_sum, star_mul',
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [this, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [e, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp

end site


section site2
set_option linter.unusedSectionVars false
open scoped ComplexOrder
variable {d : ℕ}

lemma site_bound (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (e : Fin d → ℂ) (he : IsDominantVec ρ e) :
    StationarityTest.Supplement.vnEntropy ρ ≤
      (1 - (expect ρ e).re) * (1 - Real.log (1 - (expect ρ e).re)) +
        (1 - (expect ρ e).re) * Real.log d := by
  have hH : ρ.IsHermitian := hρ.1
  set lam := hH.eigenvalues with hlam
  have h0 : ∀ j, 0 ≤ lam j := hρ.eigenvalues_nonneg
  have hs : ∑ j, lam j = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum] at h2
    simp only [Complex.one_re, Complex.ofReal_re] at h2
    exact h2.symm
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso; subst h
      have := he.1; unfold vnorm at this; simp at this
    · exact h
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hq := quad ρ hH e
  have hn := normU U hUU' e
  rw [he.1, one_pow] at hn
  have hre : (expect ρ e).re = ∑ j, lam j * ‖(star U *ᵥ e) j‖ ^ 2 := by
    rw [hq, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR : (expect ρ e).re ≤ lam k := by
    rw [hre]
    calc ∑ j, lam j * ‖(star U *ᵥ e) j‖ ^ 2 ≤ ∑ j, lam k * ‖(star U *ᵥ e) j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ _))
            (by positivity)
      _ = lam k := by rw [← Finset.mul_sum, hn, mul_one]
  have hR0 : 0 ≤ (expect ρ e).re := by
    rw [hre]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (by positivity)
  have hk1 : lam k ≤ 1 := by
    rw [← hs]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ k)
  rw [vn_eq ρ hH, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hr := rest_bound lam k h0 hs
  have he1 : Real.negMulLog (lam k) ≤ 1 - lam k := by
    have := eta_one_sub (s := 1 - lam k) (by linarith) (by linarith [h0 k])
    rwa [sub_sub_cancel] at this
  have hg := g_mono (x := 1 - lam k) (y := 1 - (expect ρ e).re) (by linarith) (by linarith)
    (by linarith)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hm : (1 - lam k) * Real.log d ≤ (1 - (expect ρ e).re) * Real.log d :=
    mul_le_mul_of_nonneg_right (by linarith) hlogd
  nlinarith

end site2


section reidx
set_option linter.unusedSectionVars false

lemma sum_f_eig {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (e : ι ≃ κ) (hM' : (Matrix.reindex e e M).IsHermitian)
    (f : ℝ → ℝ) : ∑ j, f (hM'.eigenvalues j) = ∑ j, f (hM.eigenvalues j) := by
  have h1 := hM'.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_reindex] at h1
  rw [h1] at h2
  have h3 := congrArg (fun m => (Multiset.map (fun z : ℂ => f z.re) m).sum) h2
  have hfun : ∀ r : ℝ, ((RCLike.ofReal r : ℂ)).re = r := fun r => Complex.ofReal_re r
  simp only [Multiset.map_map, Function.comp_def, hfun] at h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact h3

lemma vn_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (e : ι ≃ κ) :
    StationarityTest.Supplement.vnEntropy (Matrix.reindex e e M) =
      StationarityTest.Supplement.vnEntropy M := by
  have hM' : (Matrix.reindex e e M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hM]
  rw [vn_eq _ hM', vn_eq _ hM, sum_f_eig M hM e hM']

lemma qa_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    QAlgorithms.vnEntropy M = StationarityTest.Supplement.vnEntropy M / Real.log 2 := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc M hM, vn_eq M hM, Complex.re_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_re, Real.negMulLog, Real.logb]; ring

lemma traceRight_herm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix (ι × κ) (ι × κ) ℂ)
    (hM : M.IsHermitian) : (QAlgorithms.traceRight M).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, QAlgorithms.traceRight, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.conjTranspose_apply, hM]

lemma traceLeft_herm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix (ι × κ) (ι × κ) ℂ)
    (hM : M.IsHermitian) : (QAlgorithms.traceLeft M).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, QAlgorithms.traceLeft, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.conjTranspose_apply, hM]

lemma subadd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix (ι × κ) (ι × κ) ℂ) (hM : QAlgorithms.IsDensityMatrix M) :
    StationarityTest.Supplement.vnEntropy M ≤
      StationarityTest.Supplement.vnEntropy (QAlgorithms.traceRight M) +
        StationarityTest.Supplement.vnEntropy (QAlgorithms.traceLeft M) := by
  have h := QAlgorithms.Arunachalam.vnEntropy_subadditive M hM
  have hH : M.IsHermitian := hM.1.1
  rw [qa_eq M hH, qa_eq _ (traceRight_herm M hH), qa_eq _ (traceLeft_herm M hH),
    ← add_div] at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_div_iff_of_pos_right hl).mp h

end reidx


section bip
set_option linter.unusedSectionVars false
variable {n d : ℕ}

/-- splitting the configurations of `insert i A'` -/
def eIns (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') :
    (↥(insert i A') → Fin d) ≃ Fin d × (↥A' → Fin d) where
  toFun a := (a ⟨i, Finset.mem_insert_self i A'⟩, fun j => a ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  invFun p := fun j => if h : j.1 = i then p.1 else
    p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
  left_inv a := by
    funext j
    by_cases h : j.1 = i
    · simp only [h, dif_pos]; congr 1; exact Subtype.ext h.symm
    · simp only [h, dif_neg, not_false_eq_true]
  right_inv p := by
    obtain ⟨s, α⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨by simp, ?_⟩
    funext j
    have : j.1 ≠ i := fun h => hi (h ▸ j.2)
    simp [this]

lemma eIns_symm_val (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') (s : Fin d)
    (α : ↥A' → Fin d) (j : ↥(insert i A')) :
    (eIns i A' hi).symm (s, α) j =
      if h : j.1 = i then s else α ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩ := rfl

/-- `glue` as an equivalence -/
def eGlue (A : Finset (Fin n)) : (↥A → Fin d) × (↥(Aᶜ) → Fin d) ≃ Cfg n d where
  toFun p := glue A p.1 p.2
  invFun x := (fun j => x j.1, fun j => x j.1)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext j; simp [glue, j.2]
    · funext j
      have : j.1 ∉ A := Finset.mem_compl.mp j.2
      simp [glue, this]
  right_inv x := by
    funext j; by_cases h : j ∈ A <;> simp [glue, h]

lemma trace_reduced (Ω : Vec n d) (A : Finset (Fin n)) :
    (reducedState Ω A).trace = ((vnorm Ω ^ 2 : ℝ) : ℂ) := by
  unfold vnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)]
  simp only [Matrix.trace, Matrix.diag, reducedState, Matrix.of_apply]
  rw [← Fintype.sum_prod_type' (f := fun a b => Ω (glue A a b) * star (Ω (glue A a b)))]
  rw [show ∑ p : (↥A → Fin d) × (↥(Aᶜ) → Fin d), Ω (glue A p.1 p.2) * star (Ω (glue A p.1 p.2)) =
      ∑ x, Ω x * star (Ω x) from Fintype.sum_equiv (eGlue A) _ _ (fun p => rfl)]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

end bip


section bip2
set_option linter.unusedSectionVars false
variable {n d : ℕ}

def ePhi (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') :
    (↥A' → Fin d) × (↥((insert i A')ᶜ) → Fin d) ≃ ({j : Fin n // j ≠ i} → Fin d) where
  toFun p := fun j => if h : j.1 ∈ A' then p.1 ⟨j.1, h⟩ else
    p.2 ⟨j.1, Finset.mem_compl.mpr (fun hm => (Finset.mem_insert.mp hm).elim j.2 h)⟩
  invFun β := (fun j => β ⟨j.1, fun h => hi (h ▸ j.2)⟩,
    fun j => β ⟨j.1, fun h => Finset.mem_compl.mp j.2 (by rw [h]; exact Finset.mem_insert_self i A')⟩)
  left_inv p := by
    obtain ⟨α, b⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext j; simp [j.2]
    · funext j
      have : j.1 ∉ A' := fun h => Finset.mem_compl.mp j.2 (Finset.mem_insert_of_mem h)
      simp [this]
  right_inv β := by
    funext j; by_cases h : j.1 ∈ A' <;> simp [h]

def ePsi (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') :
    Fin d × (↥((insert i A')ᶜ) → Fin d) ≃ (↥(A'ᶜ) → Fin d) where
  toFun p := fun j => if h : j.1 = i then p.1 else
    p.2 ⟨j.1, Finset.mem_compl.mpr (fun hm => (Finset.mem_insert.mp hm).elim h
      (Finset.mem_compl.mp j.2))⟩
  invFun b' := (b' ⟨i, Finset.mem_compl.mpr hi⟩,
    fun j => b' ⟨j.1, Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp j.2
      (Finset.mem_insert_of_mem h))⟩)
  left_inv p := by
    obtain ⟨s, b⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨by simp, ?_⟩
    funext j
    have : j.1 ≠ i := fun h => Finset.mem_compl.mp j.2 (by rw [h]; exact Finset.mem_insert_self i A')
    simp [this]
  right_inv b' := by
    funext j
    by_cases h : j.1 = i
    · simp only [h, dif_pos]; congr 1; exact Subtype.ext h.symm
    · simp [h]

lemma glue_phi (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') (s : Fin d) (α : ↥A' → Fin d)
    (b : ↥((insert i A')ᶜ) → Fin d) :
    glue (insert i A') ((eIns i A' hi).symm (s, α)) b = glue1 i s (ePhi i A' hi (α, b)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [glue, glue1, eIns_symm_val]
  · by_cases hA : j ∈ A'
    · have hm : j ∈ insert i A' := Finset.mem_insert_of_mem hA
      simp [glue, glue1, eIns_symm_val, hj, hA, hm, ePhi]
    · have hm : j ∉ insert i A' := fun h => (Finset.mem_insert.mp h).elim hj hA
      simp [glue, glue1, hj, hA, hm, ePhi]

lemma glue_psi (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') (s : Fin d) (α : ↥A' → Fin d)
    (b : ↥((insert i A')ᶜ) → Fin d) :
    glue (insert i A') ((eIns i A' hi).symm (s, α)) b = glue A' α (ePsi i A' hi (s, b)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [glue, eIns_symm_val, hi, ePsi]
  · by_cases hA : j ∈ A'
    · have hm : j ∈ insert i A' := Finset.mem_insert_of_mem hA
      simp [glue, eIns_symm_val, hj, hA, hm]
    · have hm : j ∉ insert i A' := fun h => (Finset.mem_insert.mp h).elim hj hA
      simp [glue, hj, hA, hm, ePsi]

lemma tr_right (Ω : Vec n d) (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') :
    QAlgorithms.traceRight (Matrix.reindex (eIns i A' hi) (eIns i A' hi)
      (reducedState Ω (insert i A'))) = siteState Ω i := by
  ext s t
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    reducedState, siteState]
  rw [← Fintype.sum_prod_type' (f := fun α b =>
    Ω (glue (insert i A') ((eIns i A' hi).symm (s, α)) b) *
      star (Ω (glue (insert i A') ((eIns i A' hi).symm (t, α)) b)))]
  simp only [glue_phi]
  exact Fintype.sum_equiv (ePhi i A' hi) _ _ (fun p => rfl)

lemma tr_left (Ω : Vec n d) (i : Fin n) (A' : Finset (Fin n)) (hi : i ∉ A') :
    QAlgorithms.traceLeft (Matrix.reindex (eIns i A' hi) (eIns i A' hi)
      (reducedState Ω (insert i A'))) = reducedState Ω A' := by
  ext α α'
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    reducedState]
  rw [← Fintype.sum_prod_type' (f := fun s b =>
    Ω (glue (insert i A') ((eIns i A' hi).symm (s, α)) b) *
      star (Ω (glue (insert i A') ((eIns i A' hi).symm (s, α')) b)))]
  simp only [glue_psi]
  exact Fintype.sum_equiv (ePsi i A' hi) _ _ (fun p => rfl)

end bip2


section induct
set_option linter.unusedSectionVars false
open scoped ComplexOrder
variable {n d : ℕ}

lemma reduced_psd (Ω : Vec n d) (A : Finset (Fin n)) : (reducedState Ω A).PosSemidef := by
  have : reducedState Ω A = coeffMatrix Ω A * (coeffMatrix Ω A)ᴴ := by
    ext a a'
    simp [reducedState, coeffMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma ent_empty (Ω : Vec n d) (hΩ : vnorm Ω = 1) : entEntropy Ω ∅ = 0 := by
  unfold entEntropy
  have hH : (reducedState Ω ∅).IsHermitian := (reduced_psd Ω ∅).1
  rw [vn_eq _ hH]
  have htr := hH.trace_eq_sum_eigenvalues
  rw [trace_reduced, hΩ] at htr
  rw [Fintype.sum_unique] at htr ⊢
  have h1 : hH.eigenvalues default = 1 := by
    have := congrArg Complex.re htr
    simpa using this.symm
  rw [h1, Real.negMulLog_one]

lemma ent_le_sum (Ω : Vec n d) (hΩ : vnorm Ω = 1) (A : Finset (Fin n)) :
    entEntropy Ω A ≤ ∑ i ∈ A, StationarityTest.Supplement.vnEntropy (siteState Ω i) := by
  induction A using Finset.induction_on with
  | empty => rw [ent_empty Ω hΩ, Finset.sum_empty]
  | insert i A' hi ih =>
    rw [Finset.sum_insert hi]
    set R := Matrix.reindex (eIns i A' hi) (eIns i A' hi) (reducedState Ω (insert i A')) with hR
    have hRd : QAlgorithms.IsDensityMatrix R := by
      refine ⟨(reduced_psd Ω (insert i A')).submatrix _, ?_⟩
      rw [hR]
      have : (Matrix.reindex (eIns i A' hi) (eIns i A' hi) (reducedState Ω (insert i A'))).trace =
          (reducedState Ω (insert i A')).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp (eIns i A' hi).symm (fun a => reducedState Ω (insert i A') a a)
      rw [this, trace_reduced, hΩ]; simp
    have hsub := subadd R hRd
    rw [hR, tr_right, tr_left] at hsub
    unfold entEntropy
    rw [← vn_reindex _ (reduced_psd Ω (insert i A')).1 (eIns i A' hi)]
    unfold entEntropy at ih
    linarith

end induct


section final
set_option linter.unusedSectionVars false
open scoped ComplexOrder
variable {n d k : ℕ}

lemma dom_bounds (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (e : Fin d → ℂ) (he : vnorm e = 1) : (expect ρ e).re ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1
  set lam := hH.eigenvalues with hlam
  have h0 : ∀ j, 0 ≤ lam j := hρ.eigenvalues_nonneg
  have hs : ∑ j, lam j = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum] at h2
    simp only [Complex.one_re] at h2
    exact h2.symm
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hq := quad ρ hH e
  have hn := normU U hUU' e
  rw [he, one_pow] at hn
  have hre : (expect ρ e).re = ∑ j, lam j * ‖(star U *ᵥ e) j‖ ^ 2 := by
    rw [hq, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  calc ∑ j, lam j * ‖(star U *ᵥ e) j‖ ^ 2 ≤ ∑ j, 1 * ‖(star U *ᵥ e) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← hs]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j)
    _ = 1 := by rw [← Finset.mul_sum, hn, mul_one]

lemma site_psd (Ω : Vec n d) (i : Fin n) : (siteState Ω i).PosSemidef := by
  set C : Matrix (Fin d) ({j : Fin n // j ≠ i} → Fin d) ℂ := Matrix.of fun s b => Ω (glue1 i s b)
  have : siteState Ω i = C * Cᴴ := by
    ext s t
    simp [siteState, C, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma site_trace (Ω : Vec n d) (hΩ : vnorm Ω = 1) (i : Fin n) : (siteState Ω i).trace = 1 := by
  have h := W56A.expect_siteOp i (1 : Matrix (Fin d) (Fin d) ℂ) Ω
  rw [W56A.siteOp_one, W56A.expect_one Ω hΩ, Matrix.one_mul] at h
  exact h.symm

lemma final_arith {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hd : 1 ≤ d) :
    p * (1 - Real.log p) + p * Real.log d ≤ 2 * p * Real.log (4 * Real.sqrt d / p) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [Real.log_div (by positivity) hp0.ne', Real.log_mul (by norm_num) hsd.ne',
    Real.log_sqrt (by positivity)]
  have hlp : Real.log p ≤ 0 := Real.log_nonpos hp0.le (by linarith)
  have hl4 : 1 ≤ 2 * Real.log 4 := by
    have := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  nlinarith

end final


section final2
set_option linter.unusedSectionVars false
open scoped ComplexOrder
variable {n d k : ℕ}

theorem c1 (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (hn : nZero k d g0 g1 Δ ≤ n) (A : Finset (Fin n)) :
    entEntropy Ω A ≤
      ((A.card : ℝ) / n) * (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (8 * gbar g0 g1 / Δ) *
        Real.log ((Real.sqrt d * Δ / gbar g0 g1) *
          (Δ / (12 * gammaK k * g1 * (d : ℝ) ^ 2)) ^ 2 * n) := by
  have hΩ : vnorm Ω = 1 := hgs.1
  have hd := W56A.d_pos hdn hΩ
  have hn2 : 2 ≤ n := by omega
  have hg1 := W56A.g1_nonneg hkac hn2
  have hgb := W56A.gbar_nonneg hkac hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set K := (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  set pt := 4 * K * gbar g0 g1 / (n * Δ) with hpt
  have hpt0 : 0 ≤ pt := by positivity
  have hpt2 : pt ≤ 1 / 2 := by
    have h1 : nZero k d g0 g1 Δ = K * (8 * gbar g0 g1 / Δ) := rfl
    rw [h1] at hn
    rw [hpt, div_le_iff₀ (by positivity)]
    have : K * (8 * gbar g0 g1 / Δ) = 8 * K * gbar g0 g1 / Δ := by ring
    rw [this, div_le_iff₀ hΔ] at hn
    nlinarith
  -- robustness at every site
  set S := {δ : ℝ | ∃ i : Fin n, ∃ u ∈ Matrix.unitaryGroup (Fin d) ℂ,
    u * siteState Ω i * star u = siteState Ω i ∧ δ = energyShift (ham h) Ω i u} with hS
  have hbdd : BddAbove S := ⟨_, by
    rintro δ ⟨i, u, hu, hinv, rfl⟩
    exact (W56A.key1 hdn hloc hkac hΔ hgs i u hu hinv).trans (W56A.arith1 hΔ hn2 hg1 hgb)⟩
  have hrob : ∀ i, IsRobustAt (ham h) Ω i (deltaRob (ham h) Ω) :=
    fun i u hu hinv => le_csSup hbdd ⟨i, u, hu, hinv, rfl⟩
  have hδ := W56A.t1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs
  -- per-site bound
  have hsite : ∀ i, StationarityTest.Supplement.vnEntropy (siteState Ω i) ≤
      pt * (1 - Real.log pt) + pt * Real.log d := by
    intro i
    obtain ⟨e, he⟩ := W56A.exists_dom _ (W56A.siteState_herm Ω i) hd
    have hp1 := (proposition_1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs i _ (hrob i) e he).2
    rw [site_trace Ω hΩ i, Complex.one_re] at hp1
    have hq0 : 0 ≤ 1 - (expect (siteState Ω i) e).re := by
      linarith [dom_bounds _ (site_psd Ω i) (site_trace Ω hΩ i) e he.1]
    have hqp : 1 - (expect (siteState Ω i) e).re ≤ pt := by
      refine hp1.trans ?_
      rw [hpt, div_le_div_iff₀ hΔ (by positivity)]
      have := mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)
      have e2 : 2 * (K * (2 * gbar g0 g1 / n)) = 4 * K * gbar g0 g1 / n := by ring
      rw [e2, le_div_iff₀ hn0] at this
      nlinarith
    have hsb := site_bound _ (site_psd Ω i) (site_trace Ω hΩ i) e he
    have hg := g_mono hq0 hqp (by linarith)
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hm := mul_le_mul_of_nonneg_right hqp hlogd
    linarith
  have hsum := (ent_le_sum Ω hΩ A).trans (Finset.sum_le_sum fun i _ => hsite i)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rcases hpt0.eq_or_lt with hz | hpos
  · -- degenerate case
    rw [← hz] at hsum
    simp only [zero_mul, mul_zero, add_zero] at hsum
    have hKg : K * gbar g0 g1 = 0 := by
      have : 4 * K * gbar g0 g1 / (n * Δ) = 0 := hz.symm
      rcases div_eq_zero_iff.mp this with h1 | h1
      · nlinarith
      · exfalso; exact (mul_pos hn0 hΔ).ne' h1
    have : ((A.card : ℝ) / n) * K * (8 * gbar g0 g1 / Δ) = 0 := by
      have : ((A.card : ℝ) / n) * K * (8 * gbar g0 g1 / Δ) =
        ((A.card : ℝ) / n) * (8 / Δ) * (K * gbar g0 g1) := by ring
      rw [this, hKg, mul_zero]
    rw [this, zero_mul]; exact hsum
  · refine hsum.trans ?_
    have hfa := final_arith hpos hpt2 hd
    have hK' : 0 < K := by
      by_contra hc
      have : K = 0 := le_antisymm (not_lt.mp hc) hK0
      rw [hpt, this] at hpos; simp at hpos
    have hgb' : 0 < gbar g0 g1 := by
      rcases hgb.eq_or_lt with h1 | h1
      · rw [hpt, ← h1] at hpos; simp at hpos
      · exact h1
    have hc0 : 12 * gammaK k * g1 * (d : ℝ) ^ 2 ≠ 0 := by
      intro hc; rw [hK, hc] at hK'; simp at hK'
    have harg : (Real.sqrt d * Δ / gbar g0 g1) * (Δ / (12 * gammaK k * g1 * (d : ℝ) ^ 2)) ^ 2 * n =
        4 * Real.sqrt d / pt := by
      rw [hpt, hK]; field_simp
    have hcoef : ((A.card : ℝ) / n) * K * (8 * gbar g0 g1 / Δ) = (A.card : ℝ) * (2 * pt) := by
      rw [hpt]; field_simp; ring
    rw [harg, hcoef]
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    calc (A.card : ℝ) * (pt * (1 - Real.log pt) + pt * Real.log d)
        ≤ (A.card : ℝ) * (2 * pt * Real.log (4 * Real.sqrt d / pt)) :=
          mul_le_mul_of_nonneg_left hfa hA0
      _ = (A.card : ℝ) * (2 * pt) * Real.log (4 * Real.sqrt d / pt) := by ring

end final2

end W56C
end FullyConnectedAreaLaw

open FullyConnectedAreaLaw
open Classical

/-- **Corollary 1** (logarithmic area law). arXiv:2411.02140v3, Corollary 1, SI p. 5 (PDF 16).

Standing model as in Lemma 2. If `n ≥ n₀ := (12γg₁d²/Δ)² · 8ḡ/Δ`, then for every `A ⊆ Λ`
(`B = Λ ∖ A`),
`S_{A,B}(|Ω⟩) ≤ (|A|/n) (12γg₁d²/Δ)² (8ḡ/Δ) log[(d^{1/2}Δ/ḡ) · (Δ/(12γg₁d²))² n]`. -/
theorem solution {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (hn : nZero k d g0 g1 Δ ≤ n) (A : Finset (Fin n)) :
    entEntropy Ω A ≤
      ((A.card : ℝ) / n) * (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (8 * gbar g0 g1 / Δ) *
        Real.log ((Real.sqrt d * Δ / gbar g0 g1) *
          (Δ / (12 * gammaK k * g1 * (d : ℝ) ^ 2)) ^ 2 * n) :=
  W56C.c1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs hn A
