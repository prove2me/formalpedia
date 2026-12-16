-- Prove2me | Definitions.hex_63.hex_43.Def_Chemotaxis_Wiener_WeightedL1Algebra
-- name    : Chemotaxis_Wiener_WeightedL1Algebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:11.911429+00:00
-- url     : https://prove2.me/theorems/63436106-d7c3-57a3-be41-0b1133d0581f
-- title:
--   The complex weighted Wiener algebra
-- statement:
--   For $r\in\mathbb N$, the algebra consists of complex sequences indexed by $\mathbb Z$ with finite weighted norm
--   $$
--   \|a\|_r=\sum_{n\in\mathbb Z}(1+|n|)^r|a_n|.
--   $$
--   Elements are determined by their coefficients. Addition, subtraction, negation and scalar multiplication are componentwise, with natural and integer scalars acting through $\mathbb C$. The zero sequence belongs to the space, the norm vanishes exactly at zero, and it satisfies the triangle inequality and $\|ca\|_r=|c|\|a\|_r$. Every member is also absolutely summable without the weight. Multiplication is bilateral convolution, $(a*b)_n=\sum_{m\in\mathbb Z}a_m b_{n-m}$, and the unit is the sequence supported at zero with coefficient one there. Convolution is commutative and associative, distributes over addition, and satisfies
--   $$
--   \|a*b\|_r\le\|a\|_r\|b\|_r.
--   $$
--
--   These operations make the weighted sequence space a complex normed vector space and a unital commutative normed ring, with multiplication controlled by the weighted norm.
-- source:
--   Chemotaxis/Wiener/WeightedL1Algebra.lean, lines 34-282, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_60.hex_37.Def_Chemotaxis_Wiener_WeightedL1RingLaws
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
namespace Chemotaxis.Wiener
/-- The bundled weighted Wiener algebra `A^r`: sequences in `MemW r`. -/
structure WA (r : ℕ) where
  /-- The underlying sequence. -/
  toFun : ℤ → ℂ
  /-- Membership witness: the weighted ℓ¹ summability. -/
  mem : MemW r toFun
end Chemotaxis.Wiener
end

section
open scoped BigOperators
namespace Chemotaxis.Wiener
namespace WA
variable {r : ℕ}
@[ext]
theorem ext {a b : WA r} (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; cases h; rfl
/-- The zero sequence is in `A^r`. -/
theorem memW_zero (r : ℕ) : MemW r (0 : ℤ → ℂ) := by
  have : (fun n => wWeight r n * ‖(0 : ℤ → ℂ) n‖) = fun _ => (0 : ℝ) := by
    funext n; simp
  rw [MemW, this]; exact summable_zero
/-- Sums stay in `A^r` (termwise triangle inequality + `Summable.add`). -/
theorem memW_add {r : ℕ} {a b : ℤ → ℂ} (ha : MemW r a) (hb : MemW r b) :
    MemW r (a + b) := by
  rw [MemW]
  refine Summable.of_nonneg_of_le (fun n => weightedNorm_nonneg r (a + b) n) ?_
    (ha.add hb)
  intro n
  have ht : ‖(a + b) n‖ ≤ ‖a n‖ + ‖b n‖ := by
    simpa [Pi.add_apply] using norm_add_le (a n) (b n)
  calc wWeight r n * ‖(a + b) n‖
      ≤ wWeight r n * (‖a n‖ + ‖b n‖) :=
        mul_le_mul_of_nonneg_left ht (wWeight_nonneg r n)
    _ = wWeight r n * ‖a n‖ + wWeight r n * ‖b n‖ := by ring
/-- Negation stays in `A^r`. -/
theorem memW_neg {r : ℕ} {a : ℤ → ℂ} (ha : MemW r a) : MemW r (-a) := by
  have : (fun n => wWeight r n * ‖(-a) n‖) = fun n => wWeight r n * ‖a n‖ := by
    funext n; simp [Pi.neg_apply]
  rw [MemW, this]; exact ha
/-- Scalar multiples stay in `A^r` (`Summable.mul_left`). -/
theorem memW_smul {r : ℕ} (c : ℂ) {a : ℤ → ℂ} (ha : MemW r a) : MemW r (c • a) := by
  have : (fun n => wWeight r n * ‖(c • a) n‖)
      = fun n => ‖c‖ * (wWeight r n * ‖a n‖) := by
    funext n; rw [Pi.smul_apply, norm_smul]; ring
  rw [MemW, this]; exact ha.mul_left ‖c‖
/-- The weighted norm of `0` is `0`. -/
theorem wNorm_zero (r : ℕ) : wNorm r (0 : ℤ → ℂ) = 0 := by
  have : (fun n => wWeight r n * ‖(0 : ℤ → ℂ) n‖) = fun _ => (0 : ℝ) := by
    funext n; simp
  rw [wNorm, this]; exact tsum_zero
/-- `wNorm r a = 0 ↔ a = 0` (a tsum of nonnegative terms vanishes iff each does). -/
theorem wNorm_eq_zero {r : ℕ} {a : ℤ → ℂ} (ha : MemW r a) : wNorm r a = 0 ↔ a = 0 := by
  have hw : ∀ n, (0 : ℝ) < wWeight r n := by
    intro n
    have h1 : (0 : ℝ) < 1 + |(n : ℝ)| :=
      lt_of_lt_of_le one_pos (le_add_of_nonneg_right (abs_nonneg _))
    simpa [wWeight] using pow_pos h1 r
  constructor
  · intro h
    funext n
    by_contra hne
    have hpos : (0 : ℝ) < wWeight r n * ‖a n‖ := by
      have : (0 : ℝ) < ‖a n‖ := by
        have := norm_nonneg (a n)
        rcases lt_or_eq_of_le this with hlt | heq
        · exact hlt
        · exact absurd (by simpa using heq.symm) (by simpa [Pi.zero_apply] using hne)
      exact mul_pos (hw n) this
    have hposT : (0 : ℝ) < wNorm r a := by
      rw [wNorm]; exact ha.tsum_pos (fun m => weightedNorm_nonneg r a m) n hpos
    exact absurd h (ne_of_gt hposT)
  · intro h; rw [h]; exact wNorm_zero r
/-- Triangle inequality for `wNorm` (termwise `norm_add_le`, then `tsum_add`). -/
theorem wNorm_add_le {r : ℕ} {a b : ℤ → ℂ} (ha : MemW r a) (hb : MemW r b) :
    wNorm r (a + b) ≤ wNorm r a + wNorm r b := by
  rw [wNorm, wNorm, wNorm, ← Summable.tsum_add ha hb]
  refine Summable.tsum_mono (memW_add ha hb) (ha.add hb) ?_
  intro n
  have ht : ‖(a + b) n‖ ≤ ‖a n‖ + ‖b n‖ := by
    simpa [Pi.add_apply] using norm_add_le (a n) (b n)
  calc wWeight r n * ‖(a + b) n‖
      ≤ wWeight r n * (‖a n‖ + ‖b n‖) :=
        mul_le_mul_of_nonneg_left ht (wWeight_nonneg r n)
    _ = wWeight r n * ‖a n‖ + wWeight r n * ‖b n‖ := by ring
/-- `wNorm` is absolutely homogeneous (`tsum_mul_left`). -/
theorem wNorm_smul {r : ℕ} (c : ℂ) {a : ℤ → ℂ} : wNorm r (c • a) = ‖c‖ * wNorm r a := by
  rw [wNorm, wNorm, ← tsum_mul_left]
  refine tsum_congr ?_
  intro n
  rw [Pi.smul_apply, norm_smul]; ring
/-- Componentwise addition. -/
instance : Add (WA r) := ⟨fun a b => ⟨a.toFun + b.toFun, memW_add a.mem b.mem⟩⟩
/-- The zero element. -/
instance : Zero (WA r) := ⟨⟨0, memW_zero r⟩⟩
/-- Componentwise negation. -/
instance : Neg (WA r) := ⟨fun a => ⟨-a.toFun, memW_neg a.mem⟩⟩
/-- Componentwise subtraction. -/
instance : Sub (WA r) := ⟨fun a b => ⟨a.toFun - b.toFun, by
  have : a.toFun - b.toFun = a.toFun + -b.toFun := by ring
  rw [this]; exact memW_add a.mem (memW_neg b.mem)⟩⟩
/-- Scalar multiplication by `ℂ`. -/
instance : SMul ℂ (WA r) := ⟨fun c a => ⟨c • a.toFun, memW_smul c a.mem⟩⟩
/-- Scalar multiplication by `ℕ` (for the `AddCommGroup` `nsmul` field). -/
instance : SMul ℕ (WA r) := ⟨fun k a => ⟨(k : ℂ) • a.toFun, memW_smul (k : ℂ) a.mem⟩⟩
/-- Scalar multiplication by `ℤ` (for the `AddCommGroup` `zsmul` field). -/
instance : SMul ℤ (WA r) := ⟨fun k a => ⟨(k : ℂ) • a.toFun, memW_smul (k : ℂ) a.mem⟩⟩
@[simp] theorem add_toFun (a b : WA r) : (a + b).toFun = a.toFun + b.toFun := rfl
@[simp] theorem zero_toFun : (0 : WA r).toFun = 0 := rfl
@[simp] theorem neg_toFun (a : WA r) : (-a).toFun = -a.toFun := rfl
@[simp] theorem sub_toFun (a b : WA r) : (a - b).toFun = a.toFun - b.toFun := rfl
@[simp] theorem smul_toFun (c : ℂ) (a : WA r) : (c • a).toFun = c • a.toFun := rfl
@[simp] theorem nsmul_toFun (k : ℕ) (a : WA r) :
    (k • a).toFun = (k : ℂ) • a.toFun := rfl
@[simp] theorem zsmul_toFun (k : ℤ) (a : WA r) :
    (k • a).toFun = (k : ℂ) • a.toFun := rfl
instance : AddCommGroup (WA r) where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  add_comm a b := by ext; simp [add_comm]
  neg_add_cancel a := by ext; simp
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext n; simp
  nsmul_succ k a := by
    ext n; simp only [nsmul_toFun, add_toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext n; simp
  zsmul_succ' k a := by
    ext n
    simp only [zsmul_toFun, add_toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  zsmul_neg' k a := by
    ext n
    simp only [zsmul_toFun, neg_toFun, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
instance : Module ℂ (WA r) where
  one_smul a := by ext; simp
  mul_smul x y a := by ext n; simp only [smul_toFun, Pi.smul_apply, smul_eq_mul]; ring
  smul_zero c := by ext; simp
  smul_add c a b := by
    ext n; simp only [smul_toFun, add_toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  add_smul x y a := by
    ext n; simp only [smul_toFun, add_toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  zero_smul a := by ext; simp
/-- The Wiener norm on the bundled type. -/
noncomputable instance : Norm (WA r) := ⟨fun a => wNorm r a.toFun⟩
@[simp] theorem norm_def (a : WA r) : ‖a‖ = wNorm r a.toFun := rfl
/-- The `NormedSpace.Core` for `WA r`: nonnegativity, homogeneity, triangle, and
`‖·‖ = 0 ↔ · = 0`.  This packages the `NormedAddCommGroup` and `NormedSpace`. -/
theorem normCore : NormedSpace.Core ℂ (WA r) where
  norm_nonneg a := wNorm_nonneg r a.toFun
  norm_smul c a := by
    change wNorm r ((c • a).toFun) = ‖c‖ * wNorm r a.toFun
    rw [smul_toFun, wNorm_smul]
  norm_triangle a b := by
    change wNorm r ((a + b).toFun) ≤ wNorm r a.toFun + wNorm r b.toFun
    rw [add_toFun]; exact wNorm_add_le a.mem b.mem
  norm_eq_zero_iff a := by
    change wNorm r a.toFun = 0 ↔ a = 0
    rw [wNorm_eq_zero a.mem]
    exact ⟨fun h => WA.ext (by simpa using h),
      fun h => by simpa using congrArg WA.toFun h⟩
/-- `WA r` is a normed additive commutative group (norm = `wNorm`). -/
noncomputable instance : NormedAddCommGroup (WA r) := NormedAddCommGroup.ofCore normCore
/-- `WA r` is a normed `ℂ`-vector space. -/
noncomputable instance : NormedSpace ℂ (WA r) := NormedSpace.ofCore normCore
/-- `wConv` distributes over `+` on the right.  New helper (`Summable.tsum_add`). -/
theorem wConv_add {a b c : ℤ → ℂ} (ha : MemW r a) (hb : MemW r b) (hc : MemW r c) :
    wConv a (b + c) = wConv a b + wConv a c := by
  funext n
  change (∑' m, a m * (b + c) (n - m))
    = (∑' m, a m * b (n - m)) + ∑' m, a m * c (n - m)
  have hsb : Summable (fun m => a m * b (n - m)) := summable_conv_term ha hb n
  have hsc : Summable (fun m => a m * c (n - m)) := summable_conv_term ha hc n
  rw [← Summable.tsum_add hsb hsc]
  refine tsum_congr ?_
  intro m
  rw [Pi.add_apply]; ring
/-- Convolution multiplication on `WA r`. -/
noncomputable instance : Mul (WA r) :=
  ⟨fun a b => ⟨wConv a.toFun b.toFun, memW_conv a.mem b.mem⟩⟩
/-- The convolution unit `wOne`. -/
instance : One (WA r) := ⟨⟨wOne, memW_wOne r⟩⟩
@[simp] theorem mul_toFun (a b : WA r) : (a * b).toFun = wConv a.toFun b.toFun := rfl
@[simp] theorem one_toFun : (1 : WA r).toFun = wOne := rfl
/-- Cast a `MemW r` witness down to `MemW 0` (since `0 ≤ r`), to apply the
`MemW 0` ring laws. -/
theorem mem0 (a : WA r) : MemW 0 a.toFun := memW_mono (Nat.zero_le r) a.mem
noncomputable instance : CommRing (WA r) where
  mul_comm a b := WA.ext (by simp only [mul_toFun]; exact wConv_comm (mem0 a) (mem0 b))
  mul_assoc a b c :=
    WA.ext (by simp only [mul_toFun]; exact wConv_assoc (mem0 a) (mem0 b) (mem0 c))
  one_mul a := WA.ext (by simp only [mul_toFun, one_toFun]; exact wConv_wOne_left)
  mul_one a := WA.ext (by simp only [mul_toFun, one_toFun]; exact wConv_wOne_right)
  left_distrib a b c :=
    WA.ext (by simp only [mul_toFun, add_toFun]; exact wConv_add a.mem b.mem c.mem)
  right_distrib a b c := WA.ext (by
    simp only [mul_toFun, add_toFun]
    rw [wConv_comm (memW_add (mem0 a) (mem0 b)) (mem0 c),
      wConv_add (mem0 c) (mem0 a) (mem0 b),
      wConv_comm (mem0 c) (mem0 a), wConv_comm (mem0 c) (mem0 b)])
  zero_mul a := WA.ext (by
    simp only [mul_toFun, zero_toFun]
    funext n; simp [wConv])
  mul_zero a := WA.ext (by
    simp only [mul_toFun, zero_toFun]
    funext n; simp [wConv])
/-- The submultiplicative norm bound on `WA r`: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le_wa (a b : WA r) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  change wNorm r (wConv a.toFun b.toFun) ≤ wNorm r a.toFun * wNorm r b.toFun
  exact wNorm_conv_le r a.mem b.mem
/-- `WA r` is a normed ring (convolution, submultiplicative `wNorm`). -/
noncomputable instance : NormedRing (WA r) where
  dist_eq a b := by rw [dist_eq_norm]; rw [show -a + b = b - a by ring, norm_sub_rev]
  norm_mul_le := norm_mul_le_wa
/-- `WA r` is a normed commutative ring — the gateway to `NormedSpace.exp`. -/
noncomputable instance : NormedCommRing (WA r) where
  mul_comm := mul_comm
end WA
end Chemotaxis.Wiener
end


