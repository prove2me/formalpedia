-- Prove2me | Definitions.hex_fc.hex_07.Def_SQChunk000
-- name    : SQChunk000
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T18:53:04.195191+00:00
-- url     : https://prove2.me/theorems/fc075aa4-8b50-588d-9159-222a0d8016da
-- title:
--   Square exponent chunk 000 (SQChunk000)
-- statement:
--   Chunk 000 of the modular Lean formalization for the square-exponent matrix problem (target #3599): derivative/list-bound/iteration/network/bitonic-sort units, split at module boundaries. Option A re-post (squareexp-fix README): same Lean bytes as the misregistered Def_SQChunk000 job, submitted under stripped definition_name SQChunk000 so the server registers Definitions.Def_SQChunk000.
-- source:
--   Gate run-15 frontier post; staged+verified handoff on disk (see GATE-LOG Run 15).

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Derivatives -/
/-!
# Partial derivatives at the generic point

Perturb one input by a square-zero variable. Projection to the constant
term is the identity, so every nonzero polynomial maps to a unit. The
perturbation thus extends to rational functions in any characteristic.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type*} [Field F] {σ : Type}

local notation "P" => MvPolynomial σ F
local notation "K" => FractionRing P

private def shiftedX (i j : σ) : DualNumber K := by
  classical
  exact (algebraMap P K (MvPolynomial.X j), if i = j then 1 else 0)

private def shiftPoly (i : σ) : P →ₐ[F] DualNumber K :=
  MvPolynomial.aeval (shiftedX i)

private theorem fst_shiftPoly (i : σ) (p : P) :
    (shiftPoly i p).fst = algebraMap P K p := by
  have h : (TrivSqZeroExt.fstHom F K K).comp (shiftPoly i) = Algebra.algHom F P K := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, shiftPoly, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h p

private theorem shiftPoly_unit (i : σ) (p : nonZeroDivisors P) :
    IsUnit (shiftPoly (F := F) i p) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_shiftPoly]
  exact IsLocalization.map_units K p

private def shift (i : σ) : K →ₐ[F] DualNumber K :=
  IsLocalization.liftAlgHom (shiftPoly_unit i)

private theorem shift_poly (i : σ) (p : P) :
    shift i (algebraMap P K p) = shiftPoly i p :=
  IsLocalization.lift_eq (shiftPoly_unit i) p

private theorem fst_shift (i : σ) (x : K) : (shift i x).fst = x := by
  have h : (TrivSqZeroExt.fstHom F K K).comp (shift i) = AlgHom.id F K := by
    apply IsLocalization.algHom_ext (nonZeroDivisors P)
    apply AlgHom.ext
    intro p
    change (shift i (algebraMap P K p)).fst = algebraMap P K p
    rw [shift_poly, fst_shiftPoly]
  exact DFunLike.congr_fun h x

/-- Formal partial differentiation on the field of rational functions. -/
def partialD (i : σ) : Derivation F K K where
  toLinearMap := ((TrivSqZeroExt.sndHom K K).restrictScalars F).comp (shift i).toLinearMap
  map_one_eq_zero' := by
    change (shift (F := F) i 1).snd = 0
    simp
  leibniz' x y := by
    change (shift i (x * y)).snd = x * (shift i y).snd + y * (shift i x).snd
    rw [map_mul, DualNumber.snd_mul, fst_shift, fst_shift, mul_comm _ y]

@[simp] theorem partialD_X [DecidableEq σ] (i j : σ) :
    partialD (F := F) i (algebraMap P K (MvPolynomial.X j)) = if i = j then 1 else 0 := by
  change (shift i (algebraMap P K (MvPolynomial.X j))).snd = _
  rw [shift_poly, shiftPoly, MvPolynomial.aeval_X]
  by_cases h : i = j <;> simp [shiftedX, h, TrivSqZeroExt.snd]

end OAI.LinearAlgebra.MatrixExponent

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.ListBounds -/
/-!
# Bounds on independent lists

Here `P w t m` means that the `t`-fold tensor power at width `w` admits
an exact realization of size `m`. The three premises only use this family.
-/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

/-- A list contains `2^w` records, each with `2*w` bits. -/
def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w

def Seed (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ w : ℕ in atTop, ∃ m : ℕ,
    P w 1 m ∧ (m : ℝ) ≤ C * listBits w * (w : ℝ) ^ 2

def ManyList (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
    1 ≤ t → t ≤ listBits w → P w t m →
    (t : ℝ) * listBits w * (w : ℝ) ^ σ < 3 * m

def Compression (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ, 1 ≤ t → P w t m →
    (m : ℝ) ≤ (listBits w : ℝ) ^ (21 / 20 : ℝ) →
    ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (listBits w : ℝ) ^ δ ∧
      P w (t * d) m' ∧
      let h : ℝ := Nat.clog 2 (listBits w)
      (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + t * (listBits w : ℝ) * h ^ η)

end OAI.LinearAlgebra.MatrixExponent

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Iteration -/
/-! # Iterating compression at one list width -/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

private theorem clog_bounds {w : ℕ} (hw : 2 ≤ w) :
    w ≤ Nat.clog 2 (listBits w) ∧ Nat.clog 2 (listBits w) ≤ w ^ 2 := by
  have h : 2 * w ≤ 2 ^ w := by
    induction w, hw using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  constructor
  · have hh := Nat.clog_mono_right 2
      (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_left _ (by omega))
    rwa [Nat.clog_pow 2 w (by decide)] at hh
  · apply le_trans (b := w + w) _ (by nlinarith)
    apply Nat.clog_le_of_le_pow
    rw [listBits, pow_add]
    exact Nat.mul_le_mul_right _ h

private theorem large {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ C ≤ (w : ℝ) ∧ 4 ≤ (w : ℝ) ^ b ∧
      (w : ℝ) ^ (3 : ℝ) ≤ (listBits w : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop 3 (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop C,
    ((tendsto_rpow_atTop hb).comp ht).eventually_ge_atTop 4,
    ht.eventually he.eventuallyLE] with w hw hC hb' he'
  refine ⟨hw, hC, hb', ?_⟩
  calc
    (w : ℝ) ^ (3 : ℝ) ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ (3 : ℝ)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = ((2 : ℝ) ^ w) ^ (1 / 40 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_left _ (by omega))

/-- The lower bound lets us absorb the additive term into the contraction at
*each* step. This avoids estimating a geometric sum at the last step. -/
private theorem absorb {w h e m γ σ b : ℝ} (hw : 1 ≤ w)
    (hh : w ≤ h) (hh' : h ≤ w ^ 2) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hlarge : 4 ≤ w ^ b) (hb : 0 < b) (hg : 2 * b ≤ γ) (hs : 2 * b ≤ σ / 2)
    (hlower : e * w ^ σ ≤ 3 * m) :
    m * h ^ (-γ) + e * h ^ (σ / 4) ≤ m * w ^ (-b) := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hleft : m * h ^ (-γ) ≤ m * w ^ (-(2 * b)) :=
    mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hw' hh (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hg))) hm
  have hright : e * h ^ (σ / 4) ≤ 3 * m * w ^ (-(2 * b)) := by
    calc
      _ ≤ e * (w ^ 2) ^ (σ / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hw'.le.trans hh) hh' (by linarith)) he
      _ = (e * w ^ σ) * w ^ (-(σ / 2)) := by
        rw [← Real.rpow_natCast_mul hw'.le, mul_assoc, ← Real.rpow_add hw']
        congr 2
        ring
      _ ≤ 3 * m * w ^ (-(σ / 2)) := mul_le_mul_of_nonneg_right hlower (by positivity)
      _ ≤ 3 * m * w ^ (-(2 * b)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hs))
          (by positivity)
  calc
    _ ≤ 4 * (m * w ^ (-(2 * b))) := by linarith
    _ ≤ w ^ b * (m * w ^ (-(2 * b))) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = m * w ^ (-b) := by
      rw [mul_left_comm, ← Real.rpow_add hw', show b + -(2 * b) = -b by ring]

/-- Fix a number of iterations before choosing the width. The total number
of copies and the size per bit each cost at most an extra exponent of 1/40. -/
theorem incompatible {P : ℕ → ℕ → ℕ → Prop}
    (seed : Seed P) (lower : ManyList P) (compress : Compression P) : False := by
  obtain ⟨C, hseed⟩ := seed
  obtain ⟨σ, hs, hlower⟩ := lower
  obtain ⟨γ, hg, hcompress⟩ := compress (σ / 4) (by positivity)
  let b := min γ (σ / 2) / 2
  have hb : 0 < b := half_pos (lt_min hg (half_pos hs))
  have hbg : 2 * b ≤ γ := by dsimp [b]; linarith [min_le_left γ (σ / 2)]
  have hbs : 2 * b ≤ σ / 2 := by dsimp [b]; linarith [min_le_right γ (σ / 2)]
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / b)
  have hstop : 3 < (J : ℝ) * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let δ := (1 / 40 : ℝ) / J
  have hδ : 0 < δ := div_pos (by norm_num) hJpos
  obtain ⟨w, ⟨hw, hC, hbpow, hcube⟩, ⟨m₀, h₀, hm₀⟩, hl, hc⟩ :=
    ((large hb C).and (hseed.and (hlower.and (hcompress δ hδ)))).exists
  let n := listBits w
  let h : ℝ := Nat.clog 2 n
  have hh : (w : ℝ) ≤ h := by unfold h; exact_mod_cast (clog_bounds hw).1
  have hh' : h ≤ (w : ℝ) ^ 2 := by unfold h; exact_mod_cast (clog_bounds hw).2
  have hw₁ : 1 ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hw₀ : 0 < (w : ℝ) := zero_lt_one.trans_le hw₁
  have hn : 0 < n := by unfold n listBits; positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have copies {j t : ℕ} (hj : j ≤ J) (ht : (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ)) :
      (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    apply ht.trans (Real.rpow_le_rpow_of_exponent_le hn₁ ?_)
    calc
      _ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
      _ = 1 / 40 := by unfold δ; field_simp
  have within {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ)) : t ≤ n := by
    have h : (n : ℝ) ^ (1 / 40 : ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 40 : ℝ) ≤ 1)
    exact_mod_cast ht.trans h
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t m : ℕ, 1 ≤ t ∧ P w t m ∧ (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ) ∧
        (m : ℝ) ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, m₀, le_rfl, h₀, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, sub_zero, one_mul]
      calc
        _ ≤ C * (n : ℝ) * (w : ℝ) ^ 2 := hm₀
        _ ≤ (w : ℝ) * n * (w : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) * (w : ℝ) ^ (3 : ℝ) := by norm_num; ring
    | succ j ih =>
      have hj' : j ≤ J := Nat.le_of_succ_le hj
      obtain ⟨t, m, ht, hp, htj, hmj⟩ := ih hj'
      have ht' := copies hj' htj
      have hl' := hl t m ht (within ht') hp
      have hper : (w : ℝ) ^ (3 - j * b) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hw₁ (sub_le_self _ (by positivity))).trans hcube
      have hsize : (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := hmj
          _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * n * (n : ℝ) ^ (1 / 40 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht' hn₀.le) hper (by positivity) (by positivity)
          _ = (n : ℝ) ^ (21 / 20 : ℝ) := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_one]
      obtain ⟨d, m', hd, hdδ, hp', hm'⟩ := hc t m ht hp hsize
      refine ⟨t * d, m', Nat.mul_pos ht hd, hp', ?_, ?_⟩
      · rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hn₀]
        exact mul_le_mul htj hdδ (by positivity) (by positivity)
      · calc
          _ ≤ (d : ℝ) * ((m : ℝ) * h ^ (-γ) + t * (n : ℝ) * h ^ (σ / 4)) := hm'
          _ ≤ (d : ℝ) * ((m : ℝ) * (w : ℝ) ^ (-b)) :=
            mul_le_mul_of_nonneg_left
              (absorb hw₁ hh hh' (by positivity) (by positivity) hbpow hb hbg hbs hl'.le)
              (by positivity)
          _ ≤ (d : ℝ) * ((t : ℝ) * n * (w : ℝ) ^ (3 - j * b) * (w : ℝ) ^ (-b)) := by gcongr
          _ = ((t * d : ℕ) : ℝ) * n * (w : ℝ) ^ (3 - (j.succ : ℝ) * b) := by
            rw [Nat.cast_mul, Nat.cast_succ, show 3 - ((j : ℝ) + 1) * b =
              (3 - (j : ℝ) * b) + -b by ring, Real.rpow_add hw₀]
            ring
  obtain ⟨t, m, ht, hp, htJ, hmJ⟩ := iterate J le_rfl
  apply (hl t m ht (within (copies le_rfl htJ)) hp).not_ge
  have hfinal : (m : ℝ) ≤ (t : ℝ) * n := by
    apply hmJ.trans
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hw₁ (by linarith))
  have hthree : 3 ≤ (w : ℝ) ^ σ := (by linarith : 3 ≤ (w : ℝ) ^ b).trans
    (Real.rpow_le_rpow_of_exponent_le hw₁ (by linarith))
  calc
    3 * (m : ℝ) = (m : ℝ) * 3 := mul_comm _ _
    _ ≤ (t : ℝ) * n * (w : ℝ) ^ σ := mul_le_mul hfinal hthree (by norm_num) (by positivity)

end OAI.LinearAlgebra.MatrixExponent

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Network -/
/-!
# Trivalent bit networks

A bundle is a binary tree of bit positions. Rewiring only permutes the
positions (with changes of parenthesization). Networks are built by
juxtaposing vertex tables and joining wires, summing over their shared
values. Trace allows internal cycles. Size counts vertices and exterior bits.
-/

namespace OAI.LinearAlgebra.MatrixExponent

inductive Wire
  | bit
  | unit
  | pair (a b : Wire)

abbrev Val : Wire → Type
  | .bit => Bool
  | .unit => Unit
  | .pair a b => Val a × Val b

instance valFintype : (a : Wire) → Fintype (Val a)
  | .bit => inferInstanceAs (Fintype Bool)
  | .unit => inferInstanceAs (Fintype Unit)
  | .pair a b =>
    letI := valFintype a
    letI := valFintype b
    inferInstanceAs (Fintype (Val a × Val b))

instance valDecidableEq : (a : Wire) → DecidableEq (Val a)
  | .bit => inferInstanceAs (DecidableEq Bool)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .pair a b =>
    letI := valDecidableEq a
    letI := valDecidableEq b
    inferInstanceAs (DecidableEq (Val a × Val b))

def wd : Wire → ℕ
  | .bit => 1
  | .unit => 0
  | .pair a b => wd a + wd b

inductive Rewire : (a b : Wire) → (Val a → Val b) → Prop
  | id (a) : Rewire a a (fun x => x)
  | swap (a b) : Rewire (.pair a b) (.pair b a) (fun x => (x.2, x.1))
  | assoc (a b c) : Rewire (.pair (.pair a b) c) (.pair a (.pair b c))
      (fun x => (x.1.1, x.1.2, x.2))
  | assoc' (a b c) : Rewire (.pair a (.pair b c)) (.pair (.pair a b) c)
      (fun x => ((x.1, x.2.1), x.2.2))
  | unit (a) : Rewire (.pair a .unit) a (fun x => x.1)
  | unit' (a) : Rewire a (.pair a .unit) (fun x => (x, ()))
  | comp {a b c f g} : Rewire a b f → Rewire b c g → Rewire a c (fun x => g (f x))
  | par {a b c d f g} : Rewire a b f → Rewire c d g →
      Rewire (.pair a c) (.pair b d) (fun x => (f x.1, g x.2))

/-- The last index counts vertices, excluding exterior wires. -/
inductive Net (F : Type) [Field F] : (a b : Wire) → (Val a → Val b → F) → ℕ → Prop
  | empty : Net F .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → F) (h : wd a + wd b ≤ 3) : Net F a b k 1
  | par {a b c d k l m n} : Net F a b k m → Net F c d l n →
      Net F (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Net F a b k m → Net F b c l n →
      Net F a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Net F (.pair a c) (.pair b c) k m →
      Net F a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Net F b c k m → Rewire a b f →
      Net F a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Net F a b k m → Rewire c b f →
      Net F a c (fun x y => k x (f y)) m

abbrev word : ℕ → Wire
  | 0 => .unit
  | n + 1 => .pair .bit (word n)

abbrev tree : ℕ → Wire → Wire
  | 0, a => a
  | w + 1, a => .pair (tree w a) (tree w a)

def flatten {a : Wire} : (w : ℕ) → Val (tree w a) → List (Val a)
  | 0, x => [x]
  | w + 1, x => flatten w x.1 ++ flatten w x.2

abbrev lists (w : ℕ) : ℕ → Wire
  | 0 => .unit
  | t + 1 => .pair (tree w (word (2 * w))) (lists w t)

def distinctPower (F : Type) [Field F] (w : ℕ) : (t : ℕ) → Val (lists w t) → F
  | 0, _ => 1
  | t + 1, x => (if (flatten w x.1).Nodup then 1 else 0) * distinctPower F w t x.2

def Realizes (F : Type) [Field F] (w t m : ℕ) : Prop :=
  ∃ v, Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v ∧ m = v + t * listBits w

end OAI.LinearAlgebra.MatrixExponent

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.BitonicSort -/
/-! # Batcher's bitonic sorting network on balanced arrays -/

namespace OAI.LinearAlgebra.MatrixExponent

def reverseTree {a : Wire} : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x => (reverseTree w x.2, reverseTree w x.1)

theorem flatten_reverseTree {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    flatten w (reverseTree w x) = (flatten w x).reverse := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [reverseTree, flatten, List.reverse_append, ih]

variable {a : Wire} [LinearOrder (Val a)]

/-- Compare opposite entries, putting the smaller one in the left subtree. -/
def splitTree : (w : ℕ) → Val (tree (w + 1) a) → Val (tree (w + 1) a)
  | 0, x => (min x.1 x.2, max x.1 x.2)
  | w + 1, x =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    ((p.1, q.1), (p.2, q.2))

def mergeTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    let p := splitTree w x
    (mergeTree w p.1, mergeTree w p.2)

def sortTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    mergeTree (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))

private theorem perm_swap_middle {α : Type} (l₁ l₂ l₃ l₄ : List α) :
    ((l₁ ++ l₂) ++ (l₃ ++ l₄)).Perm ((l₁ ++ l₃) ++ (l₂ ++ l₄)) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm_assoc l₂ l₃ l₄).append_left l₁

theorem splitTree_perm (w : ℕ) (x : Val (tree (w + 1) a)) :
    (flatten (w + 1) (splitTree w x)).Perm (flatten (w + 1) x) := by
  induction w with
  | zero =>
    change [min x.1 x.2, max x.1 x.2].Perm [x.1, x.2]
    rcases le_total x.1 x.2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact List.Perm.swap ..
  | succ w ih =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    exact (perm_swap_middle (flatten w p.1) (flatten w q.1)
      (flatten w p.2) (flatten w q.2)).trans
      (((ih (x.1.1, x.2.1)).append (ih (x.1.2, x.2.2))).trans
        (perm_swap_middle (flatten w x.1.1) (flatten w x.2.1)
          (flatten w x.1.2) (flatten w x.2.2)))

theorem mergeTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (mergeTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    exact ((ih (splitTree w x).1).append (ih (splitTree w x).2)).trans (splitTree_perm w x)

theorem sortTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    apply (mergeTree_perm (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))).trans
    simp only [flatten, flatten_reverseTree]
    exact (ih x.1).append ((List.reverse_perm _).trans (ih x.2))

end OAI.LinearAlgebra.MatrixExponent

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.BitonicMerge -/
/-!
# Bitonic merge

Bitonicity is expressed by forbidding four ordered positions alternating
between the two classes `x ≤ b` and `b < x`, for every threshold `b`.
Opposite-position comparisons separate the two halves and preserve
bitonicity within each half.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {a : Wire}

private def read : (w : ℕ) → Val (tree w a) → ℕ → Val a
  | 0, x, _ => x
  | w + 1, x, i =>
    if i < 2 ^ w then read w x.1 i else read w x.2 (i - 2 ^ w)

private theorem read_left (w : ℕ) (x : Val (tree (w + 1) a)) {i : ℕ} (h : i < 2 ^ w) :
    read (w + 1) x i = read w x.1 i := by
  simp [read, h]

private theorem read_right (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read (w + 1) x (2 ^ w + i) = read w x.2 i := by
  simp [read]

private theorem mem_flatten (w : ℕ) (x : Val (tree w a)) (y : Val a) :
    y ∈ flatten w x ↔ ∃ i < 2 ^ w, read w x i = y := by
  induction w with
  | zero => simp [read, flatten, eq_comm]
  | succ w ih =>
    rw [flatten, List.mem_append, ih, ih, pow_succ]
    constructor
    · rintro (⟨i, hi, hy⟩ | ⟨i, hi, hy⟩)
      · exact ⟨i, by omega, (read_left w x hi).trans hy⟩
      · exact ⟨2 ^ w + i, by omega, (read_right w x i).trans hy⟩
    · rintro ⟨i, hi, hy⟩
      rw [read] at hy
      split at hy
      · exact .inl ⟨i, by omega, hy⟩
      · exact .inr ⟨i - 2 ^ w, by omega, hy⟩

private theorem read_pairwise (w : ℕ) (x : Val (tree w a)) {R : Val a → Val a → Prop}
    (h : (flatten w x).Pairwise R) {i j : ℕ} (hij : i < j) (hj : j < 2 ^ w) :
    R (read w x i) (read w x j) := by
  induction w generalizing i j with
  | zero => simp at hj; omega
  | succ w ih =>
    rw [flatten, List.pairwise_append] at h
    rw [pow_succ] at hj
    rw [read, read]
    split <;> split
    · exact ih _ h.1 hij (by omega)
    · exact h.2.2 _ ((mem_flatten ..).2 ⟨i, by omega, rfl⟩)
        _ ((mem_flatten ..).2 ⟨j - 2 ^ w, by omega, rfl⟩)
    · omega
    · exact ih _ h.2.1 (by omega) (by omega)

variable [LinearOrder (Val a)]

private theorem read_split (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read w (splitTree w x).1 i = min (read w x.1 i) (read w x.2 i) ∧
    read w (splitTree w x).2 i = max (read w x.1 i) (read w x.2 i) := by
  induction w generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ w ih =>
    by_cases h : i < 2 ^ w
    · simpa [read, h, splitTree] using ih (x.1.1, x.2.1) i
    · simpa [read, h, splitTree] using ih (x.1.2, x.2.2) (i - 2 ^ w)

private def NoAlt (u v s t : Prop) : Prop :=
  (u → s → v ∨ t) ∧ (v → t → u ∨ s)

private def Bitonic (w : ℕ) (x : Val (tree w a)) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l < 2 ^ w → ∀ b : Val a,
    NoAlt (read w x i ≤ b) (read w x j ≤ b) (read w x k ≤ b) (read w x l ≤ b)

/-- Test the cut at four positions and their four opposites. Six inherited
constraints suffice for the minima (or) and the maxima (and). -/
private theorem split_cuts {p q r s t u v z : Prop}
    (h₁ : NoAlt p q r s) (h₂ : NoAlt p q r z)
    (h₃ : NoAlt s t u v) (h₄ : NoAlt t u v z)
    (h₅ : NoAlt p q v z) (h₆ : NoAlt r s t u) :
    NoAlt (p ∨ t) (q ∨ u) (r ∨ v) (s ∨ z) ∧
    NoAlt (p ∧ t) (q ∧ u) (r ∧ v) (s ∧ z) := by
  unfold NoAlt at *
  grind

private theorem bitonic_split (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x) :
    Bitonic w (splitTree w x).1 ∧ Bitonic w (splitTree w x).2 := by
  have both (i j k l : ℕ) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < 2 ^ w)
      (b : Val a) :
      let cut := fun y => NoAlt (read w y i ≤ b) (read w y j ≤ b)
        (read w y k ≤ b) (read w y l ≤ b)
      cut (splitTree w x).1 ∧ cut (splitTree w x).2 := by
    have hi : i < 2 ^ w := by omega
    have hj : j < 2 ^ w := by omega
    have hk : k < 2 ^ w := by omega
    have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
    have H := split_cuts
      (hx i j k l h₁ h₂ h₃ (by omega) b)
      (hx i j k (2 ^ w + l) h₁ h₂ (by omega) (by omega) b)
      (hx l (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (by omega) (by omega) (by omega) (by omega) b)
      (hx (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (2 ^ w + l) (by omega) (by omega) (by omega) (by omega) b)
      (hx i j (2 ^ w + k) (2 ^ w + l) h₁ (by omega) (by omega) (by omega) b)
      (hx k l (2 ^ w + i) (2 ^ w + j) h₃ (by omega) (by omega) (by omega) b)
    simpa only [read_split, min_le_iff, max_le_iff, read_left w x hi, read_left w x hj,
      read_left w x hk, read_left w x h₄, read_right] using H
  exact ⟨fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).1,
    fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).2⟩

private theorem split_le (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x)
    (u : Val a) (hu : u ∈ flatten w (splitTree w x).1)
    (v : Val a) (hv : v ∈ flatten w (splitTree w x).2) : u ≤ v := by
  obtain ⟨i, hi, rfl⟩ := (mem_flatten ..).1 hu
  obtain ⟨j, hj, rfl⟩ := (mem_flatten ..).1 hv
  rw [(read_split ..).1, (read_split ..).2, min_le_iff]
  have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := hx i j (2 ^ w + i) (2 ^ w + j) hij (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.2 (le_max_left ..) (le_max_right ..)
  · exact Or.inl (le_max_left ..)
  · have h := hx j i (2 ^ w + j) (2 ^ w + i) hji (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.1 (le_max_left ..) (le_max_right ..)

private theorem bitonic_of_pairwise (w : ℕ) (x : Val (tree (w + 1) a))
    (hl : (flatten w x.1).Pairwise (· ≤ ·)) (hr : (flatten w x.2).Pairwise (· ≥ ·)) :
    Bitonic (w + 1) x := by
  intro i j k l h₁ h₂ h₃ h₄ b
  rw [pow_succ] at h₄
  have prevOrNext (p q r : ℕ) (hp : p < q) (hq : q < r) (hr' : r < 2 ^ w * 2)
      (hb : read (w + 1) x q ≤ b) : read (w + 1) x p ≤ b ∨ read (w + 1) x r ≤ b := by
    by_cases hq' : q < 2 ^ w
    · left
      rw [read_left w x hq'] at hb
      rw [read_left w x (by omega : p < 2 ^ w)]
      exact (read_pairwise w x.1 hl hp hq').trans hb
    · right
      rw [read, if_neg hq'] at hb
      rw [read, if_neg (by omega : ¬ r < 2 ^ w)]
      exact (read_pairwise w x.2 hr (by omega : q - 2 ^ w < r - 2 ^ w) (by omega)).trans hb
  exact ⟨fun _ hk => prevOrNext j k l h₂ h₃ h₄ hk,
    fun hj _ => prevOrNext i j k h₁ h₂ (by omega) hj⟩

private theorem mergeTree_sorted (w : ℕ) (x : Val (tree w a)) (hx : Bitonic w x) :
    (flatten w (mergeTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [mergeTree, flatten, List.pairwise_append]
    obtain ⟨hl, hr⟩ := bitonic_split w x hx
    refine ⟨ih _ hl, ih _ hr, fun u hu v hv => ?_⟩
    exact split_le w x hx u ((mergeTree_perm ..).mem_iff.mp hu)
      v ((mergeTree_perm ..).mem_iff.mp hv)

theorem sortTree_sorted (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [sortTree]
    apply mergeTree_sorted
    apply bitonic_of_pairwise
    · exact ih _
    · rw [flatten_reverseTree, List.pairwise_reverse]
      exact ih _

end OAI.LinearAlgebra.MatrixExponent


