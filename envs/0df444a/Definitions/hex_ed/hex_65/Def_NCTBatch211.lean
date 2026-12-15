-- Prove2me | Definitions.hex_ed.hex_65.Def_NCTBatch211
-- name    : NCTBatch211
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:47:30.312057+00:00
-- url     : https://prove2.me/theorems/ed65d117-19d3-516e-84f0-80715df0da21
-- title:
--   Ordered products and the two linear combinations
-- statement:
--   Global outcome factors organize products of measurements in a fixed order. Linearity in the two designated combinations allows the factors to be evaluated at the corresponding point queries.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/Linear.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.Products, MIPRE.Background.QLD.PauliBooleanPrograms, MIPRE.Background.QLD.PauliQuestionPrograms, MIPRE.Background.QLD.PauliFullAnswerCorrect.

import Definitions.hex_78.hex_5d.Def_NCTBatch201
import Definitions.hex_eb.hex_18.Def_NCTBatch101
import Definitions.hex_d5.hex_0a.Def_NCTBatch205
import Definitions.hex_d3.hex_28.Def_NCTBatch196
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_fc.hex_fb.Def_NCTBatch037

/- MIPRE.Background.QLD.Products -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Ordered products with global outcome multipliers (`lem:qld-global-products`)

The global measurement of `lem:qld-global-pvm` is consistent, on average over a uniform padded
point `u = (x, z, α, β, w)`, with the *sandwich combination*
`P_u(c) = ∑_{αa + βb = c} Z_b X_a Z_b` of Bob's expanded point measurements. Stage 4b needs the
same statement for the two *ordered products* `∑_{αa + βb = c} Z_b X_a` and
`∑_{αa + βb = c} X_a Z_b`, in the state-distance form: with `v_g = (G_g ⊗ 1) Φ`,
`∑_g E_u ‖v_g - (1 ⊗ B_u(g(u))) v_g‖² ≤ 2δ + 2κ`, where `δ` is the consistency error and `κ` the
average commutator weight `E_{x,z} ∑_{a,b} ‖(1 ⊗ [X_a, Z_b]) Φ‖²` of Bob's two measurements.

## The argument

Two steps. `(1 ⊗ (1 - P)) v_g` is controlled by the consistency itself, because `0 ≤ P ≤ 1` gives
`(1 - P)² ≤ 1 - P` and so `∑_g E ‖(G_g ⊗ (1 - P_u(g(u)))) Φ‖² ≤ ∑_g E ⟨G_g ⊗ (1 - P_u(g(u)))⟩ ≤ δ`.
`(1 ⊗ (P - B)) v_g` is controlled by the commutators: grouping the outcomes by their value
`c = g(u)` and dropping the projector `∑_{g(u) = c} G_g ≤ 1` leaves
`∑_c ‖(1 ⊗ (P_u(c) - B_u(c))) Φ‖²`,
a fibre-summed family of the deviations `sand - ord`; these sum to zero over `(a, b)`, so Parseval
over `F_q` (`BipartiteModel.sum_avg_stateSqNorm_fibre_eq`) turns the average over `(α, β)` of the
fibre sums into `(1 - 1/q) ∑_{a,b} ‖(1 ⊗ (sand - ord)(a, b)) Φ‖²` with no loss of a factor `q`, and
each deviation is a contraction of a commutator: `Z X Z - Z X = Z [X, Z]` and
`Z X Z - X Z = -(1 - Z) [X, Z]`.

Everything here is stated for abstract projective families `X x`, `Z z` of the second player,
with the consistency and the commutator weight as hypotheses; `lem:qld-global-pvm` and
`lem:qld-combined-points` supply them for the padded strategy.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The state is that of a
bipartite model `K` (the model in which the low individual degree test is applied, `padModel`,
or any other), the global measurement `G` is a projective POVM in the first player's algebra, and
the two families `X x`, `Z z` are projective measurements in the second player's. A Kronecker
product `G_g ⊗ D` is `K.πA (G.op g) * K.πB D`, its state norm is `K.snorm`, and the second
player's squared norm `‖(1 ⊗ D) Φ‖²` is `K.swap.stateSqNorm D`. The ordered products, the
commutator and the combinations are defined in any ring. The step `(1 - P)² ≤ 1 - P` is taken on
the represented operators, where the functional calculus lives (`mul_self_le_self_of_le_one`),
and Parseval is the model's (`BipartiteModel.sum_avg_stateSqNorm_fibre_eq` in `K.swap`).
-/

noncomputable section

namespace MIPRE

open Finset

section Generic

/-- An element of a projective measurement is at most one, in a star-ordered ring. -/
theorem IsPVMIn.le_one {R Λ : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    [Fintype Λ] {P : Λ → R} (h : IsPVMIn P) (a : Λ) : P a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => h.nonneg b) (Finset.mem_univ a)

/-- The complement of a projection is a contraction, in a star-ordered ring. -/
theorem one_sub_proj_conjTranspose_mul_self_le_one {R : Type*} [Ring R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] {P : R} (hsa : star P = P) (hidem : P * P = P) :
    star (1 - P) * (1 - P) ≤ 1 := by
  have hsa' : star (1 - P) = 1 - P := by rw [star_sub, star_one, hsa]
  have hidem' : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hidem]
    abel
  rw [hsa', hidem']
  exact sub_le_self 1 (posSemidef_of_proj hsa hidem)

/-- `‖T + T'‖² ≤ 2 ‖T‖² + 2 ‖T'‖²` in the state norm of a state model. -/
theorem snorm_sq_add_le {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (M : StateModel 𝒞)
    (T T' : 𝒞) : M.snorm (T + T') ^ 2 ≤ 2 * M.snorm T ^ 2 + 2 * M.snorm T' ^ 2 := by
  have h := M.snorm_add_le T T'
  have h0 := M.snorm_nonneg (T + T')
  nlinarith [sq_nonneg (M.snorm T - M.snorm T')]

end Generic

section Born

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **`Q² ≤ Q` for `0 ≤ Q ≤ 1`, read through a Born probability**: against a nonnegative element
of the first player, `⟨S ⊗ Q²⟩ ≤ ⟨S ⊗ Q⟩`. The inequality `Q² ≤ Q` is taken on the represented
operator (`Op.mul_self_le_self`), where the functional calculus lives; the second player's
algebra need not have one. -/
theorem mul_self_le_self_of_le_one (M : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜} (hS : 0 ≤ S) {Q : ℬ}
    (h0 : 0 ≤ Q) (h1 : Q ≤ 1) : M.bornProb S (Q * Q) ≤ M.bornProb S Q := by
  have hD : 0 ≤ M.π (M.πB (Q - Q * Q)) := by
    simp only [map_sub, map_mul]
    exact sub_nonneg.2 (Op.mul_self_le_self (M.π_πB_nonneg h0) (M.swap.π_πA_le_one h1))
  have h : 0 ≤ M.bornProb S (Q - Q * Q) := by
    refine M.qform_nonneg ?_
    rw [map_mul]
    exact ((M.commute S (Q - Q * Q)).map M.π).mul_nonneg (M.π_πA_nonneg hS) hD
  rw [M.bornProb_sub_right] at h
  linarith

/-- The Born probability is monotone in the first player's operator when the second player's is
nonnegative. -/
theorem bornProb_mono_left (M : BipartiteModel 𝒞 𝒜 ℬ) {X X' : 𝒜} (h : X ≤ X') {Y : ℬ}
    (hY : 0 ≤ Y) : M.bornProb X Y ≤ M.bornProb X' Y := by
  rw [← M.bornProb_swap X Y, ← M.bornProb_swap X' Y]
  exact bornProb_mono_right M.swap hY h

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- `⟨ψ| 1 ⊗ D⋆ D |ψ⟩ = ‖(1 ⊗ D) ψ‖²`: the second player's squared state norm. -/
theorem bornProb_one_eq_normSq_stateVecB (M : BipartiteModel 𝒞 𝒜 ℬ) (D : ℬ) :
    M.bornProb 1 (star D * D) = M.swap.stateSqNorm D := by
  rw [M.swap.stateSqNorm_eq_bornProb_one D, M.bornProb_swap]

/-- The deviation of a projective outcome family from a family of the second player, grouped by
a value map: the first player's projection `∑_{f g = c} G_g ≤ 1` is dropped. -/
theorem sum_snorm_sq_aOp_mul_bOp_le (M : BipartiteModel 𝒞 𝒜 ℬ) {Λ C : Type*} [Fintype Λ]
    [Fintype C] [DecidableEq C] {G : Λ → 𝒜} (hG : IsPVMIn G) (f : Λ → C) (D : C → ℬ) :
    ∑ g, M.snorm (M.πA (G g) * M.πB (D (f g))) ^ 2 ≤ ∑ c, M.swap.stateSqNorm (D c) := by
  classical
  have hterm : ∀ g, M.snorm (M.πA (G g) * M.πB (D (f g))) ^ 2
      = M.bornProb (G g) (star (D (f g)) * D (f g)) := fun g =>
    M.snorm_sq_πA_mul_πB (hG.isStarProjection g) _
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise univ f]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2], ← M.bornProb_sum_left,
    ← bornProb_one_eq_normSq_stateVecB]
  refine bornProb_mono_left M ?_ (star_mul_self_nonneg _)
  rw [← hG.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun g _ _ => hG.nonneg g

end Born

end MIPRE

namespace MIPRE.QLD

open Finset MIPRE MIPRE.LIDT

/-! ## The two ordered products and the commutator -/

section Ord

variable {F : Type*} {R : Type*}

/-- The ordered product, `X` then `Z` (applied right to left: `Z_b X_a`). -/
def ordZX [Mul R] (X Z : F → R) (p : F × F) : R := Z p.2 * X p.1

/-- The ordered product, `Z` then `X`: `X_a Z_b`. -/
def ordXZ [Mul R] (X Z : F → R) (p : F × F) : R := X p.1 * Z p.2

/-- The commutator `X_a Z_b - Z_b X_a`. -/
def comm [Ring R] (X Z : F → R) (p : F × F) : R := X p.1 * Z p.2 - Z p.2 * X p.1

variable [Fintype F] [Ring R] [StarRing R] {X Z : F → R}

theorem sum_ordZX (hX : IsPVMIn X) (hZ : IsPVMIn Z) : ∑ p : F × F, ordZX X Z p = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ordZX, ← Finset.mul_sum, hX.sum_eq_one, mul_one]
  exact hZ.sum_eq_one

theorem sum_ordXZ (hX : IsPVMIn X) (hZ : IsPVMIn Z) : ∑ p : F × F, ordXZ X Z p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [ordXZ, ← Finset.mul_sum, hZ.sum_eq_one, mul_one]
  exact hX.sum_eq_one

/-- `Z X Z - Z X = Z [X, Z]`. -/
theorem sand_sub_ordZX (hZ : IsPVMIn Z) (p : F × F) :
    sand X Z p - ordZX X Z p = Z p.2 * comm X Z p := by
  simp only [sand, ordZX, comm, mul_sub, ← mul_assoc, hZ.idem]

/-- `Z X Z - X Z = -(1 - Z) [X, Z]`. -/
theorem sand_sub_ordXZ (hZ : IsPVMIn Z) (p : F × F) :
    sand X Z p - ordXZ X Z p = -((1 - Z p.2) * comm X Z p) := by
  have h : (1 - Z p.2) * comm X Z p = X p.1 * Z p.2 - Z p.2 * X p.1 * Z p.2 := by
    simp only [comm, sub_mul, one_mul, mul_sub, ← mul_assoc, hZ.idem]
    abel
  rw [h, sand, ordXZ]
  abel

end Ord

section OrdNorm

variable {F : Type*} [Fintype F] {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
  [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] {X Z : F → ℬ}

/-- The deviation of the sandwich from the order `Z_b X_a` is at most the commutator, in the
second player's state norm. -/
theorem norm_stateVecB_sand_sub_ordZX_le (hZ : IsPVMIn Z) (K : BipartiteModel 𝒞 𝒜 ℬ)
    (p : F × F) :
    K.swap.stateNorm (sand X Z p - ordZX X Z p) ≤ K.swap.stateNorm (comm X Z p) := by
  rw [sand_sub_ordZX hZ]
  exact K.swap.stateNorm_mul_le (K.swap.bnd_πA_of_isStarProjection (hZ.isStarProjection _)) _

/-- The deviation of the sandwich from the order `X_a Z_b` is at most the commutator, in the
second player's state norm. -/
theorem norm_stateVecB_sand_sub_ordXZ_le [PartialOrder ℬ] [StarOrderedRing ℬ] (hZ : IsPVMIn Z)
    (K : BipartiteModel 𝒞 𝒜 ℬ) (p : F × F) :
    K.swap.stateNorm (sand X Z p - ordXZ X Z p) ≤ K.swap.stateNorm (comm X Z p) := by
  rw [sand_sub_ordXZ hZ, ← neg_one_smul ℂ ((1 - Z p.2) * comm X Z p), K.swap.stateNorm_smul,
    norm_neg, norm_one, one_mul]
  exact K.swap.stateNorm_mul_le (K.swap.bnd_πA_of_star_mul_self_le
    (one_sub_proj_conjTranspose_mul_self_le_one (hZ.star_eq _) (hZ.idem _))) _

end OrdNorm

/-! ## The averaged fibre bound -/

section Fibre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] {X Z : F → ℬ}

/-- **The fibre sums of `sand - ord` are controlled by the commutators**, on average over the
combining coefficients and without a factor `q`, for either order. -/
theorem sum_avg_fibre_sand_sub_ord_le (hX : IsPVMIn X) (hZ : IsPVMIn Z)
    (K : BipartiteModel 𝒞 𝒜 ℬ) {ord : (F → ℬ) → (F → ℬ) → F × F → ℬ}
    (hord1 : ∑ p : F × F, ord X Z p = 1)
    (hordle : ∀ p, K.swap.stateNorm (sand X Z p - ord X Z p) ≤ K.swap.stateNorm (comm X Z p)) :
    ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
        ∑ c : F, K.swap.stateSqNorm (ptComb (fun p => sand X Z p - ord X Z p) ab.1 ab.2 c)
      ≤ ∑ p : F × F, K.swap.stateSqNorm (comm X Z p) := by
  rw [show (∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) *
        ∑ c : F, K.swap.stateSqNorm (ptComb (fun p => sand X Z p - ord X Z p) ab.1 ab.2 c))
      = (1 - (Fintype.card F : ℝ)⁻¹) * ∑ p : F × F, K.swap.stateSqNorm (sand X Z p - ord X Z p)
      from K.swap.sum_avg_stateSqNorm_fibre_eq (E := fun p => sand X Z p - ord X Z p)
        (by rw [Finset.sum_sub_distrib, hX.sum_sand hZ, hord1, sub_self])]
  calc (1 - (Fintype.card F : ℝ)⁻¹) * ∑ p : F × F, K.swap.stateSqNorm (sand X Z p - ord X Z p)
      ≤ 1 * ∑ p : F × F, K.swap.stateSqNorm (comm X Z p) := by
        refine mul_le_mul
          (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card F) : (0 : ℝ) ≤ _)])
          (Finset.sum_le_sum fun p _ =>
            pow_le_pow_left₀ (K.swap.stateNorm_nonneg _) (hordle p) 2)
          (Finset.sum_nonneg fun p _ => K.swap.stateSqNorm_nonneg _) (by norm_num)
    _ = _ := one_mul _

end Fibre

/-! ## The uniform padded point as its blocks and combining coefficients -/

section Pad

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

/-- Setting the two combining coordinates of a padded point. -/
def setAB (u : Point F (4 * m)) (α β : F) : Point F (4 * m) :=
  Function.update (Function.update u (aIdx m) α) (bIdx m) β

omit [Field F] [Fintype F] [DecidableEq F] in
theorem xBlk_setAB (u : Point F (4 * m)) (α β : F) : xBlk (setAB u α β) = xBlk u :=
  funext fun i => by
    simp only [xBlk_apply, setAB]
    rw [Function.update_of_ne (xIdx_ne_bIdx i), Function.update_of_ne (xIdx_ne_aIdx i)]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem zBlk_setAB (u : Point F (4 * m)) (α β : F) : zBlk (setAB u α β) = zBlk u :=
  funext fun i => by
    simp only [zBlk_apply, setAB]
    rw [Function.update_of_ne (zIdx_ne_bIdx i), Function.update_of_ne (zIdx_ne_aIdx i)]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem alph_setAB (u : Point F (4 * m)) (α β : F) : alph (setAB u α β) = α := by
  simp only [alph, setAB]
  rw [Function.update_of_ne aIdx_ne_bIdx, Function.update_self]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem bet_setAB (u : Point F (4 * m)) (α β : F) : bet (setAB u α β) = β := by
  simp only [bet, setAB]
  rw [Function.update_self]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem setAB_setAB (u : Point F (4 * m)) (α β : F) : setAB (setAB u α β) (alph u) (bet u) = u := by
  funext i
  by_cases hb : i = bIdx m
  · subst hb
    simp only [setAB, bet, Function.update_self]
  · by_cases ha : i = aIdx m
    · subst ha
      simp only [setAB, alph]
      rw [Function.update_of_ne aIdx_ne_bIdx, Function.update_self]
    · simp only [setAB]
      rw [Function.update_of_ne hb, Function.update_of_ne ha, Function.update_of_ne hb,
        Function.update_of_ne ha]

/-- The involution of `(point, α, β)` exchanging the combining coordinates with `(α, β)`. -/
def abSwap : Point F (4 * m) × F × F ≃ Point F (4 * m) × F × F where
  toFun p := (setAB p.1 p.2.1 p.2.2, alph p.1, bet p.1)
  invFun p := (setAB p.1 p.2.1 p.2.2, alph p.1, bet p.1)
  left_inv _ := Prod.ext (setAB_setAB _ _ _) (Prod.ext (alph_setAB _ _ _) (bet_setAB _ _ _))
  right_inv _ := Prod.ext (setAB_setAB _ _ _) (Prod.ext (alph_setAB _ _ _) (bet_setAB _ _ _))

omit [Field F] [DecidableEq F] in
/-- Reading a padded point's blocks and combining coordinates is reading its blocks and a fresh
uniform pair. -/
theorem sum_pad_ab (f : Point F m → Point F m → F → F → ℝ) :
    ∑ p : Point F (4 * m) × F × F, f (xBlk p.1) (zBlk p.1) p.2.1 p.2.2
      = ((Fintype.card F : ℝ) * Fintype.card F)
          * ∑ u : Point F (4 * m), f (xBlk u) (zBlk u) (alph u) (bet u) := by
  have h := Equiv.sum_comp abSwap
    (fun p : Point F (4 * m) × F × F => f (xBlk p.1) (zBlk p.1) (alph p.1) (bet p.1))
  simp only [abSwap, Equiv.coe_fn_mk, xBlk_setAB, zBlk_setAB, alph_setAB, bet_setAB] at h
  rw [h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  rw [Finset.mul_sum]

/-- **The uniform padded point, read through its blocks and combining coordinates**: the average
over `u ∈ F^{4m}` of a function of `(xBlk u, zBlk u, alph u, bet u)` is the average over
independent uniform `x, z ∈ F^m` and `(α, β) ∈ F²`. -/
theorem sum_uniform_pad4 (f : Point F m → Point F m → F → F → ℝ) :
    ∑ u, uniform (Point F (4 * m)) u * f (xBlk u) (zBlk u) (alph u) (bet u)
      = ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
          * ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * f x z ab.1 ab.2 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpad : ∑ u : Point F (4 * m), f (xBlk u) (zBlk u) (alph u) (bet u)
      = ((Fintype.card F : ℝ) * Fintype.card F)⁻¹
          * ∑ ab : F × F, (Fintype.card F : ℝ) ^ (2 * m) * ∑ x, ∑ z, f x z ab.1 ab.2 := by
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hq hq), ← sum_pad_ab f, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [sum_point_pad (fun x z => f x z ab.1 ab.2), nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin]
    push_cast
    rfl
  have hswap : ∑ ab : F × F, ∑ x, ∑ z, f x z ab.1 ab.2
      = ∑ x, ∑ z, ∑ ab : F × F, f x z ab.1 ab.2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp only [uniform, Fintype.card_fun, Fintype.card_fin, ← Finset.mul_sum]
  rw [hpad, ← Finset.mul_sum, hswap]
  push_cast
  field_simp
  ring

end Pad

/-! ## The lemma -/

section Products

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- The sandwich combination at a padded point, `P_u(c) = ∑_{αa + βb = c} Z_b X_a Z_b`, for
abstract point measurements `X x`, `Z z` in a ring. -/
def sandComb {R : Type*} [Ring R] (X Z : Point F m → F → R) (u : Point F (4 * m)) (c : F) : R :=
  ptComb (sand (X (xBlk u)) (Z (zBlk u))) (alph u) (bet u) c

/-- An ordered-product combination at a padded point, `∑_{αa + βb = c} ord(a, b)`. -/
def ordComb {R : Type*} [Ring R] (ord : (F → R) → (F → R) → F × F → R)
    (X Z : Point F m → F → R) (u : Point F (4 * m)) (c : F) : R :=
  ptComb (ord (X (xBlk u)) (Z (zBlk u))) (alph u) (bet u) c

section Ring

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

omit [Algebra (ZMod 2) F] [NeZero m] in
theorem ptComb_posSemidef {Q : F × F → R} (hQ : ∀ p, 0 ≤ Q p) (a b c : F) :
    0 ≤ ptComb Q a b c :=
  Finset.sum_nonneg fun p _ => hQ p

omit [Algebra (ZMod 2) F] [NeZero m] in
theorem ptComb_le_one {Q : F × F → R} (hQ : ∀ p, 0 ≤ Q p) (hsum : ∑ p, Q p = 1) (a b c : F) :
    ptComb Q a b c ≤ 1 := by
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hQ p

omit [PartialOrder R] [StarOrderedRing R] [Algebra (ZMod 2) F] [NeZero m] in
theorem ptComb_conjTranspose {Q : F × F → R} (hQ : ∀ p, star (Q p) = Q p) (a b c : F) :
    star (ptComb Q a b c) = ptComb Q a b c := by
  rw [ptComb, star_sum]
  exact Finset.sum_congr rfl fun p _ => hQ p

variable {X Z : Point F m → F → R}

omit [Algebra (ZMod 2) F] in
theorem sandComb_posSemidef (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z))
    (u : Point F (4 * m)) (c : F) : 0 ≤ sandComb X Z u c :=
  ptComb_posSemidef (fun p => by
    rw [(hX _).sand_eq_gram (hZ _)]
    exact star_mul_self_nonneg _) _ _ _

omit [Algebra (ZMod 2) F] in
theorem sandComb_le_one (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z))
    (u : Point F (4 * m)) (c : F) : sandComb X Z u c ≤ 1 :=
  ptComb_le_one (fun p => by
    rw [(hX _).sand_eq_gram (hZ _)]
    exact star_mul_self_nonneg _) ((hX _).sum_sand (hZ _)) _ _ _

omit [PartialOrder R] [StarOrderedRing R] [Algebra (ZMod 2) F] in
theorem sandComb_conjTranspose (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z))
    (u : Point F (4 * m)) (c : F) : star (sandComb X Z u c) = sandComb X Z u c :=
  ptComb_conjTranspose (fun p => (hX _).star_sand (hZ _) p) _ _ _

omit [StarRing R] [PartialOrder R] [StarOrderedRing R] [Algebra (ZMod 2) F] in
theorem sandComb_sub_ordComb (ord : (F → R) → (F → R) → F × F → R) (u : Point F (4 * m))
    (c : F) :
    sandComb X Z u c - ordComb ord X Z u c
      = ptComb (fun p => sand (X (xBlk u)) (Z (zBlk u)) p - ord (X (xBlk u)) (Z (zBlk u)) p)
          (alph u) (bet u) c := by
  simp only [sandComb, ordComb, ptComb, Finset.sum_sub_distrib]

end Ring

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {X Z : Point F m → F → ℬ}

/-- **`lem:qld-global-products`, for an abstract ordered product.** Let `G` be a projective
measurement of the first player with outcomes polynomials on `F^{4m}`, consistent with error `δ`,
on average over a uniform padded point, with the sandwich combination of two projective families
`X x`, `Z z` of the second player whose average commutator weight is `κ`; and let `ord` be an
ordered product of the two families summing to one and deviating from the sandwich by a
contraction of the commutator. Then `∑_g E_u ‖(G_g ⊗ (1 - ∑_{αa + βb = g(u)} ord(a, b))) Φ‖² ≤
2δ + 2κ`. -/
theorem sum_snorm_sq_ordComb_le {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z))
    {ord : (F → ℬ) → (F → ℬ) → F × F → ℬ}
    (hord1 : ∀ x z, ∑ p : F × F, ord (X x) (Z z) p = 1)
    (hordle : ∀ x z p, K.swap.stateNorm (sand (X x) (Z z) p - ord (X x) (Z z) p)
      ≤ K.swap.stateNorm (comm (X x) (Z z) p))
    {δ κ : ℝ}
    (hcons : 1 - δ ≤ ∑ u, uniform (Point F (4 * m)) u
      * ∑ g, K.bornProb (G.op g) (sandComb X Z u (g.eval u)))
    (hcomm : ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
      * ∑ p : F × F, K.swap.stateSqNorm (comm (X x) (Z z) p) ≤ κ) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (G.op g)
        * K.πB (1 - ordComb ord X Z u (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * κ := by
  have hμ0 : ∀ u, 0 ≤ uniform (Point F (4 * m)) u := fun u => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hμ1 : ∑ u, uniform (Point F (4 * m)) u = 1 := sum_uniform_eq_one _
  -- the pointwise split along `1 - B = (1 - P) + (P - B)`
  have hsplit : ∀ u g, K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ord X Z u (g.eval u))) ^ 2
      ≤ 2 * K.snorm (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2
        + 2 * K.snorm (K.πA (G.op g)
          * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2 := by
    intro u g
    have h : (1 : ℬ) - ordComb ord X Z u (g.eval u)
        = (1 - sandComb X Z u (g.eval u))
          + (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u)) := by abel
    rw [h, map_add, mul_add]
    exact snorm_sq_add_le K.toStateModel _ _
  -- the first term: the consistency itself
  have hfirst : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2 ≤ δ := by
    have hpt : ∀ u g, K.snorm (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2
        ≤ K.bornProb (G.op g) 1 - K.bornProb (G.op g) (sandComb X Z u (g.eval u)) := by
      intro u g
      rw [K.snorm_sq_πA_mul_πB (hG.isStarProjection g), ← K.bornProb_sub_right]
      have hsa : star ((1 : ℬ) - sandComb X Z u (g.eval u)) = 1 - sandComb X Z u (g.eval u) := by
        rw [star_sub, star_one, sandComb_conjTranspose hX hZ]
      rw [hsa]
      exact mul_self_le_self_of_le_one K (hG.nonneg g)
        (sub_nonneg.mpr (sandComb_le_one hX hZ u _))
        (sub_le_self _ (sandComb_posSemidef hX hZ u _))
    calc ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2
        ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ g, (K.bornProb (G.op g) 1
            - K.bornProb (G.op g) (sandComb X Z u (g.eval u))) :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hpt u g) (hμ0 u)
      _ = 1 - ∑ u, uniform (Point F (4 * m)) u
            * ∑ g, K.bornProb (G.op g) (sandComb X Z u (g.eval u)) := by
          simp only [Finset.sum_sub_distrib, sum_bornProb_M_one hK G, mul_sub, mul_one, hμ1]
      _ ≤ δ := by linarith
  -- the second term: the commutators, through Parseval
  have hsecond : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2
      ≤ κ := by
    have hu : ∀ u, ∑ g, K.snorm (K.πA (G.op g)
          * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2
        ≤ ∑ c, K.swap.stateSqNorm (ptComb (fun p => sand (X (xBlk u)) (Z (zBlk u)) p
            - ord (X (xBlk u)) (Z (zBlk u)) p) (alph u) (bet u) c) := by
      intro u
      have h := sum_snorm_sq_aOp_mul_bOp_le K hG (fun g => g.eval u)
        (fun c => sandComb X Z u c - ordComb ord X Z u c)
      simpa only [sandComb_sub_ordComb] using h
    calc ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2
        ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ c, K.swap.stateSqNorm (ptComb
            (fun p => sand (X (xBlk u)) (Z (zBlk u)) p - ord (X (xBlk u)) (Z (zBlk u)) p)
            (alph u) (bet u) c) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hu u) (hμ0 u)
      _ = ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
            * ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
              * ∑ c, K.swap.stateSqNorm (ptComb (fun p => sand (X x) (Z z) p - ord (X x) (Z z) p)
                  ab.1 ab.2 c) :=
          sum_uniform_pad4 fun x z a b => ∑ c, K.swap.stateSqNorm (ptComb
            (fun p => sand (X x) (Z z) p - ord (X x) (Z z) p) a b c)
      _ ≤ ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
            * ∑ p : F × F, K.swap.stateSqNorm (comm (X x) (Z z) p) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
          exact sum_avg_fibre_sand_sub_ord_le (hX x) (hZ z) K (hord1 x z) (hordle x z)
      _ ≤ κ := hcomm
  have hsum : ∑ u, uniform (Point F (4 * m)) u * ∑ g, (2 * K.snorm
        (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2
        + 2 * K.snorm (K.πA (G.op g)
          * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2)
      = 2 * (∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2)
        + 2 * (∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2) := by
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun g _ => by ring
  calc ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (G.op g)
          * K.πB (1 - ordComb ord X Z u (g.eval u))) ^ 2
      ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ g, (2 * K.snorm
          (K.πA (G.op g) * K.πB (1 - sandComb X Z u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g)
            * K.πB (sandComb X Z u (g.eval u) - ordComb ord X Z u (g.eval u))) ^ 2) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hsplit u g) (hμ0 u)
    _ = _ := hsum
    _ ≤ 2 * δ + 2 * κ := by linarith [hfirst, hsecond]

/-- `lem:qld-global-products` for the order `Z_b X_a`. -/
theorem sum_snorm_sq_ordZX_le {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {δ κ : ℝ}
    (hcons : 1 - δ ≤ ∑ u, uniform (Point F (4 * m)) u
      * ∑ g, K.bornProb (G.op g) (sandComb X Z u (g.eval u)))
    (hcomm : ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
      * ∑ p : F × F, K.swap.stateSqNorm (comm (X x) (Z z) p) ≤ κ) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (G.op g)
        * K.πB (1 - ordComb ordZX X Z u (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * κ :=
  sum_snorm_sq_ordComb_le hK G hG hX hZ (fun x z => sum_ordZX (hX x) (hZ z))
    (fun _ z p => norm_stateVecB_sand_sub_ordZX_le (hZ z) K p) hcons hcomm

/-- `lem:qld-global-products` for the order `X_a Z_b`. -/
theorem sum_snorm_sq_ordXZ_le {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {δ κ : ℝ}
    (hcons : 1 - δ ≤ ∑ u, uniform (Point F (4 * m)) u
      * ∑ g, K.bornProb (G.op g) (sandComb X Z u (g.eval u)))
    (hcomm : ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z)
      * ∑ p : F × F, K.swap.stateSqNorm (comm (X x) (Z z) p) ≤ κ) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (G.op g)
        * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * κ :=
  sum_snorm_sq_ordComb_le hK G hG hX hZ (fun x z => sum_ordXZ (hX x) (hZ z))
    (fun _ z p => norm_stateVecB_sand_sub_ordXZ_le (hZ z) K p) hcons hcomm

end Products

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PauliBooleanPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The uniform Boolean Pauli decision program

Both answers undergo the exact type-directed parser. A faithful finite type
route chooses consistency or one of the seven arithmetic rules. The finite
Magic Square metadata contains only type indices; field arithmetic, answer
tables and polynomial coefficients are processed by uniform programs.
-/

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear
  Introspection.PauliStageProgram Introspection.FieldLineCheck
  Introspection.FieldGammaProgram PauliArithmeticProgram
open LCS.MagicSquare

abbrev Payload := Ty × Fields × BitStr
abbrev Input := Parameters × Payload × Payload

def params : PolyTimeFun Input Parameters := fst
def width : PolyTimeFun Input Unary := fst.comp params
def dim : PolyTimeFun Input Unary := snd.comp (snd.comp params)
def endpoints : PolyTimeFun Input (Payload × Payload) := snd
def endpointTypes : PolyTimeFun Input (Ty × Ty) :=
  (fst.comp (fst.comp endpoints)).pair (fst.comp (snd.comp endpoints))
def route : PolyTimeFun Input PauliBranchProgram.Route :=
  PauliBranchProgram.routeProg.comp endpointTypes
def basis : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp route))
def oriented : PolyTimeFun Input (Payload × Payload) :=
  PauliBranchProgram.orientProg.comp ((fst.comp (snd.comp route)).pair endpoints)
def left : PolyTimeFun Input Payload := fst.comp oriented
def right : PolyTimeFun Input Payload := snd.comp oriented
def leftFields : PolyTimeFun Input Fields := fst.comp (snd.comp left)
def rightFields : PolyTimeFun Input Fields := fst.comp (snd.comp right)
def leftBits : PolyTimeFun Input BitStr := snd.comp (snd.comp left)
def rightBits : PolyTimeFun Input BitStr := snd.comp (snd.comp right)
def leftParser : PolyTimeFun Input (Bool × List BitStr) :=
  PauliAnswerProgram.parser.comp ((fst.comp left).pair
    (dim.pair (width.pair ((const (unary 1)).pair leftBits))))
def rightParser : PolyTimeFun Input (Bool × List BitStr) :=
  PauliAnswerProgram.parser.comp ((fst.comp right).pair
    (dim.pair (width.pair ((const (unary 1)).pair rightBits))))
def leftRows : PolyTimeFun Input (List BitStr) := snd.comp leftParser
def rightRows : PolyTimeFun Input (List BitStr) := snd.comp rightParser
def leftValue : PolyTimeFun Input BitStr := (nthD [] 0).comp leftRows

def bitAt : PolyTimeFun (ℕ × List BitStr) Bool :=
  (nthD false 0).comp (ArrayProg.getD [])

def boolEq : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 == p.2)
def boolAnd : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 && p.2)
def boolOr : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 || p.2)
def boolNot : PolyTimeFun Bool Bool := finiteFunction (! ·)

def point : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.selectedPoint.comp (basis.pair leftFields)
def origin : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.selectedPoint.comp (basis.pair rightFields)
def scalar : PolyTimeFun Input BitStr :=
  Introspection.FieldQuestionProgram.selectedScalar.comp (basis.pair rightFields)
def axis : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.axisDirectionProg.comp
    (params.pair (seed.comp rightFields))

def consistency : PolyTimeFun Input Bool := ap₂ ArrayProg.eqBits leftBits rightBits
def axisCheck : PolyTimeFun Input Bool :=
  lineCheckProg.comp ((width.pair (origin.pair (axis.pair point))).pair
    (rightRows.pair leftValue))
def diagonalCheck : PolyTimeFun Input Bool :=
  lineCheckProg.comp ((width.pair (origin.pair ((direction.comp rightFields).pair point))).pair
    (rightRows.pair leftValue))
def tableCheck : PolyTimeFun Input Bool :=
  fullAnswerCheckProg.comp ((width.pair (point.pair rightRows)).pair leftValue)

/-- All commutation and Magic Square rules use the omega tuple at the right,
distinguished endpoint after the orientation normalization. -/
def gamma : PolyTimeFun Input Bool :=
  gammaProg.comp (width.pair
    ((zip.comp ((pointX.comp rightFields).pair (pointZ.comp rightFields))).pair
      ((scalarX.comp rightFields).pair (scalarZ.comp rightFields))))
def probe : PolyTimeFun Input Bool :=
  probeProg.comp (width.pair (leftValue.pair scalar))
def leftBit : PolyTimeFun Input Bool := bitAt.comp ((const 0).pair leftRows)
def rightBit : PolyTimeFun Input Bool := bitAt.comp ((const 0).pair rightRows)

def pairCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr gamma (ap₂ boolEq leftBit (bitAt.comp (basis.pair rightRows)))
def probeCheck : PolyTimeFun Input Bool := ap₂ boolOr gamma (ap₂ boolEq probe rightBit)

def magicInfo : Ty × Ty → Bool × Bool × ℕ
  | (.con i, .var j) => (decide (j ∈ layout.V i), bit (game.b i), (cellIdx i j).val)
  | _ => (false, false, 0)

def magicTypes : PolyTimeFun Input (Ty × Ty) := (fst.comp left).pair (fst.comp right)
def magicMetadata : PolyTimeFun Input (Bool × Bool × ℕ) :=
  (finiteFunction magicInfo).comp magicTypes
def parityProg : PolyTimeFun (Bool × Bool × Bool) Bool :=
  finiteFunction (fun p => bit ((ofBool p.1 : ZMod 2) + ofBool p.2.1 + ofBool p.2.2))
def leftParity : PolyTimeFun Input Bool :=
  parityProg.comp ((bitAt.comp ((const 0).pair leftRows)).pair
    ((bitAt.comp ((const 1).pair leftRows)).pair (bitAt.comp ((const 2).pair leftRows))))
def magicCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr (boolNot.comp gamma)
    (ap₂ boolAnd (fst.comp magicMetadata)
      (ap₂ boolAnd (ap₂ boolEq leftParity (fst.comp (snd.comp magicMetadata)))
        (ap₂ boolEq (bitAt.comp ((snd.comp (snd.comp magicMetadata)).pair leftRows)) rightBit)))

def probeEligible : Ty × Ty → Bool
  | (.point .X, .var j) => decide (j = v 0)
  | (.point .Z, .var j) => decide (j = v 4)
  | _ => false

def magicProbeCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr (boolNot.comp gamma)
    (ap₂ boolAnd ((finiteFunction probeEligible).comp magicTypes) (ap₂ boolEq probe rightBit))

def checks : PolyTimeFun Input (List Bool) :=
  cons consistency (cons axisCheck (cons diagonalCheck (cons tableCheck
    (cons pairCheck (cons probeCheck (cons magicCheck (cons magicProbeCheck (const []))))))))

def program : PolyTimeFun Input Bool :=
  PauliBranchProgram.formatGuard.comp ((fst.comp leftParser).pair
    ((fst.comp rightParser).pair (PauliBranchProgram.selectProg.comp (route.pair checks))))

theorem program_apply (input : Input) : program input =
    ((leftParser input).1 && (rightParser input).1 &&
      [consistency input, axisCheck input, diagonalCheck input, tableCheck input,
        pairCheck input, probeCheck input, magicCheck input, magicProbeCheck input].getD
          (route input).1 true) := by
  simp only [program, comp_apply, pair_apply, fst_apply,
    PauliBranchProgram.formatGuard_apply, PauliBranchProgram.selectProg_apply,
    checks, cons_apply, const_apply]

end MIPRE.QLD.PauliBooleanProgram
end

end

/- MIPRE.Background.QLD.PauliQuestionPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Faithful extraction of the Pauli question's arithmetic fields

The basis metadata from finite routing selects the corresponding point and
scalar. The explicit axis direction agrees with the original game after the
same seed permutation used by the sampled-game transport.
-/

noncomputable section
namespace MIPRE.QLD.PauliQuestionProgram
open Cost SAT Introspection.FieldQuestionProgram Introspection.SeedProgram
  PauliCL PauliBranchProgram

theorem selectedPoint_fieldEncoding {k m : ℕ} (E : BinField k) (W : Bas)
    (x : Coord m → E.carrier) :
    selectedPoint (basisIndex W, fieldEncoding E x) =
      E.vecBits (fun i => x (.point W i)) := by
  cases W <;> rfl

theorem selectedScalar_fieldEncoding {k m : ℕ} (E : BinField k) (W : Bas)
    (x : Coord m → E.carrier) :
    selectedScalar (basisIndex W, fieldEncoding E x) = E.toBits (x (.scalar W)) := by
  cases W <;> rfl

/-- The line program uses precisely the legacy game's selected axis under its
proved seed change, rather than assuming a finite enumeration is computable. -/
theorem axisDirectionProg_legacy (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (s : (shoupBinField k hk).carrier) :
    axisDirectionProg ((unary k, unary j, unary (2 ^ j)), (shoupBinField k hk).toBits s) =
      (shoupBinField k hk).vecBits
        (Pi.single (LIDT.CL.chi hm (ExplicitSeed.seedPermutation (shoupBinField k hk) s)) 1) := by
  rw [ExplicitSeed.chi_seedPermutation (shoupBinField k hk) j hj hm s]
  exact axisDirectionProg_correct k hk j hj s

theorem gammaProg_fieldEncoding (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x : Coord m → (shoupBinField k hk).carrier) :
    Introspection.FieldGammaProgram.gammaProg (unary k,
      (Introspection.PauliStageProgram.pointX (fieldEncoding (shoupBinField k hk) x)).zip
        (Introspection.PauliStageProgram.pointZ (fieldEncoding (shoupBinField k hk) x)),
      Introspection.PauliStageProgram.scalarX (fieldEncoding (shoupBinField k hk) x),
      Introspection.PauliStageProgram.scalarZ (fieldEncoding (shoupBinField k hk) x)) =
      LowDegree.BinaryLinear.bit (gam (vectorContent x).omega) := by
  have hz : ((shoupBinField k hk).vecBits (fun i => x (.point .X i))).zip
      ((shoupBinField k hk).vecBits (fun i => x (.point .Z i))) =
      List.ofFn (fun i => ((shoupBinField k hk).toBits (x (.point .X i)),
        (shoupBinField k hk).toBits (x (.point .Z i)))) := by
    apply List.ext_getElem <;> simp [BinField.vecBits]
  change Introspection.FieldGammaProgram.gammaProg (unary k, _,
    (shoupBinField k hk).toBits (x (.scalar .X)),
    (shoupBinField k hk).toBits (x (.scalar .Z))) = _
  simp only [Introspection.PauliStageProgram.pointX, Introspection.PauliStageProgram.pointZ,
    Cost.PolyTimeFun.fst_apply, Cost.PolyTimeFun.snd_apply, Cost.PolyTimeFun.comp_apply,
    fieldEncoding, hz]
  exact PauliArithmeticProgram.gammaProg_eq_gam k hk (vectorContent x).omega

end MIPRE.QLD.PauliQuestionProgram
end

end

/- MIPRE.Background.QLD.PauliFullAnswerCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Full-register projection of every valid raw Pauli answer -/

noncomputable section
namespace MIPRE.QLD.PauliFullAnswerProgram
open Cost SAT PauliAnswerProgram Introspection.FieldTableProgram

def decodedOutcome {k : ℕ} (E : BinField k) (m : ℕ) (W : Bas) (bs : BitStr) :
    (Fin m → Bool) → E.carrier :=
  fun y => E.ofBits ((parser (.pauli W, unary m, unary k, unary 1, bs)).2.getD
    (cubeEnumeration m y).val [])

theorem decodeBits_pauli {k : ℕ} (E : BinField k) (m : ℕ) (W : Bas) (bs : BitStr) :
    decodeBits E m 1 (.pauli W) bs = .pauliAns (decodedOutcome E m W bs) := rfl

theorem program_raw (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (m : ℕ) (W : Bas) (bs : BitStr)
    (hvalid : (parser (.pauli W, unary m, unary k, unary 1, bs)).1 = true) :
    program (unary m, unary k, bs) =
      (true, CL.toBits (registerVector (shoupSelfDualNormalBasis k hk hodd)
        (decodedOutcome (shoupBinField k hk) m W bs))) := by
  have he := program_answerBits k hk hodd m 1 (decodedOutcome (shoupBinField k hk) m W bs)
  rw [← decodeBits_pauli, answerBits_decodeBits k hk m 1 (.pauli W) bs hvalid] at he
  exact he

end MIPRE.QLD.PauliFullAnswerProgram
end

end

/- MIPRE.Background.QLD.Linear -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Linearity in the two combining coefficients (`lem:qld-global-linear`)

An outcome `g` of the global measurement is a polynomial on `F^{4m}`; read at the padded point
`u = (x, z, α, β, w)` it is a polynomial in `(α, β)` whose coefficients are polynomials in the other
coordinates. The good outcomes are those of the form `g = α g₁(x, z) + β g₂(x, z)`: linear in
`(α, β)` with no constant term and no other monomial. This file bounds the weight of the others
(`IsLinAB` fails) from the ordered-product estimate of `lem:qld-global-products` for the order
`X_a Z_b`.

## The polynomial side

`LowIndDegPoly.coef g T t` is the coefficient vector, in the variables outside `T`, of the
monomial pattern `t` on the coordinates `T` (`eval_eq_sum_coef`): `g(u) = ∑_t u^t_T · coef(u)`.
Those generic facts are in `MIPRE/Background/LIDT/Coefficients.lean`.
With `T = {aIdx, bIdx}` the patterns are pairs `(i, j)`, and `pAB g u₀` is the bivariate
polynomial `(α, β) ↦ g(setAB u₀ α β)` as a coefficient vector on `Fin 2` (`eval_pAB`). If `g` is
not of the good form, some coefficient `G_{i₀ j₀}` with `(i₀, j₀) ∉ {(1, 0), (0, 1)}` is a nonzero
polynomial, so by Schwartz--Zippel it vanishes at a uniform `u₀` with probability at most
`4md/q` (`sum_uniform_eval_eq_zero_le`); where it does not vanish, `pAB g u₀` differs from every
linear form `α a + β b` (`pAB_ne_linAB`), so they agree at a uniform `(α, β)` with probability at
most `2d/q` (`sum_agree_two_le`).

## The operator side

For `β ≠ 0` the fibre `{αa + βb = c}` has one `b` per `a`, so
`‖(G_g ⊗ ∑_{fibre} X_a Z_b) Φ‖² = ∑_{fibre} ‖(G_g ⊗ X_a Z_b) Φ‖²` (Pythagoras, the `X_a` being
orthogonal projectors), and the weights `W_g(a, b) = ‖(G_g ⊗ X_a Z_b) Φ‖²` do not depend on
`(α, β)` and sum to `⟨G_g⟩`. Averaging over `(α, β)` and then over the other coordinates
(`sum_uniform_setAB` reads the uniform padded point as a uniform base point with a fresh uniform
pair), an outcome that is not of the good form has `E_u ‖(G_g ⊗ B_u(g(u))) Φ‖² ≤ η ⟨G_g⟩` with
`η = (1 + 2d + 4md)/q` (`sum_uniform_snorm_sq_ordComb_le_of_not_isLinAB`). On the other hand
`⟨G_g⟩ ≤ 2 ‖(G_g ⊗ B_u) Φ‖² + 2 ‖(G_g ⊗ (1 - B_u)) Φ‖²` for every `u`, and the second terms are
what the product estimate bounds by `Δ` in total; hence
`(1 - 2η) · (weight of the bad outcomes) ≤ 2Δ` (`sum_bad_linear_mass_le`). This is the linear
bound the paper's `cnote` at `eq:qld-g-prime-bound` describes, rather than the displayed `√Δ`.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The state is that of a
bipartite model `K` (the model in which the low individual degree test is applied, `padModel`,
or any other); the outcome `G_g` is a projection of the first player's algebra and the families
`X`, `Z` projective measurements of the second player's, so `G_g ⊗ D` is
`K.πA (G.op g) * K.πB D` and its squared state norm `K.snorm (…) ^ 2`. Pythagoras over the
orthogonal `X_a` is the state model's orthogonality lemma
(`StateModel.snorm_sq_sum_orthogonal'`, on the images `K.πB (X_a)`), and the weight of an
outcome is the Born probability `K.bornProb (G.op g) 1`. The polynomial half is unchanged.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT

/-! ## The polynomial in the two combining coefficients -/

section AB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- The two combining coordinates. -/
def abSet : Finset (Fin (4 * m)) := {aIdx m, bIdx m}

omit [Field F] [Fintype F] [DecidableEq F] in
theorem mem_abSet {k : Fin (4 * m)} : k ∈ abSet ↔ k = aIdx m ∨ k = bIdx m := by
  simp [abSet]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem xIdx_notMem_abSet (i : Fin m) : xIdx m i ∉ abSet := by
  rw [mem_abSet]
  push Not
  exact ⟨xIdx_ne_aIdx i, xIdx_ne_bIdx i⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem zIdx_notMem_abSet (i : Fin m) : zIdx m i ∉ abSet := by
  rw [mem_abSet]
  push Not
  exact ⟨zIdx_ne_aIdx i, zIdx_ne_bIdx i⟩

/-- The pattern with exponents `i` at `α` and `j` at `β`. -/
def patAB (i j : Fin (d + 1)) : Fin (4 * m) → Fin (d + 1) :=
  fun k => if k = aIdx m then i else if k = bIdx m then j else 0

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem patAB_aIdx (i j : Fin (d + 1)) : patAB (m := m) i j (aIdx m) = i := if_pos rfl

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem patAB_bIdx (i j : Fin (d + 1)) : patAB (m := m) i j (bIdx m) = j := by
  rw [patAB, if_neg aIdx_ne_bIdx.symm, if_pos rfl]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem patAB_of_notMem (i j : Fin (d + 1)) {k : Fin (4 * m)} (hk : k ∉ abSet) :
    patAB (m := m) i j k = 0 := by
  rw [mem_abSet] at hk
  push Not at hk
  rw [patAB, if_neg hk.1, if_neg hk.2]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem patAB_injective : Function.Injective fun t2 : Fin 2 → Fin (d + 1) =>
    patAB (m := m) (t2 0) (t2 1) := by
  intro s s' h
  have h0 := congrArg (fun t => t (aIdx m)) h
  have h1 := congrArg (fun t => t (bIdx m)) h
  simp only [patAB_aIdx, patAB_bIdx] at h0 h1
  funext k
  fin_cases k
  · exact h0
  · exact h1

/-- **The outcome read at `(α, β)`**, with the other coordinates fixed at those of `u₀`: a
polynomial in two variables, as a coefficient vector. -/
def pAB (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) (u₀ : Point F (4 * m)) :
    LowIndDegPoly (F := F) (m := 2) (d := d) :=
  fun t2 => (g.coef abSet (patAB (t2 0) (t2 1))).eval u₀

omit [Fintype F] [DecidableEq F] in
/-- The coefficient vectors on `abSet` do not read `α, β`. -/
theorem eval_coef_abSet_setAB (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d))
    (t : Fin (4 * m) → Fin (d + 1)) (u₀ : Point F (4 * m)) (α β : F) :
    (g.coef abSet t).eval (setAB u₀ α β) = (g.coef abSet t).eval u₀ := by
  refine LowIndDegPoly.eval_coef_of_eq_off g abSet t fun k hk => ?_
  rw [mem_abSet] at hk
  push Not at hk
  simp only [setAB]
  rw [Function.update_of_ne hk.2, Function.update_of_ne hk.1]

omit [Fintype F] [DecidableEq F] in
/-- **`pAB g u₀` evaluated at `(α, β)` is `g` at `setAB u₀ α β`.** -/
theorem eval_pAB (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) (u₀ : Point F (4 * m))
    (α β : F) : (pAB g u₀).eval ![α, β] = g.eval (setAB u₀ α β) := by
  classical
  rw [LowIndDegPoly.eval_eq_sum_coef g abSet (setAB u₀ α β)]
  have hprod : ∀ t : Fin (4 * m) → Fin (d + 1),
      ∏ k ∈ abSet, setAB u₀ α β k ^ (t k : ℕ) = α ^ (t (aIdx m) : ℕ) * β ^ (t (bIdx m) : ℕ) := by
    intro t
    rw [abSet, Finset.prod_pair aIdx_ne_bIdx]
    show alph (setAB u₀ α β) ^ _ * bet (setAB u₀ α β) ^ _ = _
    rw [alph_setAB, bet_setAB]
  simp_rw [hprod, eval_coef_abSet_setAB]
  -- the unsupported patterns contribute nothing; the supported ones are the `patAB`
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.image (fun t2 : Fin 2 → Fin (d + 1) => patAB (m := m) (t2 0) (t2 1)) univ))
    (fun t _ ht => ?_), Finset.sum_image (fun s _ s' _ h => patAB_injective h)]
  · show (∑ t2 : Fin 2 → Fin (d + 1), pAB g u₀ t2 * ∏ i, ![α, β] i ^ (t2 i : ℕ)) = _
    refine Finset.sum_congr rfl fun t2 _ => ?_
    simp only [pAB, patAB_aIdx, patAB_bIdx, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · -- `t` is not a `patAB`: some coordinate off `abSet` is nonzero, so the coefficient vanishes
    have hns : ¬ ∀ k ∉ abSet, t k = 0 := by
      intro hsupp
      apply ht
      rw [Finset.mem_image]
      refine ⟨![t (aIdx m), t (bIdx m)], Finset.mem_univ _, ?_⟩
      funext k
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hk : k ∈ abSet
      · rw [mem_abSet] at hk
        rcases hk with rfl | rfl
        · exact patAB_aIdx _ _
        · exact patAB_bIdx _ _
      · rw [patAB_of_notMem _ _ hk, hsupp k hk]
    have hzero : (g.coef abSet t).eval u₀ = 0 := by
      unfold LowIndDegPoly.eval LowIndDegPoly.coef
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg fun h => hns h.2, zero_mul]
    rw [hzero, mul_zero]

end AB

/-! ## Linear forms in the two combining coefficients -/

section Lin

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] in
theorem vec_two_eq {α : Type*} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

/-- Pairs as functions on two indices. -/
def fin2Equiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := vec_two_eq v
  right_inv _ := rfl

/-- The pattern `α^1 β^0`. -/
def e10 (hd : 1 ≤ d) : Fin 2 → Fin (d + 1) := ![⟨1, Nat.lt_succ_of_le hd⟩, 0]

/-- The pattern `α^0 β^1`. -/
def e01 (hd : 1 ≤ d) : Fin 2 → Fin (d + 1) := ![0, ⟨1, Nat.lt_succ_of_le hd⟩]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem e10_ne_e01 (hd : 1 ≤ d) : e10 hd ≠ e01 hd := by
  intro h
  have := congrArg (fun t => (t 0 : ℕ)) h
  simp [e10, e01] at this

/-- **The linear form `α a + β b`**, as a coefficient vector on two variables. -/
def linAB (hd : 1 ≤ d) (a b : F) : LowIndDegPoly (F := F) (m := 2) (d := d) :=
  fun t2 => if t2 = e10 hd then a else if t2 = e01 hd then b else 0

omit [Fintype F] [DecidableEq F] in
theorem eval_linAB (hd : 1 ≤ d) (a b α β : F) :
    (linAB hd a b).eval ![α, β] = α * a + β * b := by
  classical
  unfold LowIndDegPoly.eval linAB
  have hterm : ∀ t2 : Fin 2 → Fin (d + 1),
      (if t2 = e10 hd then a else if t2 = e01 hd then b else 0) * ∏ i, ![α, β] i ^ (t2 i : ℕ)
        = (if t2 = e10 hd then a * ∏ i, ![α, β] i ^ (t2 i : ℕ) else 0)
          + (if t2 = e01 hd then b * ∏ i, ![α, β] i ^ (t2 i : ℕ) else 0) := by
    intro t2
    by_cases h1 : t2 = e10 hd
    · have h2 : t2 ≠ e01 hd := by
        rw [h1]
        exact e10_ne_e01 hd
      simp only [if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : t2 = e01 hd
      · simp only [if_neg h1, if_pos h2, zero_add]
      · simp only [if_neg h1, if_neg h2, zero_mul, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (e10 hd), Finset.sum_ite_eq' univ (e01 hd),
    if_pos (mem_univ _), if_pos (mem_univ _)]
  simp only [e10, e01, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_mk,
    Fin.val_zero, pow_one, pow_zero, mul_one]
  ring

/-- **Schwartz--Zippel on two variables**: two different coefficient vectors agree at a uniform
pair with probability at most `2d/q`. -/
theorem sum_agree_two_le {p q : LowIndDegPoly (F := F) (m := 2) (d := d)} (hpq : p ≠ q) :
    ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * (if p.eval ![ab.1, ab.2] = q.eval ![ab.1, ab.2] then (1 : ℝ) else 0)
      ≤ 2 * d / Fintype.card F := by
  have hne : p.toMv ≠ q.toMv := fun h => hpq (funext fun e => by
    rw [← LowIndDegPoly.coeff_toMv p e, ← LowIndDegPoly.coeff_toMv q e, h])
  have h := LowDegree.prob_agreeOn_le_individualDegree hne (d := d)
    (LowIndDegPoly.degreeOf_toMv_le p) (LowIndDegPoly.degreeOf_toMv_le q)
  rw [Fintype.card_fin] at h
  have hcard : (LowDegree.agreeOn p.toMv q.toMv).card
      = (univ.filter fun ab : F × F => p.eval ![ab.1, ab.2] = q.eval ![ab.1, ab.2]).card := by
    refine Finset.card_equiv (fin2Equiv F) fun v => ?_
    rw [LowDegree.mem_agreeOn, mem_filter, LowIndDegPoly.eval_toMv, LowIndDegPoly.eval_toMv]
    have hv : fin2Equiv F v = (v 0, v 1) := rfl
    rw [hv]
    simp only [mem_univ, true_and]
    rw [vec_two_eq v]
  rw [← Finset.mul_sum, Finset.sum_boole, ← hcard]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have : ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
      * ((LowDegree.agreeOn p.toMv q.toMv).card : ℝ)
      = ((LowDegree.agreeOn p.toMv q.toMv).card : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
    field_simp
  rw [this]
  push_cast at h
  exact h

end Lin

/-! ## The linear outcomes and the two probability bounds -/

section LinAB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- **Linear in `(α, β)`**: every monomial of `g` has exponents `(1, 0)` or `(0, 1)` on the two
combining coordinates, so `g = α g₁ + β g₂` with `g₁`, `g₂` not reading `α, β`. -/
def IsLinAB (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) : Prop :=
  ∀ e : Fin (4 * m) → Fin (d + 1),
    ¬ (((e (aIdx m) : ℕ) = 1 ∧ (e (bIdx m) : ℕ) = 0)
      ∨ ((e (aIdx m) : ℕ) = 0 ∧ (e (bIdx m) : ℕ) = 1)) → g e = 0

instance : DecidablePred (IsLinAB (F := F) (m := m) (d := d)) := fun g =>
  inferInstanceAs (Decidable (∀ e : Fin (4 * m) → Fin (d + 1),
    ¬ (((e (aIdx m) : ℕ) = 1 ∧ (e (bIdx m) : ℕ) = 0)
      ∨ ((e (aIdx m) : ℕ) = 0 ∧ (e (bIdx m) : ℕ) = 1)) → g e = 0))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem patAB_eq_maskOn (e : Fin (4 * m) → Fin (d + 1)) :
    patAB (e (aIdx m)) (e (bIdx m)) = maskOn abSet e := by
  funext k
  simp only [patAB, maskOn]
  by_cases ha : k = aIdx m
  · subst ha
    simp [mem_abSet]
  · by_cases hb : k = bIdx m
    · subst hb
      simp [ha, mem_abSet]
    · simp [ha, hb, mem_abSet]

omit [Fintype F] [DecidableEq F] in
/-- An outcome that is not linear in `(α, β)` has a nonzero coefficient vector at a non-linear
pattern. -/
theorem exists_bad_coef {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : ¬ IsLinAB g) :
    ∃ e₀ : Fin (4 * m) → Fin (d + 1),
      ¬ (((e₀ (aIdx m) : ℕ) = 1 ∧ (e₀ (bIdx m) : ℕ) = 0)
        ∨ ((e₀ (aIdx m) : ℕ) = 0 ∧ (e₀ (bIdx m) : ℕ) = 1))
      ∧ g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m))) ≠ 0 := by
  unfold IsLinAB at hg
  obtain ⟨e₀, h⟩ := not_forall.mp hg
  obtain ⟨hpat, hne⟩ := Classical.not_imp.mp h
  refine ⟨e₀, hpat, fun h => hne ?_⟩
  have := congrArg (fun G : LowIndDegPoly (F := F) (m := 4 * m) (d := d) =>
    G (maskOff abSet e₀)) h
  simp only [patAB_eq_maskOn, LowIndDegPoly.coef_maskOff, Pi.zero_apply] at this
  exact this

omit [Fintype F] [DecidableEq F] in
/-- Where a non-linear coefficient does not vanish, the outcome read at `(α, β)` differs from every
linear form. -/
theorem pAB_ne_linAB (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    {e₀ : Fin (4 * m) → Fin (d + 1)}
    (hpat : ¬ (((e₀ (aIdx m) : ℕ) = 1 ∧ (e₀ (bIdx m) : ℕ) = 0)
      ∨ ((e₀ (aIdx m) : ℕ) = 0 ∧ (e₀ (bIdx m) : ℕ) = 1)))
    {u₀ : Point F (4 * m)} (hu : (g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m)))).eval u₀ ≠ 0)
    (a b : F) : pAB g u₀ ≠ linAB hd a b := by
  intro h
  have := congrArg (fun p : LowIndDegPoly (F := F) (m := 2) (d := d) =>
    p ![e₀ (aIdx m), e₀ (bIdx m)]) h
  simp only [pAB, linAB, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have h10 : (![e₀ (aIdx m), e₀ (bIdx m)] : Fin 2 → Fin (d + 1)) ≠ e10 hd := by
    intro h'
    apply hpat
    left
    have h0 : (e₀ (aIdx m) : ℕ) = 1 := by
      simpa [e10] using congrArg (fun t => (t 0 : ℕ)) h'
    have h1 : (e₀ (bIdx m) : ℕ) = 0 := by
      simpa [e10] using congrArg (fun t => (t 1 : ℕ)) h'
    exact ⟨h0, h1⟩
  have h01 : (![e₀ (aIdx m), e₀ (bIdx m)] : Fin 2 → Fin (d + 1)) ≠ e01 hd := by
    intro h'
    apply hpat
    right
    have h0 : (e₀ (aIdx m) : ℕ) = 0 := by
      simpa [e01] using congrArg (fun t => (t 0 : ℕ)) h'
    have h1 : (e₀ (bIdx m) : ℕ) = 1 := by
      simpa [e01] using congrArg (fun t => (t 1 : ℕ)) h'
    exact ⟨h0, h1⟩
  rw [if_neg h10, if_neg h01] at this
  exact hu this

omit [NeZero m] in
/-- **The bad base points**: a nonzero coefficient vector vanishes at a uniform padded point with
probability at most `4md/q`. -/
theorem sum_uniform_eval_eq_zero_le {G : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hG : G ≠ 0) :
    ∑ u : Point F (4 * m), uniform (Point F (4 * m)) u * (if G.eval u = 0 then (1 : ℝ) else 0)
      ≤ 4 * m * d / Fintype.card F := by
  have h := card_eval_eq_zero_le hG
  simp only [uniform]
  rw [← Finset.mul_sum, Finset.sum_boole, Fintype.card_fun, Fintype.card_fin]
  push_cast at h ⊢
  rw [inv_mul_eq_div]
  exact h

end LinAB

/-! ## The operator side: the fibre weights -/

section Weights

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The fibre `{αa + βb = c}` parametrized by `a`, for `β ≠ 0`. -/
def fibMap (α β c a : F) : F × F := (a, (c - α * a) * β⁻¹)

omit [Fintype F] [DecidableEq F] in
theorem fibMap_injective (α β c : F) : Function.Injective (fibMap α β c) :=
  fun _ _ h => congrArg Prod.fst h

theorem fiber_eq_image {α β c : F} (hβ : β ≠ 0) :
    (univ.filter fun p : F × F => α * p.1 + β * p.2 = c) = univ.image (fibMap α β c) := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_image, fibMap]
  constructor
  · intro h
    refine ⟨p.1, Prod.ext rfl ?_⟩
    show (c - α * p.1) * β⁻¹ = p.2
    field_simp
    linear_combination -h
  · rintro ⟨a, rfl⟩
    show α * a + β * ((c - α * a) * β⁻¹) = c
    field_simp
    ring

/-- For `β = 0` the combination is a sub-sum of `X`. -/
theorem ordComb_ordXZ_bet_zero {R : Type*} [Ring R] [StarRing R] {X' Z' : F → R}
    (hZ : IsPVMIn Z') (α c : F) :
    ptComb (ordXZ X' Z') α 0 c = fibSumIn X' (fun a => α * a) c := by
  rw [ptComb, fibSumIn]
  have hset : (univ.filter fun p : F × F => α * p.1 + 0 * p.2 = c)
      = (univ.filter fun a => α * a = c) ×ˢ univ := by
    ext p
    simp [Finset.mem_product]
  rw [hset, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ordXZ]
  rw [← Finset.mul_sum, hZ.sum_eq_one, mul_one]

/-- The pairs with `β = 0` number `q`. -/
theorem card_filter_snd_eq_zero :
    (univ.filter fun ab : F × F => ab.2 = 0).card = Fintype.card F := by
  have : (univ.filter fun ab : F × F => ab.2 = 0) = (univ : Finset F) ×ˢ ({0} : Finset F) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
  rw [this, Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] {X' Z' : F → ℬ}

omit [Field F] [DecidableEq F] in
/-- **The weights sum to the outcome's mass**: `∑_{a,b} ‖(S ⊗ X_a Z_b) Φ‖² = ⟨S ⊗ 1⟩`. -/
theorem sum_snorm_sq_ordXZ_eq (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜} (hS : IsStarProjection S)
    (hX : IsPVMIn X') (hZ : IsPVMIn Z') :
    ∑ p : F × F, K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 = K.bornProb S 1 := by
  simp_rw [K.snorm_sq_πA_mul_πB hS, ← hX.sand_eq_gram hZ]
  rw [← K.bornProb_sum_right, hX.sum_sand hZ]

/-- **Pythagoras on the fibre**: for `β ≠ 0` the fibre has one `b` per `a`, and the `X_a` are
orthogonal projections. -/
theorem snorm_sq_ordComb_ordXZ_of_ne (K : BipartiteModel 𝒞 𝒜 ℬ) (S : 𝒜) (hX : IsPVMIn X')
    {α β c : F} (hβ : β ≠ 0) :
    K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') α β c)) ^ 2
      = ∑ p ∈ univ.filter (fun p : F × F => α * p.1 + β * p.2 = c),
          K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 := by
  rw [ptComb, fiber_eq_image hβ, Finset.sum_image fun a _ a' _ h => fibMap_injective α β c h,
    Finset.sum_image fun a _ a' _ h => fibMap_injective α β c h]
  have hrw : K.πA S * K.πB (∑ a, ordXZ X' Z' (fibMap α β c a))
      = ∑ a, K.πB (X' a) * (K.πA S * K.πB (Z' ((c - α * a) * β⁻¹))) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ordXZ, fibMap]
    rw [map_mul, ← mul_assoc, ← mul_assoc, (K.commute S (X' a)).eq]
  rw [hrw, K.snorm_sq_sum_orthogonal' (hX.map K.πB) _ univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [fibMap]
  rw [← mul_assoc, ← (K.commute S (X' a)).eq, mul_assoc, ← map_mul K.πB]

/-- **The fibre weights over `β ≠ 0`, exchanged**: each pair `(a, b)` is counted once for every
`(α, β)` that puts it on the sampled fibre `{αa + βb = v(α, β)}`. -/
theorem sum_filter_snorm_sq_ordComb_eq (K : BipartiteModel 𝒞 𝒜 ℬ) (S : 𝒜) (hX : IsPVMIn X')
    (v : F × F → F) :
    ∑ ab ∈ univ.filter (fun ab : F × F => ¬ ab.2 = 0),
        K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 (v ab))) ^ 2
      = ∑ p : F × F, ∑ ab ∈ univ.filter (fun ab : F × F => ¬ ab.2 = 0),
          (if ab.1 * p.1 + ab.2 * p.2 = v ab then (1 : ℝ) else 0)
            * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [snorm_sq_ordComb_ordXZ_of_ne K S hX (mem_filter.mp hab).2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- **The combination is a contraction**: `‖(S ⊗ B) Φ‖² ≤ ⟨S ⊗ 1⟩` for every `(α, β, c)`. -/
theorem snorm_sq_ordComb_ordXZ_le [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜} (hS : IsStarProjection S)
    (hX : IsPVMIn X') (hZ : IsPVMIn Z') (α β c : F) :
    K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') α β c)) ^ 2 ≤ K.bornProb S 1 := by
  by_cases hβ : β = 0
  · subst hβ
    rw [ordComb_ordXZ_bet_zero hZ]
    have hP := isPVMIn_fibSumIn hX (fun a => α * a)
    rw [K.snorm_sq_prod_proj hS (hP.isStarProjection c)]
    exact bornProb_mono_right K hS.nonneg (hP.le_one c)
  · rw [snorm_sq_ordComb_ordXZ_of_ne K S hX hβ, ← sum_snorm_sq_ordXZ_eq K hS hX hZ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => sq_nonneg _

end Weights

/-! ## Reading a padded point as a base point and a fresh combining pair -/

section Reparam

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

omit [Field F] [DecidableEq F] in
/-- The map `(u₀, α, β) ↦ setAB u₀ α β` is `q²`-to-one. -/
theorem sum_setAB (f : Point F (4 * m) → ℝ) :
    ∑ u₀ : Point F (4 * m), ∑ ab : F × F, f (setAB u₀ ab.1 ab.2)
      = ((Fintype.card F : ℝ) * Fintype.card F) * ∑ u : Point F (4 * m), f u := by
  have h := Equiv.sum_comp abSwap (fun p : Point F (4 * m) × F × F => f p.1)
  simp only [abSwap, Equiv.coe_fn_mk] at h
  rw [← Fintype.sum_prod_type', h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  rw [Finset.mul_sum]

omit [DecidableEq F] in
/-- **The uniform padded point is a uniform base point with a fresh uniform combining pair.** -/
theorem sum_uniform_setAB (f : Point F (4 * m) → ℝ) :
    ∑ u, uniform (Point F (4 * m)) u * f u
      = ∑ u₀, uniform (Point F (4 * m)) u₀
          * ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * f (setAB u₀ ab.1 ab.2) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniform, ← Finset.mul_sum]
  rw [sum_setAB, ← mul_assoc ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹),
    show ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
      * ((Fintype.card F : ℝ) * Fintype.card F) = 1 by field_simp, one_mul]

end Reparam

/-! ## The two averages and the assembly -/

section Good

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **A good base point**: where a non-linear coefficient of `g` does not vanish, the average over
the combining pair `(α, β)` of `‖(S ⊗ B_{α,β}(g(setAB u₀ α β))) Φ‖²` is at most
`(1 + 2d)/q · ⟨S ⊗ 1⟩`: the pairs with `β = 0` contribute `1/q`, and for `β ≠ 0` each weight
`W(a, b)` is counted with the probability, at most `2d/q`, that `(α, β)` puts `(a, b)` on the
sampled fibre. -/
theorem sum_ab_snorm_sq_ordComb_le_of_good {X' Z' : F → ℬ} (hd : 1 ≤ d)
    (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜} (hS : IsStarProjection S) (hX : IsPVMIn X')
    (hZ : IsPVMIn Z') {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    {e₀ : Fin (4 * m) → Fin (d + 1)}
    (hpat : ¬ (((e₀ (aIdx m) : ℕ) = 1 ∧ (e₀ (bIdx m) : ℕ) = 0)
      ∨ ((e₀ (aIdx m) : ℕ) = 0 ∧ (e₀ (bIdx m) : ℕ) = 1)))
    {u₀ : Point F (4 * m)} (hu : (g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m)))).eval u₀ ≠ 0) :
    ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S
          * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 ((pAB g u₀).eval ![ab.1, ab.2]))) ^ 2
      ≤ (1 + 2 * d) / Fintype.card F * K.bornProb S 1 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹ := by positivity
  have hwsum := sum_snorm_sq_ordXZ_eq K hS hX hZ
  have hW0 : 0 ≤ K.bornProb S 1 := by
    rw [← hwsum]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  have hagree : ∀ p : F × F, ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
      * (if ab.1 * p.1 + ab.2 * p.2 = (pAB g u₀).eval ![ab.1, ab.2] then (1 : ℝ) else 0)
      ≤ 2 * d / Fintype.card F := fun p => by
    have h := sum_agree_two_le (pAB_ne_linAB hd hpat hu p.1 p.2).symm
    simpa only [eval_linAB] using h
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ab : F × F => ab.2 = 0)]
  have h0 : ∑ ab ∈ univ.filter (fun ab : F × F => ab.2 = 0),
      ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S
          * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 ((pAB g u₀).eval ![ab.1, ab.2]))) ^ 2
      ≤ 1 / Fintype.card F * K.bornProb S 1 := by
    calc _ ≤ ∑ ab ∈ univ.filter (fun ab : F × F => ab.2 = 0),
          ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * K.bornProb S 1 :=
          Finset.sum_le_sum fun ab _ => mul_le_mul_of_nonneg_left
            (snorm_sq_ordComb_ordXZ_le K hS hX hZ _ _ _) hq0
      _ = 1 / Fintype.card F * K.bornProb S 1 := by
          rw [Finset.sum_const, card_filter_snd_eq_zero, nsmul_eq_mul]
          field_simp
  have h1 : ∑ ab ∈ univ.filter (fun ab : F × F => ¬ ab.2 = 0),
      ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S
          * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 ((pAB g u₀).eval ![ab.1, ab.2]))) ^ 2
      ≤ 2 * d / Fintype.card F * K.bornProb S 1 := by
    rw [← Finset.mul_sum, sum_filter_snorm_sq_ordComb_eq K S hX]
    calc _ ≤ ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * ∑ p : F × F, ∑ ab : F × F,
            (if ab.1 * p.1 + ab.2 * p.2 = (pAB g u₀).eval ![ab.1, ab.2] then (1 : ℝ) else 0)
              * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ab _ _ =>
              mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hq0
      _ = ∑ p : F × F, (∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * (if ab.1 * p.1 + ab.2 * p.2 = (pAB g u₀).eval ![ab.1, ab.2] then (1 : ℝ) else 0))
              * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ab _ => ?_
          ring
      _ ≤ ∑ p : F × F, (2 * d / Fintype.card F)
            * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hagree p) (sq_nonneg _)
      _ = 2 * d / Fintype.card F * K.bornProb S 1 := by rw [← Finset.mul_sum, hwsum]
  calc _ ≤ 1 / Fintype.card F * K.bornProb S 1 + 2 * d / Fintype.card F * K.bornProb S 1 :=
        add_le_add h0 h1
    _ = (1 + 2 * d) / Fintype.card F * K.bornProb S 1 := by ring

variable {X Z : Point F m → F → ℬ}

/-- **A bad outcome carries little of its own weight through `B_u`**: if `g` is not linear in
`(α, β)`, then `E_u ‖(S ⊗ B_u(g(u))) Φ‖² ≤ (1 + 2d + 4md)/q · ⟨S ⊗ 1⟩`, the `4md/q` being the
probability that the witnessing non-linear coefficient vanishes at the base point. -/
theorem sum_uniform_snorm_sq_ordComb_le_of_not_isLinAB (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    {S : 𝒜} (hS : IsStarProjection S) (hX : ∀ x, IsPVMIn (X x))
    (hZ : ∀ z, IsPVMIn (Z z)) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : ¬ IsLinAB g) :
    ∑ u, uniform (Point F (4 * m)) u
        * K.snorm (K.πA S * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
      ≤ (1 + 2 * d + 4 * m * d) / Fintype.card F * K.bornProb S 1 := by
  obtain ⟨e₀, hpat, hcoef⟩ := exists_bad_coef hg
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹ := by positivity
  have hW0 : 0 ≤ K.bornProb S 1 := K.bornProb_nonneg hS.nonneg zero_le_one
  have hη0 : (0 : ℝ) ≤ (1 + 2 * d) / Fintype.card F := by positivity
  rw [sum_uniform_setAB]
  have hinner : ∀ u₀ : Point F (4 * m),
      ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ordComb ordXZ X Z (setAB u₀ ab.1 ab.2)
          (g.eval (setAB u₀ ab.1 ab.2)))) ^ 2
      ≤ ((if (g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m)))).eval u₀ = 0 then (1 : ℝ) else 0)
          + (1 + 2 * d) / Fintype.card F) * K.bornProb S 1 := by
    intro u₀
    have hre : ∀ ab : F × F, ordComb ordXZ X Z (setAB u₀ ab.1 ab.2) (g.eval (setAB u₀ ab.1 ab.2))
        = ptComb (ordXZ (X (xBlk u₀)) (Z (zBlk u₀))) ab.1 ab.2 ((pAB g u₀).eval ![ab.1, ab.2]) :=
      fun ab => by rw [ordComb, xBlk_setAB, zBlk_setAB, alph_setAB, bet_setAB, eval_pAB]
    simp only [hre]
    split_ifs with h0
    · calc _ ≤ ∑ _ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * K.bornProb S 1 :=
            Finset.sum_le_sum fun ab _ => mul_le_mul_of_nonneg_left
              (snorm_sq_ordComb_ordXZ_le K hS (hX _) (hZ _) _ _ _) hq0
        _ = 1 * K.bornProb S 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
            push_cast
            field_simp
        _ ≤ (1 + (1 + 2 * d) / Fintype.card F) * K.bornProb S 1 :=
            mul_le_mul_of_nonneg_right (by linarith) hW0
    · rw [zero_add]
      exact sum_ab_snorm_sq_ordComb_le_of_good hd K hS (hX _) (hZ _) hpat h0
  calc _ ≤ ∑ u₀, uniform (Point F (4 * m)) u₀
        * (((if (g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m)))).eval u₀ = 0 then (1 : ℝ)
          else 0) + (1 + 2 * d) / Fintype.card F) * K.bornProb S 1) :=
        Finset.sum_le_sum fun u₀ _ => mul_le_mul_of_nonneg_left (hinner u₀) (uniform_nonneg _ _)
    _ = (∑ u₀, uniform (Point F (4 * m)) u₀
          * (if (g.coef abSet (patAB (e₀ (aIdx m)) (e₀ (bIdx m)))).eval u₀ = 0 then (1 : ℝ)
            else 0)) * K.bornProb S 1
        + (1 + 2 * d) / Fintype.card F * (∑ u₀, uniform (Point F (4 * m)) u₀)
          * K.bornProb S 1 := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u₀ _ => by ring
    _ ≤ 4 * m * d / Fintype.card F * K.bornProb S 1
        + (1 + 2 * d) / Fintype.card F * 1 * K.bornProb S 1 := by
        rw [sum_uniform_eq_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (sum_uniform_eval_eq_zero_le hcoef) hW0)
          le_rfl
    _ = (1 + 2 * d + 4 * m * d) / Fintype.card F * K.bornProb S 1 := by ring

/-- **`lem:qld-global-linear`, abstract form.** If the global measurement `G` satisfies the
`X_a Z_b` products estimate `∑_g E_u ‖(G_g ⊗ (1 - B_u(g(u)))) Φ‖² ≤ Δ`, then the outcomes that
are not linear in the combining coordinates `(α, β)` have total weight
`W ≤ 2Δ / (1 - 2η)`, `η = (1 + 2d + 4md)/q`: for each of them
`⟨G_g⟩ ≤ 2 ‖(G_g ⊗ B_u) Φ‖² + 2 ‖(G_g ⊗ (1 - B_u)) Φ‖²`, and the first term averages to at most
`2η ⟨G_g⟩`. -/
theorem sum_bad_linear_mass_le (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {Δ : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 ≤ Δ) :
    (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g), K.bornProb (G.op g) 1 ≤ 2 * Δ := by
  have hbad : ∀ g : LowIndDegPoly (F := F) (m := 4 * m) (d := d), ¬ IsLinAB g →
      (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F)) * K.bornProb (G.op g) 1
        ≤ 2 * ∑ u, uniform (Point F (4 * m)) u * K.snorm (K.πA (G.op g)
          * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 := by
    intro g hg
    have hB := sum_uniform_snorm_sq_ordComb_le_of_not_isLinAB hd K (hG.isStarProjection g) hX hZ
      hg
    have hterm : ∀ u : Point F (4 * m), K.bornProb (G.op g) 1
        ≤ 2 * K.snorm (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 := by
      intro u
      have h := snorm_sq_add_le K.toStateModel
        (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u)))
        (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u)))
      rwa [← mul_add, ← map_add,
        show ordComb ordXZ X Z u (g.eval u) + (1 - ordComb ordXZ X Z u (g.eval u))
          = (1 : ℬ) by abel,
        K.snorm_sq_πA_mul_πB (hG.isStarProjection g), star_one, one_mul] at h
    have hw : K.bornProb (G.op g) 1
        = ∑ u, uniform (Point F (4 * m)) u * K.bornProb (G.op g) 1 := by
      rw [← Finset.sum_mul, sum_uniform_eq_one, one_mul]
    have h1 : K.bornProb (G.op g) 1 ≤ ∑ u, uniform (Point F (4 * m)) u
        * (2 * K.snorm (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2) := by
      rw [hw]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hterm u) (uniform_nonneg _ _)
    have h2 : ∑ u, uniform (Point F (4 * m)) u
        * (2 * K.snorm (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2)
        = 2 * ∑ u, uniform (Point F (4 * m)) u
            * K.snorm (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
          + 2 * ∑ u, uniform (Point F (4 * m)) u
            * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith [h1, h2, hB]
  calc (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g), K.bornProb (G.op g) 1
      = ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g),
          (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F)) * K.bornProb (G.op g) 1 :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g), 2 * ∑ u, uniform (Point F (4 * m)) u
          * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 :=
        Finset.sum_le_sum fun g hg => hbad g (mem_filter.mp hg).2
    _ ≤ ∑ g, 2 * ∑ u, uniform (Point F (4 * m)) u
          * K.snorm (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
            mul_nonneg (uniform_nonneg _ _) (sq_nonneg _))
    _ = 2 * ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Δ := by linarith [hprod]

end Good

end MIPRE.QLD

end

end


