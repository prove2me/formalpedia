-- Prove2me | Definitions.hex_ee.hex_fe.Def_NCTSof04
-- name    : NCTSof04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:56:56.09449+00:00
-- url     : https://prove2.me/theorems/eefe89df-3c9b-5d89-9a06-5c01eb08505b
-- title:
--   Measurements and encodings for tailored games
-- statement:
--   A projective measurement with binary vector outcomes has equivalent descriptions in terms of its Fourier observables and projections. The description of a tailored game gives a concrete finite game in these conventions. Pairing, loops and numeric coding support the effective conversion.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Cost/Codable.lean
--   Companion modules in the same revision include MIPRE.Foundations.Measurement, MIPRE.Tailored.Fourier, MIPRE.Tailored.Data.Bridge, MIPRE.Foundations.Cost.Closure, MIPRE.Foundations.Cost.Loops.

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Denumerable
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.Measurement -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Measurements in a `⋆`-algebra

The measurements of the analyses, stated in any `⋆`-algebra rather than in a matrix algebra, so
that the same statements hold in the players' algebras of a bipartite model
(`MIPRE/Foundations/BipartiteModel.lean`).

* `IsPVMIn P`: a projective measurement, self-adjoint idempotents summing to one and mutually
  orthogonal. In a matrix algebra, or any C*-algebra, orthogonality follows from the other three
  (`MIPRE.IsPVM.orthogonal` for matrices); in a general ring it does not, so it is a field.
* `POVMIn X R`: a positive operator valued measure in an ordered `⋆`-algebra, with the fields of
  the matrix `MIPRE.POVM` verbatim, so that a matrix POVM is one (`MIPRE.POVM.toIn`).
* `pvmObs P ε = ∑_a ε a • P a`, the observable of a weighting of the outcomes, a ring
  homomorphism in `ε` for a projective measurement (`IsPVMIn.pvmObs_mul`).

The matrix versions (`MIPRE/Foundations/PVM.lean`, `MIPRE/Foundations/POVMValue.lean`) are these
in `Matrix n n ℂ`.
-/

namespace MIPRE

open Finset

variable {R : Type*} {Λ : Type*}

/-! ## Projective measurements -/

/-- **A projective measurement** in a `⋆`-ring: self-adjoint idempotents, summing to one and
mutually orthogonal. -/
structure IsPVMIn [Ring R] [StarRing R] [Fintype Λ] (P : Λ → R) : Prop where
  /-- Each element is self-adjoint. -/
  star_eq : ∀ a, star (P a) = P a
  /-- Each element is idempotent. -/
  idem : ∀ a, P a * P a = P a
  /-- The elements sum to one. -/
  sum_eq_one : ∑ a, P a = 1
  /-- Distinct elements are orthogonal. -/
  orthogonal : ∀ {a b : Λ}, a ≠ b → P a * P b = 0

namespace IsPVMIn

variable [Ring R] [StarRing R] [Fintype Λ] {P : Λ → R}

theorem isStarProjection (h : IsPVMIn P) (a : Λ) : IsStarProjection (P a) :=
  ⟨h.idem a, h.star_eq a⟩

/-- In a star-ordered ring, the elements of a projective measurement are nonnegative. -/
theorem nonneg [PartialOrder R] [StarOrderedRing R] (h : IsPVMIn P) (a : Λ) : 0 ≤ P a := by
  have : P a = star (P a) * P a := by rw [h.star_eq, h.idem]
  rw [this]
  exact star_mul_self_nonneg _

/-- `P a * P b` is `P a` on the diagonal and zero off it. -/
theorem mul_eq_ite [DecidableEq Λ] (h : IsPVMIn P) (a b : Λ) :
    P a * P b = if a = b then P a else 0 := by
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, h.idem]
  · rw [if_neg hab, h.orthogonal hab]

/-- **Coarse-graining a projective measurement gives a projective measurement.** -/
theorem coarse {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (h : IsPVMIn P) (f : Λ → Λ') :
    IsPVMIn (fun c => ∑ a ∈ univ.filter fun a => f a = c, P a) where
  star_eq c := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun a _ => h.star_eq a
  idem c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem a ha
      (fun a' _ ha' => h.orthogonal ha'.symm)]
    exact h.idem a
  sum_eq_one := by
    rw [Finset.sum_fiberwise (univ : Finset Λ) f P]
    exact h.sum_eq_one
  orthogonal {c c'} hcc' := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun a' ha' => h.orthogonal fun haa' => hcc' ?_
    rw [Finset.mem_filter] at ha ha'
    rw [← ha.2, ← ha'.2, haa']

/-- **The image of a projective measurement under a unital `⋆`-ring homomorphism** is one. -/
theorem map {S F : Type*} [Ring S] [StarRing S] [FunLike F R S] [RingHomClass F R S]
    [StarHomClass F R S] (f : F) (h : IsPVMIn P) : IsPVMIn fun a => f (P a) where
  star_eq a := by rw [← map_star, h.star_eq]
  idem a := by rw [← map_mul, h.idem]
  sum_eq_one := by rw [← map_sum, h.sum_eq_one, map_one]
  orthogonal hab := by rw [← map_mul, h.orthogonal hab, map_zero]

/-! ### The marginals of a projective measurement with a product outcome set -/

section Marginals

variable {B C : Type*} [Fintype B] [Fintype C] {Q : B × C → R}

/-- **The two marginals of a projective measurement multiply to the joint element**: the
off-diagonal terms of the product vanish by orthogonality, and the surviving one is
idempotent. -/
theorem marg_mul_marg (h : IsPVMIn Q) (b : B) (c : C) :
    (∑ b', Q (b', c)) * (∑ c', Q (b, c')) = Q (b, c) := by
  classical
  rw [Finset.sum_mul]
  rw [Finset.sum_eq_single b (fun b' _ hb' => ?_) fun hmem => absurd (Finset.mem_univ b) hmem]
  · rw [Finset.mul_sum,
      Finset.sum_eq_single c (fun c' _ hc' => ?_) fun hmem => absurd (Finset.mem_univ c) hmem]
    · exact h.idem (b, c)
    · exact h.orthogonal fun he => hc' (Prod.mk.injEq .. ▸ he).2.symm
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun c' _ => ?_
    exact h.orthogonal fun he => hb' (Prod.mk.injEq .. ▸ he).1

/-- The other order. -/
theorem marg_mul_marg' (h : IsPVMIn Q) (b : B) (c : C) :
    (∑ c', Q (b, c')) * (∑ b', Q (b', c)) = Q (b, c) := by
  classical
  rw [Finset.sum_mul]
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) fun hmem => absurd (Finset.mem_univ c) hmem]
  · rw [Finset.mul_sum,
      Finset.sum_eq_single b (fun b' _ hb' => ?_) fun hmem => absurd (Finset.mem_univ b) hmem]
    · exact h.idem (b, c)
    · exact h.orthogonal fun he => hb' (Prod.mk.injEq .. ▸ he).1.symm
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    exact h.orthogonal fun he => hc' (Prod.mk.injEq .. ▸ he).2

theorem sum_marg_left (h : IsPVMIn Q) : ∑ b, (∑ c, Q (b, c)) = 1 := by
  rw [← Fintype.sum_prod_type]
  exact h.sum_eq_one

theorem sum_marg_right (h : IsPVMIn Q) : ∑ c, (∑ b, Q (b, c)) = 1 := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact h.sum_eq_one

/-- The marginal forgetting the second outcome is projective. -/
theorem marg_left (h : IsPVMIn Q) : IsPVMIn fun b => ∑ c, Q (b, c) where
  star_eq b := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun c _ => h.star_eq (b, c)
  idem b := by
    classical
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c (fun c' _ hc' => ?_)
      fun hmem => absurd (Finset.mem_univ c) hmem]
    · exact h.idem (b, c)
    · exact h.orthogonal fun he => hc' (Prod.mk.injEq .. ▸ he).2.symm
  sum_eq_one := h.sum_marg_left
  orthogonal {b b'} hbb' := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun c' _ => h.orthogonal fun he => hbb' (Prod.mk.injEq .. ▸ he).1

/-- The marginal forgetting the first outcome is projective. -/
theorem marg_right (h : IsPVMIn Q) : IsPVMIn fun c => ∑ b, Q (b, c) where
  star_eq c := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun b _ => h.star_eq (b, c)
  idem c := by
    classical
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single b (fun b' _ hb' => ?_)
      fun hmem => absurd (Finset.mem_univ b) hmem]
    · exact h.idem (b, c)
    · exact h.orthogonal fun he => hb' (Prod.mk.injEq .. ▸ he).1.symm
  sum_eq_one := h.sum_marg_right
  orthogonal {c c'} hcc' := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun b' _ => h.orthogonal fun he => hcc' (Prod.mk.injEq .. ▸ he).2

end Marginals

end IsPVMIn

/-! ## The observable of a weighting -/

/-- `∑_a ε a • P a`, the operator a weighting of a measurement's outcomes defines. -/
def pvmObs [Fintype Λ] [AddCommMonoid R] [Module ℂ R] (P : Λ → R) (ε : Λ → ℂ) : R :=
  ∑ a, ε a • P a

section Obs

variable [Ring R] [StarRing R] [Algebra ℂ R] [Fintype Λ] {P : Λ → R}

/-- **`pvmObs P` is multiplicative** for a projective measurement. -/
theorem IsPVMIn.pvmObs_mul (h : IsPVMIn P) (ε δ : Λ → ℂ) :
    pvmObs P ε * pvmObs P δ = pvmObs P (ε * δ) := by
  classical
  have step : ∀ a : Λ, (ε a • P a) * pvmObs P δ = ((ε * δ) a) • P a := by
    intro a
    rw [pvmObs, Finset.mul_sum, Finset.sum_eq_single a]
    · rw [smul_mul_smul_comm, h.idem]
      rfl
    · intro b _ hb
      rw [smul_mul_smul_comm, h.orthogonal (Ne.symm hb), smul_zero]
    · intro hna
      exact absurd (Finset.mem_univ a) hna
  rw [pvmObs, Finset.sum_mul, Finset.sum_congr rfl fun a (_ : a ∈ univ) => step a, pvmObs]

theorem IsPVMIn.pvmObs_const (h : IsPVMIn P) (c : ℂ) : pvmObs P (fun _ => c) = c • (1 : R) := by
  rw [pvmObs, ← Finset.smul_sum, h.sum_eq_one]

theorem IsPVMIn.pvmObs_one (h : IsPVMIn P) : pvmObs P 1 = (1 : R) := by
  rw [show (1 : Λ → ℂ) = fun _ => (1 : ℂ) from rfl, h.pvmObs_const, one_smul]

theorem IsPVMIn.star_pvmObs [StarModule ℂ R] (h : IsPVMIn P) (ε : Λ → ℂ) :
    star (pvmObs P ε) = pvmObs P (star ε) := by
  rw [pvmObs, pvmObs, star_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [star_smul, h.star_eq]; rfl

/-- A real weighting gives a self-adjoint operator. -/
theorem IsPVMIn.pvmObs_star_eq [StarModule ℂ R] (h : IsPVMIn P) {ε : Λ → ℂ}
    (hε : ∀ a, star (ε a) = ε a) :
    star (pvmObs P ε) = pvmObs P ε := by
  rw [h.star_pvmObs]
  congr 1
  funext a
  exact hε a

/-- A weighting squaring to one pointwise gives an operator squaring to one. -/
theorem IsPVMIn.pvmObs_mul_self (h : IsPVMIn P) {ε : Λ → ℂ} (hε : ∀ a, ε a * ε a = 1) :
    pvmObs P ε * pvmObs P ε = 1 := by
  rw [h.pvmObs_mul, show ε * ε = 1 from funext fun a => hε a]
  exact h.pvmObs_one

/-- Two weightings of the *same* measurement commute. -/
theorem IsPVMIn.pvmObs_comm (h : IsPVMIn P) (ε δ : Λ → ℂ) :
    pvmObs P ε * pvmObs P δ = pvmObs P δ * pvmObs P ε := by
  rw [h.pvmObs_mul, h.pvmObs_mul, mul_comm]

/-- Three weightings whose pointwise product is the constant `s` multiply to `s • 1`
**exactly**. -/
theorem IsPVMIn.pvmObs_mul_mul (h : IsPVMIn P) {ε δ η : Λ → ℂ} {s : ℂ}
    (hs : ∀ a, ε a * δ a * η a = s) :
    pvmObs P ε * pvmObs P δ * pvmObs P η = s • (1 : R) := by
  rw [h.pvmObs_mul, h.pvmObs_mul, show ε * δ * η = fun _ => s from funext fun a => hs a]
  exact h.pvmObs_const s

end Obs

/-! ## Positive operator valued measures -/

/-- **A positive operator valued measure** in an ordered `⋆`-ring, with outcomes `X`: the fields
of the matrix `MIPRE.POVM`. -/
structure POVMIn (X : Type*) (R : Type*) [Fintype X] [Ring R] [StarRing R] [PartialOrder R] where
  /-- The measurement operators, one for each outcome. -/
  mats : X → selfAdjoint R
  /-- Each measurement operator is nonnegative. -/
  nonneg : ∀ x, 0 ≤ mats x
  /-- The measurement operators sum to one. -/
  normalized : ∑ x, mats x = 1

namespace POVMIn

variable {X : Type*} [Fintype X] [Ring R] [StarRing R] [PartialOrder R]

/-- The measurement operator of an outcome, as an element of `R`. -/
def op (M : POVMIn X R) (x : X) : R := (M.mats x : R)

/-- **A POVM is determined by its operators**; the other fields are propositions. -/
theorem ext' {M N : POVMIn X R} (h : ∀ x, M.op x = N.op x) : M = N := by
  obtain ⟨m, _, _⟩ := M
  obtain ⟨n, _, _⟩ := N
  obtain rfl : m = n := funext fun x => Subtype.ext (h x)
  rfl

theorem star_op (M : POVMIn X R) (x : X) : star (M.op x) = M.op x := (M.mats x).2

theorem sum_op (M : POVMIn X R) : ∑ x, M.op x = 1 := by
  rw [show (∑ x, M.op x) = ((∑ x, M.mats x : selfAdjoint R) : R) from
    (AddSubmonoidClass.coe_finsetSum _ _).symm, M.normalized]
  rfl

theorem op_nonneg (M : POVMIn X R) (x : X) : 0 ≤ M.op x := Subtype.coe_le_coe.mpr (M.nonneg x)

/-- Each measurement operator is at most one. -/
theorem op_le_one [StarOrderedRing R] (M : POVMIn X R) (x : X) : M.op x ≤ 1 := by
  rw [← M.sum_op]
  exact Finset.single_le_sum (fun y _ => M.op_nonneg y) (Finset.mem_univ x)

/-- **The coarse-graining of a POVM along a map of outcomes**: each new outcome gets the sum of
the operators of its fibre. -/
def map [StarOrderedRing R] {Y : Type*} [Fintype Y] [DecidableEq Y] (f : X → Y)
    (M : POVMIn X R) : POVMIn Y R where
  mats y := ∑ x ∈ Finset.univ.filter (fun x => f x = y), M.mats x
  nonneg y := by
    have h : (0 : R) ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = y), (M.mats x : R) :=
      Finset.sum_nonneg fun x _ => M.op_nonneg x
    rw [← AddSubmonoidClass.coe_finsetSum] at h
    exact Subtype.coe_le_coe.mp h
  normalized := (Finset.sum_fiberwise Finset.univ f M.mats).trans M.normalized

theorem map_op [StarOrderedRing R] {Y : Type*} [Fintype Y] [DecidableEq Y] (f : X → Y)
    (M : POVMIn X R) (y : Y) :
    (M.map f).op y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), M.op x :=
  AddSubmonoidClass.coe_finsetSum _ _

/-- **The marginal of a jointly coarse-grained POVM is the coarse-graining of one component**:
the fibres of `(f, g)` over `{b} × C` partition the fibre of `f` over `b`. -/
theorem sum_op_map_prod [StarOrderedRing R] {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : POVMIn X R) (f : X → B) (g : X → C) (b : B) :
    ∑ c, (M.map fun a => (f a, g a)).op (b, c) = (M.map f).op b := by
  classical
  simp only [map_op, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, Finset.sum_eq_single (g a) (fun c _ hc => if_neg fun he => hc (by
      rw [← (Prod.mk.injEq .. ▸ he : f a = b ∧ g a = c).2]))
      fun hmem => absurd (Finset.mem_univ (g a)) hmem, if_pos (by rw [h])]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => if_neg fun he => h (Prod.mk.injEq .. ▸ he).1

/-- The other marginal. -/
theorem sum_op_map_prod' [StarOrderedRing R] {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : POVMIn X R) (f : X → B) (g : X → C) (c : C) :
    ∑ b, (M.map fun a => (f a, g a)).op (b, c) = (M.map g).op c := by
  classical
  simp only [map_op, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = c
  · rw [if_pos h, Finset.sum_eq_single (f a) (fun b _ hb => if_neg fun he => hb (by
      rw [← (Prod.mk.injEq .. ▸ he : f a = b ∧ g a = c).1]))
      fun hmem => absurd (Finset.mem_univ (f a)) hmem, if_pos (by rw [h])]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b _ => if_neg fun he => h (Prod.mk.injEq .. ▸ he).2

end POVMIn

end MIPRE

end

/- MIPRE.Tailored.Fourier -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The three forms of a projective measurement with outcomes in `F₂^k`

Paper II, §2.1 (II:972–1006) and §3.4 (II:2887–2982). A projective measurement with outcomes in
`F₂^k` can be given in three forms that carry the same data (II:988):

* the *projective form*, projections `P_a` summing to one, for `a ∈ F₂^k`;
* the *observable form*, `k` commuting involutions `U i`;
* the *representation form*, the homomorphism `α ↦ U^α = ∏_i (U i)^{α_i}` on `F₂^k`.

The passage from the observable form to the projective form is the Fourier transform
`P_a = ∏_i (1 + (-1)^{a_i} U i) / 2` (`MIPRE.Tailored.fourierProj`, defined with the tailored
games in `MIPRE.Tailored.Game`). This file proves, in any complex `⋆`-algebra:

* `isPVMIn_fourierProj`: the Fourier transform of commuting self-adjoint involutions is a
  projective measurement, by induction on `k` from the case of one involution
  (`isPVMIn_fourierFactor`) and products of commuting measurements (`IsPVMIn.prod_of_commute`);
* `mul_fourierProj`, `obsChar_mul_fourierProj`: `P_a` lies in the `(-1)^{a_i}`-eigenspace of
  `U i`, and in the `(-1)^{⟨α, a⟩}`-eigenspace of `U^α`;
* `pvmObs_fourierProj_bit`, `pvmObs_fourierProj_dotBit`: the inverse transforms,
  `U i = ∑_a (-1)^{a_i} P_a` and `U^α = ∑_a (-1)^{⟨α, a⟩} P_a` (II:982);
* `Commute.fourierProj_right`: whatever commutes with the observables commutes with the
  projections, so a strategy commuting along edges in observable form does so in projective
  form (II:1124);
* `isDiag_fourierProj`: diagonal observables have diagonal projections (II:996);
* `pvmObs_coarse_affine`: *affine data processing* (Claim II:2918) — the observable of the
  coarse-graining along `a ↦ c + ⟨α, a⟩` is `(-1)^c U^α`; with `IsPVMIn.coarse`, the diagonal
  data processing of Claim II:2902 is `isDiag_coarse`.
-/

namespace MIPRE.Tailored

open Finset

/-! ## `⟨α, a⟩` over `F₂` -/

/-- The inner product `⟨α, a⟩ = ∑_i α_i a_i` over `F₂`. -/
def dotBit {k : ℕ} (α a : Fin k → Bool) : Bool :=
  (List.finRange k).foldr (fun i acc => xor (α i && a i) acc) false

@[simp] theorem dotBit_zero (α a : Fin 0 → Bool) : dotBit α a = false := by
  simp [dotBit]

theorem dotBit_succ {k : ℕ} (α a : Fin (k + 1) → Bool) :
    dotBit α a = xor (α 0 && a 0) (dotBit (fun i => α i.succ) fun i => a i.succ) := by
  simp only [dotBit, List.finRange_succ, List.foldr_cons, List.foldr_map]

section Ring

variable {R : Type*} [Ring R] {k : ℕ}

/-- The representation form `U^α = ∏_i (U i)^{α_i}` of a family of commuting involutions. -/
def obsChar (U : Fin k → R) (α : Fin k → Bool) : R :=
  ((List.finRange k).map fun i => if α i then U i else 1).prod

@[simp] theorem obsChar_zero (U : Fin 0 → R) (α : Fin 0 → Bool) : obsChar U α = 1 := by
  simp [obsChar]

theorem obsChar_succ (U : Fin (k + 1) → R) (α : Fin (k + 1) → Bool) :
    obsChar U α = (if α 0 then U 0 else 1) * obsChar (fun i => U i.succ) fun i => α i.succ := by
  simp only [obsChar, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
  rfl

theorem _root_.Commute.obsChar_right {x : R} {U : Fin k → R} (h : ∀ i, Commute x (U i))
    (α : Fin k → Bool) : Commute x (obsChar U α) := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  split_ifs
  · exact h i
  · exact Commute.one_right x

variable [StarRing R]

/-- **Products of commuting projective measurements**: if every element of `P` commutes with
every element of `Q`, then `(a, b) ↦ P a * Q b` is a projective measurement. -/
theorem _root_.MIPRE.IsPVMIn.prod_of_commute {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] {P : Λ → R}
    {Q : Λ' → R} (hP : IsPVMIn P) (hQ : IsPVMIn Q) (hc : ∀ a b, Commute (P a) (Q b)) :
    IsPVMIn fun p : Λ × Λ' => P p.1 * Q p.2 where
  star_eq p := by rw [star_mul, hP.star_eq, hQ.star_eq, (hc p.1 p.2).eq]
  idem p := by
    rw [(hc p.1 p.2).symm.mul_mul_mul_comm, hP.idem, hQ.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one]
    exact hP.sum_eq_one
  orthogonal {p q} hpq := by
    rw [(hc q.1 p.2).symm.mul_mul_mul_comm]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      rw [hQ.orthogonal h2, mul_zero]
    · rw [hP.orthogonal h1, zero_mul]

end Ring

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-! ## One involution -/

theorem fourierFactor_def (u : R) (b : Bool) :
    fourierFactor u b = (1 / 2 : ℂ) • (1 + bitSign b • u) := rfl

theorem fourierFactor_false_add_true (u : R) :
    fourierFactor u false + fourierFactor u true = 1 := by
  simp only [fourierFactor, bitSign_false, bitSign_true]
  module

theorem fourierFactor_mul_self {u : R} (hu : u * u = 1) (b : Bool) :
    fourierFactor u b * fourierFactor u b = fourierFactor u b := by
  simp only [fourierFactor, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hu]
  cases b <;> simp only [bitSign_false, bitSign_true] <;> module

theorem fourierFactor_mul_of_ne {u : R} (hu : u * u = 1) {b c : Bool} (h : b ≠ c) :
    fourierFactor u b * fourierFactor u c = 0 := by
  simp only [fourierFactor, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hu]
  cases b <;> cases c
  · exact absurd rfl h
  · simp only [bitSign_false, bitSign_true]; module
  · simp only [bitSign_false, bitSign_true]; module
  · exact absurd rfl h

/-- `u` acts on the range of `(1 + (-1)^b u)/2` as `(-1)^b`. -/
theorem mul_fourierFactor {u : R} (hu : u * u = 1) (b : Bool) :
    u * fourierFactor u b = bitSign b • fourierFactor u b := by
  simp only [fourierFactor, mul_smul_comm, mul_add, mul_one, hu]
  cases b <;> simp only [bitSign_false, bitSign_true] <;> module

theorem _root_.Commute.fourierFactor_right {x u : R} (h : Commute x u) (b : Bool) :
    Commute x (fourierFactor u b) :=
  ((Commute.one_right x).add_right (h.smul_right _)).smul_right _

section Star

variable [StarRing R] [StarModule ℂ R]

theorem star_fourierFactor {u : R} (hu : star u = u) (b : Bool) :
    star (fourierFactor u b) = fourierFactor u b := by
  simp [fourierFactor, hu]

/-- **One involution is a projective measurement with two outcomes.** -/
theorem isPVMIn_fourierFactor {u : R} (hu : u * u = 1) (hsa : star u = u) :
    IsPVMIn (fourierFactor u) where
  star_eq b := star_fourierFactor hsa b
  idem b := fourierFactor_mul_self hu b
  sum_eq_one := by
    rw [Fintype.sum_bool, add_comm]
    exact fourierFactor_false_add_true u
  orthogonal h := fourierFactor_mul_of_ne hu h

end Star

/-! ## The Fourier transform -/

@[simp] theorem fourierProj_zero (U : Fin 0 → R) (a : Fin 0 → Bool) : fourierProj U a = 1 := by
  simp [fourierProj]

theorem fourierProj_succ {k : ℕ} (U : Fin (k + 1) → R) (a : Fin (k + 1) → Bool) :
    fourierProj U a =
      fourierFactor (U 0) (a 0) * fourierProj (fun i => U i.succ) fun i => a i.succ := by
  simp only [fourierProj, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
  rfl

variable {k : ℕ}

/-- **Whatever commutes with the observables commutes with the projections.** -/
theorem _root_.Commute.fourierProj_right {x : R} {U : Fin k → R} (h : ∀ i, Commute x (U i))
    (a : Fin k → Bool) : Commute x (fourierProj U a) := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact (h i).fourierFactor_right _

/-- **Observables commuting across two families give projections commuting across them**: a
strategy commuting along an edge in observable form does so in projective form (II:1124). -/
theorem _root_.Commute.fourierProj_fourierProj {k' : ℕ} {U : Fin k → R} {V : Fin k' → R}
    (h : ∀ i j, Commute (U i) (V j)) (a : Fin k → Bool) (b : Fin k' → Bool) :
    Commute (fourierProj U a) (fourierProj V b) :=
  Commute.fourierProj_right (fun j => (Commute.fourierProj_right (fun i => (h i j).symm) a).symm) b

/-- **`P_a` lies in the `(-1)^{a_i}`-eigenspace of `U i`.** -/
theorem mul_fourierProj {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hcomm : ∀ i j, Commute (U i) (U j)) (i : Fin k) (a : Fin k → Bool) :
    U i * fourierProj U a = bitSign (a i) • fourierProj U a := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [fourierProj_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← mul_assoc, mul_fourierFactor (hinv 0), smul_mul_assoc]
    · have h' := ih (fun i => hinv i.succ) (fun i j => hcomm i.succ j.succ) j fun i => a i.succ
      rw [← mul_assoc, ((hcomm j.succ 0).fourierFactor_right (a 0)).eq, mul_assoc, h',
        mul_smul_comm]

/-- **`P_a` lies in the `(-1)^{⟨α, a⟩}`-eigenspace of `U^α`.** -/
theorem obsChar_mul_fourierProj {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hcomm : ∀ i j, Commute (U i) (U j)) (α a : Fin k → Bool) :
    obsChar U α * fourierProj U a = bitSign (dotBit α a) • fourierProj U a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := ih (fun i => hinv i.succ) (fun i j => hcomm i.succ j.succ) (fun i => α i.succ)
      fun i => a i.succ
    have hc : Commute (obsChar (fun i => U i.succ) fun i => α i.succ)
        (fourierFactor (U 0) (a 0)) :=
      (Commute.obsChar_right (fun i => ((hcomm i.succ 0).fourierFactor_right (a 0)).symm) _).symm
    rw [obsChar_succ, fourierProj_succ, dotBit_succ, bitSign_xor, mul_assoc,
      ← mul_assoc (obsChar _ _), hc.eq, mul_assoc, h', mul_smul_comm, mul_smul_comm,
      ← mul_assoc]
    by_cases hα : α 0 = true
    · rw [if_pos hα, mul_fourierFactor (hinv 0), hα, Bool.true_and, smul_mul_assoc, smul_smul,
        mul_comm]
    · rw [if_neg hα, one_mul]
      rw [Bool.not_eq_true] at hα
      rw [hα, Bool.false_and, bitSign_false, one_mul]

/-! ## The Fourier transform is a projective measurement -/

section Star

variable [StarRing R] [StarModule ℂ R]

/-- **The Fourier transform of commuting self-adjoint involutions is a projective
measurement** (II:974): the projective form of the measurement whose observable form is
`U`. -/
theorem isPVMIn_fourierProj {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hsa : ∀ i, star (U i) = U i) (hcomm : ∀ i j, Commute (U i) (U j)) :
    IsPVMIn (fourierProj U) := by
  induction k with
  | zero =>
    refine ⟨fun a => by simp, fun a => by simp, ?_, fun {a b} h => absurd (Subsingleton.elim a b) h⟩
    simp
  | succ k ih =>
    have hP := isPVMIn_fourierFactor (hinv 0) (hsa 0)
    have hQ := ih (fun i => hinv i.succ) (fun i => hsa i.succ) fun i j => hcomm i.succ j.succ
    have hPQ := hP.prod_of_commute hQ fun b a =>
      Commute.fourierProj_right (fun i => ((hcomm i.succ 0).fourierFactor_right b).symm) a
    -- reindex along `F₂^{k+1} ≃ F₂ × F₂^k`
    let e := (Fin.consEquiv fun _ : Fin (k + 1) => Bool).symm
    have hre : IsPVMIn fun a : Fin (k + 1) → Bool =>
        fourierFactor (U 0) (e a).1 * fourierProj (fun i => U i.succ) (e a).2 :=
      { star_eq := fun a => hPQ.star_eq (e a)
        idem := fun a => hPQ.idem (e a)
        sum_eq_one := by
          rw [← hPQ.sum_eq_one]
          exact e.sum_comp fun p => fourierFactor (U 0) p.1 * fourierProj (fun i => U i.succ) p.2
        orthogonal := fun h => hPQ.orthogonal fun h' => h (e.injective h') }
    convert hre using 1
    funext a
    rw [fourierProj_succ]
    rfl

/-- **The inverse Fourier transform, in observable form**: `U i = ∑_a (-1)^{a_i} P_a`
(II:982). -/
theorem pvmObs_fourierProj_bit {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hsa : ∀ i, star (U i) = U i) (hcomm : ∀ i j, Commute (U i) (U j)) (i : Fin k) :
    pvmObs (fourierProj U) (fun a => bitSign (a i)) = U i := by
  unfold pvmObs
  simp_rw [← mul_fourierProj hinv hcomm i]
  rw [← Finset.mul_sum, (isPVMIn_fourierProj hinv hsa hcomm).sum_eq_one, mul_one]

/-- **The inverse Fourier transform, in representation form**: `U^α = ∑_a (-1)^{⟨α, a⟩} P_a`
(II:982). -/
theorem pvmObs_fourierProj_dotBit {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hsa : ∀ i, star (U i) = U i) (hcomm : ∀ i j, Commute (U i) (U j)) (α : Fin k → Bool) :
    pvmObs (fourierProj U) (fun a => bitSign (dotBit α a)) = obsChar U α := by
  unfold pvmObs
  simp_rw [← obsChar_mul_fourierProj hinv hcomm α]
  rw [← Finset.mul_sum, (isPVMIn_fourierProj hinv hsa hcomm).sum_eq_one, mul_one]

/-- **Affine data processing** (Claim II:2918): coarse-graining the Fourier transform of `U`
along the affine map `a ↦ c + ⟨α, a⟩` gives the measurement whose observable is
`(-1)^c U^α`. -/
theorem pvmObs_coarse_affine {U : Fin k → R} (hinv : ∀ i, U i * U i = 1)
    (hsa : ∀ i, star (U i) = U i) (hcomm : ∀ i j, Commute (U i) (U j)) (α : Fin k → Bool)
    (c : Bool) :
    pvmObs (fun b : Bool => ∑ a ∈ univ.filter fun a => xor c (dotBit α a) = b, fourierProj U a)
      bitSign = bitSign c • obsChar U α := by
  rw [← pvmObs_fourierProj_dotBit hinv hsa hcomm α]
  unfold pvmObs
  simp_rw [Finset.smul_sum]
  have hfib : ∀ b : Bool,
      (∑ a ∈ univ.filter fun a => xor c (dotBit α a) = b, bitSign b • fourierProj U a) =
        ∑ a ∈ univ.filter fun a => xor c (dotBit α a) = b,
          bitSign (xor c (dotBit α a)) • fourierProj U a :=
    fun b => Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl fun b _ => hfib b,
    Finset.sum_fiberwise univ (fun a => xor c (dotBit α a))
      fun a => bitSign (xor c (dotBit α a)) • fourierProj U a]
  simp only [bitSign_xor, mul_smul]

end Star

end Algebra

/-! ## Diagonal measurements -/

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- A product of diagonal matrices is diagonal. -/
theorem isDiag_mul {A B : Matrix n n ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

/-- **Diagonal observables have diagonal projections** (II:996). -/
theorem isDiag_fourierProj {U : Fin k → Matrix n n ℂ} (h : ∀ i, (U i).IsDiag)
    (a : Fin k → Bool) : (fourierProj U a).IsDiag := by
  unfold fourierProj
  induction (List.finRange k) with
  | nil => exact Matrix.isDiag_one
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact isDiag_mul ((Matrix.isDiag_one.add ((h i).smul _)).smul _) ih

omit [Fintype n] [DecidableEq n] in
/-- **Diagonal data processing** (Claim II:2902): coarse-graining a diagonal measurement gives a
diagonal measurement. -/
theorem isDiag_coarse {Λ Λ' : Type*} [Fintype Λ] [DecidableEq Λ'] {P : Λ → Matrix n n ℂ}
    (h : ∀ a, (P a).IsDiag) (f : Λ → Λ') (b : Λ') :
    (∑ a ∈ univ.filter fun a => f a = b, P a).IsDiag := by
  classical
  induction (univ.filter fun a => f a = b) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

end Diagonal

end MIPRE.Tailored

end

/- MIPRE.Tailored.Data.Bridge -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Tailored game descriptions, read as games of the foundations

`MIPRE/TailoredGameValue.lean` states `TMIP* = RE` in the self-contained vocabulary of
`MIPRE.HaltingGameValue`: its games are `HaltingGameValue.SynchronousGame`s, its value the
synchronous value `HaltingGameValue.gameValue`, and its strategies the permutation strategies
`TailoredGameValue.PermStrategy`. This file reads them in the foundations, where the quantum value
`MIPRE.quantumValue` lives, as `MIPRE/Foundations/GameDescription.lean` does for
`HaltingGameValue.GameData`.

* `HaltingGameValue.SynchronousGame.toMIPRE`: a synchronous game of the self-contained vocabulary,
  as a `MIPRE.SynchronousGame` — the same fields — and `gameValue_eq_syncValue`,
  `gameValue_le_quantumValue`: its synchronous value is `MIPRE.syncValue` of it, and is at most its
  quantum value. The strategy repackagings are `GameDescription.lean`'s, for any game.
* `TailoredGameData.syncGame`, `TailoredGameData.game`: a tailored game description read so.
* `PermStrategy.toSync`: a permutation strategy of a description is a synchronous strategy of it,
  with the same value. Its measurements are the Fourier transforms of commuting self-adjoint
  involutions — the observables are signed permutation matrices, so self-adjoint once involutive
  (`IsSignedPerm.isHermitian`) — hence projective (`isPVMIn_fourierProj`).
* `HasPerfectZPC.gameValue_eq_one`, `HasPerfectZPC.quantumValue_eq_one`: a perfect ZPC strategy
  gives synchronous and quantum value `1`.
-/

namespace HaltingGameValue.SynchronousGame

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] (G : SynchronousGame X A)

/-- The same game, as a `MIPRE.SynchronousGame`. -/
noncomputable def toMIPRE : MIPRE.SynchronousGame X A where
  μ := G.μ
  μ_nonneg := G.μ_nonneg
  μ_sum_one := G.μ_sum_one
  D := G.D
  synchronous := G.synchronous

/-- A synchronous strategy of the self-contained vocabulary, as one of the foundations: the same
dimension and operators. -/
noncomputable def toSyncStrategy (S : SyncStrategy G) : MIPRE.SyncStrategy G.toMIPRE where
  d := S.d
  d_pos := S.d_pos
  P :=
    { M := fun x a => ((S.povm x).mats a).val
      selfAdjoint := fun x a => selfAdjoint.mem_iff.mp ((S.povm x).mats a).property
      projective := S.projective
      normalized := fun x => by
        have h := congrArg Subtype.val (S.povm x).normalized
        rwa [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_one] at h }

/-- A synchronous strategy of the foundations, in the self-contained vocabulary. -/
noncomputable def ofSyncStrategy (S : MIPRE.SyncStrategy G.toMIPRE) : SyncStrategy G where
  d := S.d
  d_pos := S.d_pos
  povm x :=
    { mats := (S.povm x).mats
      nonneg := (S.povm x).nonneg
      normalized := (S.povm x).normalized }
  projective x a := S.P.projective x a

theorem value_toSyncStrategy (S : SyncStrategy G) :
    (G.toSyncStrategy S).value = strategyValue G S := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

theorem strategyValue_ofSyncStrategy (S : MIPRE.SyncStrategy G.toMIPRE) :
    strategyValue G (G.ofSyncStrategy S) = S.value := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

theorem strategyValue_nonneg (S : SyncStrategy G) : 0 ≤ strategyValue G S := by
  rw [← value_toSyncStrategy]
  exact (G.toSyncStrategy S).value_nonneg

theorem strategyValue_le_one (S : SyncStrategy G) : strategyValue G S ≤ 1 := by
  rw [← value_toSyncStrategy]
  exact (G.toSyncStrategy S).value_le_one

theorem bddAbove_range_strategyValue :
    BddAbove (Set.range fun S : SyncStrategy G => strategyValue G S) :=
  ⟨1, by rintro r ⟨S, rfl⟩; exact G.strategyValue_le_one S⟩

theorem gameValue_nonneg : 0 ≤ gameValue G :=
  Real.iSup_nonneg fun S => G.strategyValue_nonneg S

/-- **The two synchronous values agree.** -/
theorem gameValue_eq_syncValue : gameValue G = MIPRE.syncValue G.toMIPRE := by
  apply le_antisymm
  · refine Real.iSup_le (fun S => ?_) (MIPRE.syncValue_nonneg _)
    rw [← G.value_toSyncStrategy S]
    exact le_ciSup (MIPRE.SyncStrategy.bddAbove_range_value _) (G.toSyncStrategy S)
  · refine Real.iSup_le (fun S => ?_) G.gameValue_nonneg
    rw [← G.strategyValue_ofSyncStrategy S]
    exact le_ciSup G.bddAbove_range_strategyValue (G.ofSyncStrategy S)

/-- **The synchronous value is at most the quantum value** (`lem:sync-le-valstar`). -/
theorem gameValue_le_quantumValue : gameValue G ≤ MIPRE.quantumValue G.toMIPRE.toGame := by
  rw [G.gameValue_eq_syncValue]
  exact MIPRE.syncValue_le_quantumValue _

end HaltingGameValue.SynchronousGame

namespace TailoredGameValue

open HaltingGameValue

/-- The signed permutation matrices of the self-contained statement are the library's. -/
theorem signedPermMatrix_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool) :
    signedPermMatrix σ s = MIPRE.Tailored.signedPermMatrix σ s := rfl

namespace TailoredGameData

variable (g : TailoredGameData)

/-- A tailored game description, as a synchronous game of the foundations. -/
noncomputable abbrev syncGame : MIPRE.SynchronousGame (Fin (g.nV + 1)) (Fin g.ansLen → Bool) :=
  g.toGame.toMIPRE

/-- A tailored game description, as a two-player game of the foundations. -/
noncomputable abbrev game :
    MIPRE.Game (Fin (g.nV + 1)) (Fin (g.nV + 1)) (Fin g.ansLen → Bool) (Fin g.ansLen → Bool) :=
  g.syncGame.toGame

theorem gameValue_le_quantumValue : gameValue g.toGame ≤ MIPRE.quantumValue g.game :=
  g.toGame.gameValue_le_quantumValue

end TailoredGameData

namespace PermStrategy

variable {g : TailoredGameData} (S : PermStrategy g)

/-- The measurements are the library's Fourier transforms of the observables. -/
theorem proj_eq (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    S.proj x a = MIPRE.Tailored.fourierProj (S.U x) a := rfl

/-- The observables are self-adjoint: involutive signed permutation matrices. -/
theorem star_U (x : Fin (g.nV + 1)) (i : Fin g.ansLen) : star (S.U x i) = S.U x i := by
  obtain ⟨σ, s, h⟩ := S.signedPerm x i
  have hM : MIPRE.Tailored.IsSignedPerm (S.U x i) := ⟨σ, s, h⟩
  exact (hM.isHermitian (S.invol x i)).eq

/-- The measurements are projective. -/
theorem isPVMIn_proj (x : Fin (g.nV + 1)) : MIPRE.IsPVMIn (S.proj x) := by
  have h : S.proj x = MIPRE.Tailored.fourierProj (S.U x) := funext (S.proj_eq x)
  rw [h]
  exact MIPRE.Tailored.isPVMIn_fourierProj (S.invol x) (S.star_U x) (fun i j => S.comm x i j)

/-- **A permutation strategy is a synchronous strategy**, with the same dimension and the Fourier
transforms as its measurements. -/
noncomputable def toSync : MIPRE.SyncStrategy g.syncGame where
  d := S.m
  d_pos := S.m_pos
  P :=
    { M := S.proj
      selfAdjoint := fun x a => (S.isPVMIn_proj x).star_eq a
      projective := fun x a => (S.isPVMIn_proj x).idem a
      normalized := fun x => (S.isPVMIn_proj x).sum_eq_one }

/-- **It has the same value.** -/
theorem value_toSync : S.toSync.value = S.value := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

end PermStrategy

namespace TailoredGameData

variable {g : TailoredGameData}

/-- **A perfect ZPC strategy gives synchronous value `1`** in the foundations. -/
theorem HasPerfectZPC.syncValue_eq_one (h : g.HasPerfectZPC) : MIPRE.syncValue g.syncGame = 1 := by
  obtain ⟨S, hS⟩ := h
  refine le_antisymm (MIPRE.syncValue_le_one _) ?_
  rw [← hS, ← S.value_toSync]
  exact le_ciSup (MIPRE.SyncStrategy.bddAbove_range_value _) S.toSync

/-- **A perfect ZPC strategy gives synchronous value `1`.** -/
theorem HasPerfectZPC.gameValue_eq_one (h : g.HasPerfectZPC) : gameValue g.toGame = 1 := by
  rw [g.toGame.gameValue_eq_syncValue]
  exact h.syncValue_eq_one

/-- **A perfect ZPC strategy gives quantum value `1`.** -/
theorem HasPerfectZPC.quantumValue_eq_one (h : g.HasPerfectZPC) :
    MIPRE.quantumValue g.game = 1 := by
  refine le_antisymm (MIPRE.quantumValue_le_one _) ?_
  rw [← h.syncValue_eq_one]
  exact MIPRE.syncValue_le_quantumValue _

end TailoredGameData

end TailoredGameValue

end

/- MIPRE.Foundations.Cost.Closure -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The closure library, part I: calls, projections, pairing, branching

Program-layer combinators on `Prog` with their `Eval` lemmas, and the corresponding
`PolyTimeFun` combinators (`const`, `pair`, `fst`, `snd`, `ite`). Two conventions keep
composition free of de Bruijn bookkeeping:

* a closed program `q` is *called* on the value of variable `i` by `let_ (var i) q`
  (`Prog.callVar`): the callee sees its input at variable `0` and, being well-scoped,
  ignores the rest of the environment (`Eval.append_of_wellScoped`);
* branches re-bind the original input by copying it (`PolyTimeFun.ite`), rather than
  shifting indices.

Costs are exact at the program layer and packaged as polynomials at the function layer
(`planning/compression-track.md`, K2).
-/

namespace MIPRE.Cost

open Polynomial

/-! ## Program layer -/

/-- Transport a run along an equation between costs. -/
theorem Eval.cast_cost {env : Env} {p : Prog} {r : Data} {t t' : ℕ} (h : Eval env p r t)
    (e : t = t') : Eval env p r t' :=
  e ▸ h

/-- Reading a variable whose value is known. -/
theorem Eval.var_of_get {env : Env} {i : ℕ} {v : Data} (h : env.get i = v) :
    Eval env (.var i) v (v.size + 1) :=
  h ▸ Eval.var env i

namespace Prog

/-- Call the closed program `q` on the value of variable `i`. -/
def callVar (i : ℕ) (q : Prog) : Prog := .let_ (.var i) q

/-- First component of the input (variable `0`). -/
def fstProg : Prog := .elim 0 .nil (.var 0)

/-- Second component of the input (variable `0`). -/
def sndProg : Prog := .elim 0 .nil (.var 1)

theorem callVar_wellScoped {n i : ℕ} (hi : i < n) {q : Prog} (hq : q.WellScoped 1) :
    (callVar i q).WellScoped n :=
  ⟨hi, hq.mono (by omega) _⟩

theorem fstProg_wellScoped : fstProg.WellScoped 1 := by simp [fstProg, WellScoped]

theorem sndProg_wellScoped : sndProg.WellScoped 1 := by simp [sndProg, WellScoped]

/-- Calling `q` on variable `i`: copy the value, then run `q` (its input is variable `0`;
the rest of the environment is inert). -/
theorem callVar_eval {env : Env} {i : ℕ} {q : Prog} (hq : q.WellScoped 1) {v r : Data}
    {t : ℕ} (hv : env.get i = v) (h : Eval [v] q r t) :
    Eval env (callVar i q) r (v.size + 1 + t + 1) :=
  .let_ (Eval.var_of_get hv) (Eval.append_of_wellScoped h hq env)

theorem fstProg_runs (a b : Data) : fstProg.Runs (.cons a b) a (a.size + 1 + 1) :=
  Eval.elim_cons (env := [Data.cons a b]) (i := 0) (n := .nil) (c := .var 0) (by simp)
    (Eval.var_of_get (env := [a, b, Data.cons a b]) (i := 0) (v := a) (by simp))

theorem sndProg_runs (a b : Data) : sndProg.Runs (.cons a b) b (b.size + 1 + 1) :=
  Eval.elim_cons (env := [Data.cons a b]) (i := 0) (n := .nil) (c := .var 1) (by simp)
    (Eval.var_of_get (env := [a, b, Data.cons a b]) (i := 1) (v := b) (by simp))

end Prog

/-! ## Function layer -/

namespace PolyTimeFun

variable {α β γ : Type*} [SizedEncoding α] [SizedEncoding β] [SizedEncoding γ]

/-- The constant function, in constant time. -/
noncomputable def const (b : β) : PolyTimeFun α β where
  toFun _ := b
  code := .const (encode b)
  closed := trivial
  timeBound := C (esize b)
  computes _ := ⟨esize b, by simp, Eval.const _ _⟩

@[simp] theorem const_apply (b : β) (a : α) : (const b : PolyTimeFun α β) a = b := rfl

/-- Pairing. -/
noncomputable def pair (F : PolyTimeFun α β) (G : PolyTimeFun α γ) :
    PolyTimeFun α (β × γ) where
  toFun a := (F a, G a)
  code := .cons F.code G.code
  closed := ⟨F.closed, G.closed⟩
  timeBound := F.timeBound + G.timeBound + 1
  computes a := by
    obtain ⟨t₁, h₁, e₁⟩ := F.computes a
    obtain ⟨t₂, h₂, e₂⟩ := G.computes a
    refine ⟨t₁ + t₂ + 1, ?_, Eval.cons e₁ e₂⟩
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega

@[simp] theorem pair_apply (F : PolyTimeFun α β) (G : PolyTimeFun α γ) (a : α) :
    F.pair G a = (F a, G a) := rfl

/-- First projection. -/
noncomputable def fst : PolyTimeFun (α × β) α where
  toFun := Prod.fst
  code := Prog.fstProg
  closed := Prog.fstProg_wellScoped
  timeBound := X + C 2
  computes p := by
    obtain ⟨a, b⟩ := p
    refine ⟨esize a + 1 + 1, ?_, Prog.fstProg_runs _ _⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
    omega

/-- Second projection. -/
noncomputable def snd : PolyTimeFun (α × β) β where
  toFun := Prod.snd
  code := Prog.sndProg
  closed := Prog.sndProg_wellScoped
  timeBound := X + C 2
  computes p := by
    obtain ⟨a, b⟩ := p
    refine ⟨esize b + 1 + 1, ?_, Prog.sndProg_runs _ _⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
    omega

@[simp] theorem fst_apply (p : α × β) : (fst : PolyTimeFun (α × β) α) p = p.1 := rfl

@[simp] theorem snd_apply (p : α × β) : (snd : PolyTimeFun (α × β) β) p = p.2 := rfl

/-- Branching on a boolean: `ite c F G a = if c a then F a else G a`. The condition is bound
as variable `0`; the `nil` (`false`) branch calls `G` on the original input (variable `1`),
the `cons` (`true`) branch calls `F` on it (variable `3`, after `elim` bound the two `nil`
components of `encode true`). -/
noncomputable def ite (c : PolyTimeFun α Bool) (F G : PolyTimeFun α β) : PolyTimeFun α β where
  toFun a := if c a then F a else G a
  code := .let_ c.code (.elim 0 (Prog.callVar 1 G.code) (Prog.callVar 3 F.code))
  closed :=
    ⟨c.closed, Nat.zero_lt_succ 1, Prog.callVar_wellScoped (by decide) G.closed,
      Prog.callVar_wellScoped (by decide) F.closed⟩
  timeBound := c.timeBound + X + F.timeBound + G.timeBound + C 4
  computes a := by
    obtain ⟨t₀, h₀, e₀⟩ := c.computes a
    obtain ⟨t₁, h₁, e₁⟩ := F.computes a
    obtain ⟨t₂, h₂, e₂⟩ := G.computes a
    cases hc : c a with
    | false =>
      rw [hc] at e₀
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨t₀ + ((esize a + 1 + t₂ + 1) + 1) + 1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      · refine Eval.let_ e₀ (Eval.elim_nil (by simp [encode, Data.ofBool]) ?_)
        exact Prog.callVar_eval (env := [encode false, encode a]) (i := 1) G.closed
          (by simp) (e₂ : Eval [encode a] G.code (encode (G a)) t₂)
    | true =>
      rw [hc] at e₀
      simp only [↓reduceIte]
      refine ⟨t₀ + ((esize a + 1 + t₁ + 1) + 1) + 1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      · refine Eval.let_ e₀ (Eval.elim_cons (a := .nil) (b := .nil)
          (by simp [encode, Data.ofBool]) ?_)
        exact Prog.callVar_eval (env := [Data.nil, Data.nil, encode true, encode a])
          (i := 3) F.closed (by simp) (e₁ : Eval [encode a] F.code (encode (F a)) t₁)

@[simp] theorem ite_apply (c : PolyTimeFun α Bool) (F G : PolyTimeFun α β) (a : α) :
    ite c F G a = if c a then F a else G a := rfl

end PolyTimeFun

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Loops -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The closure library, part II: loops

The generic reasoning principle for `loop` (`Eval.loop_of_invariant`: an invariant, a
strictly decreasing measure and a uniform bound on the body's cost give a run of the loop
with cost `≤ (μ + 1) · (B + 1)`), and the list and unary-numeral primitives of the library
proved by direct induction: reversal onto an accumulator (`revOntoProg`, `revProg`) and
length in unary (`lenProg`). Lists are `cons`-chains (`Data.list`); unary numerals are lists
of `nil`s (`Data.ofNat`).

Conventions: every program is closed and takes its input in variable `0`; a loop's state
is the input itself or a pair assembled by `let_` in front of the loop; the body stops with
`cons nil result` and continues with `cons (cons nil nil) state'`. Costs are stated as
bounds of the form `(iterations + 1) · (S + c)` where `S` is any number dominating the sizes
involved, so that the bound is one atom for `omega` throughout an induction.
-/

namespace MIPRE.Cost

/-! ## Lists as data -/

namespace Data

/-- Lists of data as `cons`-chains. -/
def list : List Data → Data := ofList id

@[simp] theorem list_nil : list [] = nil := rfl

@[simp] theorem list_cons (a : Data) (l : List Data) : list (a :: l) = cons a (list l) := rfl

theorem ofList_eq_list {α : Type*} (f : α → Data) (l : List α) : ofList f l = list (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ofList, ih]

@[simp] theorem size_list_cons (a : Data) (l : List Data) :
    (list (a :: l)).size = a.size + (list l).size + 1 := rfl

end Data

/-! ## The loop principle -/

namespace Eval

/-- **Loop with an invariant and a measure.** If from every state `s` satisfying `I` the
body either stops (with a result satisfying `Q`) or continues to a state `s'` satisfying
`I` with `μ s' < μ s`, at cost at most `B` in both cases, then `loop b` from any state
satisfying `I` stops with a result satisfying `Q`, at cost at most `(μ s + 1) · (B + 1)`. -/
theorem loop_of_invariant {b : Prog} (hb : b.WellScoped 1) (env : Env)
    (I : Data → Prop) (μ : Data → ℕ) (Q : Data → Prop) (B : ℕ)
    (hbody : ∀ s, I s →
      (∃ r t, t ≤ B ∧ Eval [s] b (.cons .nil r) t ∧ Q r) ∨
      (∃ x y s' t, t ≤ B ∧ Eval [s] b (.cons (.cons x y) s') t ∧ I s' ∧ μ s' < μ s)) :
    ∀ s, I s → ∃ r t, t ≤ (μ s + 1) * (B + 1) ∧ Q r ∧ Eval (s :: env) (.loop b) r t := by
  suffices key : ∀ n s, I s → μ s ≤ n →
      ∃ r t, t ≤ (n + 1) * (B + 1) ∧ Q r ∧ Eval (s :: env) (.loop b) r t from
    fun s hs => key (μ s) s hs le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs hμ
    rcases hbody s hs with ⟨r, t, ht, hrun, hq⟩ | ⟨x, y, s', t, ht, hrun, hs', hlt⟩
    · exact ⟨r, t + 1, by omega, hq, .loop_stop (Eval.append_of_wellScoped hrun hb env)⟩
    · omega
  | succ n ih =>
    intro s hs hμ
    rcases hbody s hs with ⟨r, t, ht, hrun, hq⟩ | ⟨x, y, s', t, ht, hrun, hs', hlt⟩
    · refine ⟨r, t + 1, ?_, hq, .loop_stop (Eval.append_of_wellScoped hrun hb env)⟩
      have h1 : B + 1 ≤ (n + 1 + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · obtain ⟨r, t', ht', hq, hrun'⟩ := ih s' hs' (by omega)
      refine ⟨r, t + t' + 1, ?_, hq,
        .loop_step (Eval.append_of_wellScoped hrun hb env) hrun'⟩
      have h2 : (n + 1 + 1) * (B + 1) = (n + 1) * (B + 1) + (B + 1) := Nat.succ_mul _ _
      omega

end Eval

/-! ## Reversal onto an accumulator -/

namespace Prog

/-- Body of `revOntoProg`: on state `cons xs acc`, stop with `acc` if `xs` is empty,
otherwise move the head of `xs` onto `acc`. -/
def revOntoBody : Prog :=
  .elim 0 .nil (.elim 0 (.cons .nil (.var 1))
    (.cons (.cons .nil .nil) (.cons (.var 1) (.cons (.var 0) (.var 3)))))

/-- `revOntoProg` on `cons xs acc` computes `reverse xs ++ acc`. -/
def revOntoProg : Prog := .loop revOntoBody

theorem revOntoBody_wellScoped : revOntoBody.WellScoped 1 := by
  simp [revOntoBody, WellScoped]

theorem revOntoProg_wellScoped : revOntoProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, revOntoBody_wellScoped⟩

/-- One iteration of `revOntoBody` on a non-empty list. -/
theorem revOntoBody_step (h : Data) (l acc : List Data) :
    Eval [.cons (.list (h :: l)) (.list acc)] revOntoBody
      (.cons (.cons .nil .nil) (.cons (.list l) (.list (h :: acc))))
      ((Data.list l).size + h.size + (Data.list acc).size + 11) := by
  have e := Eval.elim_cons (env := [Data.cons (.list (h :: l)) (.list acc)]) (i := 0)
    (n := .nil) (a := .list (h :: l)) (b := .list acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.var 1)) (a := h) (b := .list l) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
        (Eval.cons (Eval.var_of_get (i := 1) (v := .list l) (by simp))
          (Eval.cons (Eval.var_of_get (i := 0) (v := h) (by simp))
            (Eval.var_of_get (i := 3) (v := .list acc) (by simp))))))
  exact e.cast_cost (by omega)

/-- The stopping iteration of `revOntoBody` on the empty list. -/
theorem revOntoBody_stop (acc : List Data) :
    Eval [.cons (.list []) (.list acc)] revOntoBody (.cons .nil (.list acc))
      ((Data.list acc).size + 5) := by
  have e := Eval.elim_cons (env := [Data.cons (.list []) (.list acc)]) (i := 0)
    (n := .nil) (a := .list []) (b := .list acc) (by simp)
    (Eval.elim_nil (i := 0)
      (c := .cons (.cons .nil .nil) (.cons (.var 1) (.cons (.var 0) (.var 3)))) (by simp)
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := .list acc) (by simp))))
  exact e.cast_cost (by omega)

/-- `revOntoProg` reverses `xs` onto `acc`, in time `(|xs| + 1) · (S + 12)` for any `S`
dominating the total size of the two lists. -/
theorem revOntoProg_runs (l acc : List Data) (env : Env) (S : ℕ)
    (hS : (Data.list l).size + (Data.list acc).size ≤ S) :
    ∃ t ≤ (l.length + 1) * (S + 12),
      Eval (.cons (.list l) (.list acc) :: env) revOntoProg (.list (l.reverse ++ acc)) t := by
  induction l generalizing acc with
  | nil =>
    refine ⟨(Data.list acc).size + 5 + 1, ?_, ?_⟩
    · simp only [List.length_nil, Data.list_nil, Data.size_nil] at hS ⊢; omega
    · simpa [revOntoProg] using Eval.loop_stop
        (Eval.append_of_wellScoped (revOntoBody_stop acc) revOntoBody_wellScoped env)
  | cons h l ih =>
    have hS' : (Data.list l).size + (Data.list (h :: acc)).size ≤ S := by
      simp only [Data.size_list_cons] at hS ⊢; omega
    obtain ⟨t, ht, hrun⟩ := ih (h :: acc) hS'
    refine ⟨(Data.list l).size + h.size + (Data.list acc).size + 11 + t + 1, ?_, ?_⟩
    · simp only [Data.size_list_cons] at hS
      have h2 : (l.length + 1 + 1) * (S + 12) = (l.length + 1) * (S + 12) + (S + 12) :=
        Nat.succ_mul _ _
      simp only [List.length_cons]
      omega
    · have hstep := Eval.append_of_wellScoped (revOntoBody_step h l acc)
        revOntoBody_wellScoped env
      have := Eval.loop_step hstep hrun
      simpa [revOntoProg] using this

/-- Reversal of a list: `revProg` on `xs` computes `reverse xs`. -/
def revProg : Prog := .let_ (.cons (.var 0) .nil) revOntoProg

theorem revProg_wellScoped : revProg.WellScoped 1 :=
  ⟨⟨Nat.zero_lt_one, trivial⟩, revOntoProg_wellScoped.mono (by omega) _⟩

theorem revProg_runs (l : List Data) :
    ∃ t ≤ (l.length + 1 + 1) * ((Data.list l).size + 1 + 12),
      revProg.Runs (.list l) (.list l.reverse) t := by
  obtain ⟨t, ht, hrun⟩ := revOntoProg_runs l [] [Data.list l] ((Data.list l).size + 1)
    (by simp)
  refine ⟨(Data.list l).size + 1 + 1 + 1 + t + 1, ?_, ?_⟩
  · have h2 : (l.length + 1 + 1) * ((Data.list l).size + 1 + 12) =
        (l.length + 1) * ((Data.list l).size + 1 + 12) + ((Data.list l).size + 1 + 12) :=
      Nat.succ_mul _ _
    omega
  · have hpre := Eval.cons (Eval.var_of_get (env := [Data.list l]) (i := 0) (v := .list l)
      (by simp)) (Eval.nil [Data.list l])
    have hrun' : Eval (Data.cons (.list l) .nil :: [Data.list l]) revOntoProg
        (.list l.reverse) t := by simpa using hrun
    exact Eval.let_ hpre hrun'

/-! ## Length in unary -/

/-- Body of `lenProg`: on state `cons xs acc`, stop with `acc` if `xs` is empty, otherwise
drop the head of `xs` and prepend a `nil` to `acc`. Running it to completion prepends
`|xs|` copies of `nil` to `acc`: with `acc = nil` this is the length in unary, with `acc` a
unary numeral it is addition, with `acc = [true]` it is the bit string of `2 ^ |xs|`. -/
def lenBody : Prog :=
  .elim 0 .nil (.elim 0 (.cons .nil (.var 1))
    (.cons (.cons .nil .nil) (.cons (.var 1) (.cons .nil (.var 3)))))

theorem lenBody_wellScoped : lenBody.WellScoped 1 := by simp [lenBody, WellScoped]

theorem lenBody_step (h : Data) (l acc : List Data) :
    Eval [.cons (.list (h :: l)) (.list acc)] lenBody
      (.cons (.cons .nil .nil) (.cons (.list l) (.list (.nil :: acc))))
      ((Data.list l).size + (Data.list acc).size + 11) := by
  have e := Eval.elim_cons (env := [Data.cons (.list (h :: l)) (.list acc)]) (i := 0)
    (n := .nil) (a := .list (h :: l)) (b := .list acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.var 1)) (a := h) (b := .list l) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
        (Eval.cons (Eval.var_of_get (i := 1) (v := .list l) (by simp))
          (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 3) (v := .list acc) (by simp))))))
  exact e.cast_cost (by omega)

theorem lenBody_stop (acc : List Data) :
    Eval [.cons (.list []) (.list acc)] lenBody (.cons .nil (.list acc))
      ((Data.list acc).size + 5) := by
  have e := Eval.elim_cons (env := [Data.cons (.list []) (.list acc)]) (i := 0)
    (n := .nil) (a := .list []) (b := .list acc) (by simp)
    (Eval.elim_nil (i := 0)
      (c := .cons (.cons .nil .nil) (.cons (.var 1) (.cons .nil (.var 3)))) (by simp)
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := .list acc) (by simp))))
  exact e.cast_cost (by omega)

/-- The loop of `lenBody` prepends `|xs|` copies of `nil` to `acc`, in time
`(|xs| + 1) · (S + 13)` for any `S` dominating `size xs + size acc + 2 |xs|`. -/
theorem lenLoop_runs (l acc : List Data) (env : Env) (S : ℕ)
    (hS : (Data.list l).size + (Data.list acc).size + 2 * l.length ≤ S) :
    ∃ t ≤ (l.length + 1) * (S + 13),
      Eval (.cons (.list l) (.list acc) :: env) (.loop lenBody)
        (.list (List.replicate l.length .nil ++ acc)) t := by
  induction l generalizing acc with
  | nil =>
    refine ⟨(Data.list acc).size + 5 + 1, ?_, ?_⟩
    · simp only [List.length_nil, Data.list_nil, Data.size_nil] at hS ⊢; omega
    · simpa using Eval.loop_stop
        (Eval.append_of_wellScoped (lenBody_stop acc) lenBody_wellScoped env)
  | cons h l ih =>
    have hS' : (Data.list l).size + (Data.list (.nil :: acc)).size + 2 * l.length ≤ S := by
      simp only [Data.size_list_cons, List.length_cons, Data.size_nil] at hS ⊢; omega
    obtain ⟨t, ht, hrun⟩ := ih (.nil :: acc) hS'
    refine ⟨(Data.list l).size + (Data.list acc).size + 11 + t + 1, ?_, ?_⟩
    · simp only [Data.size_list_cons, List.length_cons] at hS
      have h2 : (l.length + 1 + 1) * (S + 13) = (l.length + 1) * (S + 13) + (S + 13) :=
        Nat.succ_mul _ _
      simp only [List.length_cons]
      omega
    · have hstep := Eval.append_of_wellScoped (lenBody_step h l acc) lenBody_wellScoped env
      have hrun' : Eval (Data.cons (.list l) (.list (.nil :: acc)) :: env) (.loop lenBody)
          (.list (List.replicate (h :: l).length .nil ++ acc)) t := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
        exact hrun
      exact Eval.loop_step hstep hrun'

/-- Length of a list in unary: `lenProg` on `xs` computes `ofNat |xs|`. -/
def lenProg : Prog := .let_ (.cons (.var 0) .nil) (.loop lenBody)

theorem lenProg_wellScoped : lenProg.WellScoped 1 :=
  ⟨⟨Nat.zero_lt_one, trivial⟩, ⟨Nat.zero_lt_succ 1, lenBody_wellScoped.mono (by omega) _⟩⟩

theorem _root_.MIPRE.Cost.Data.ofNat_eq_list_replicate (n : ℕ) :
    Data.ofNat n = Data.list (List.replicate n .nil) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Data.ofNat, List.replicate_succ, ih]

theorem lenProg_runs (l : List Data) :
    ∃ t ≤ (l.length + 1 + 1) * ((Data.list l).size + 1 + 2 * l.length + 13),
      lenProg.Runs (.list l) (.ofNat l.length) t := by
  obtain ⟨t, ht, hrun⟩ := lenLoop_runs l [] [Data.list l]
    ((Data.list l).size + 1 + 2 * l.length) (by simp)
  refine ⟨(Data.list l).size + 1 + 1 + 1 + t + 1, ?_, ?_⟩
  · have h2 : (l.length + 1 + 1) * ((Data.list l).size + 1 + 2 * l.length + 13) =
        (l.length + 1) * ((Data.list l).size + 1 + 2 * l.length + 13) +
          ((Data.list l).size + 1 + 2 * l.length + 13) :=
      Nat.succ_mul _ _
    omega
  · have hpre := Eval.cons (Eval.var_of_get (env := [Data.list l]) (i := 0) (v := .list l)
      (by simp)) (Eval.nil [Data.list l])
    have hrun' : Eval (Data.cons (.list l) .nil :: [Data.list l]) (.loop lenBody)
        (.ofNat l.length) t := by
      simpa [Data.ofNat_eq_list_replicate] using hrun
    exact Eval.let_ hpre hrun'

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Codable -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# `Data` as a primcodable type

`Data` is denumerable through Cantor pairing (`Data.encodeNat`/`Data.decodeNat`), hence
`Primcodable`, with primitive recursive constructor, projections, a tree-recursion
principle (`Data.primrec_recD`), unary numerals, list indexing and the decoders of bit
strings. This is the interface between the ambient model and Mathlib's computability
(`Cost/Partrec.lean`): everything the model manipulates is `Data` — programs included,
through `Prog.toData` — so no separate encoding of `Prog` is needed.
-/

namespace MIPRE.Cost

namespace Data

/-! ## `Data ≃ ℕ` -/

/-- `Data` as natural numbers through Cantor pairing: `nil ↦ 0`, `cons a b ↦ pair a b + 1`. -/
def encodeNat : Data → ℕ
  | nil => 0
  | cons a b => Nat.pair (encodeNat a) (encodeNat b) + 1

/-- The inverse of `encodeNat`. -/
def decodeNat : ℕ → Data
  | 0 => nil
  | n + 1 => cons (decodeNat (Nat.unpair n).1) (decodeNat (Nat.unpair n).2)
decreasing_by
  all_goals
    try simp_wf
    first
    | exact Nat.unpair_left_le _
    | exact Nat.unpair_right_le _
    | exact Nat.lt_succ_of_le (Nat.unpair_left_le _)
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

@[simp] theorem encodeNat_nil : encodeNat nil = 0 := rfl

@[simp] theorem encodeNat_cons (a b : Data) :
    encodeNat (cons a b) = Nat.pair (encodeNat a) (encodeNat b) + 1 := rfl

@[simp] theorem decodeNat_zero : decodeNat 0 = nil := by rw [decodeNat]

@[simp] theorem decodeNat_succ (n : ℕ) :
    decodeNat (n + 1) = cons (decodeNat (Nat.unpair n).1) (decodeNat (Nat.unpair n).2) := by
  rw [decodeNat]

@[simp] theorem decodeNat_encodeNat : ∀ d : Data, decodeNat (encodeNat d) = d
  | nil => by simp
  | cons a b => by
    rw [encodeNat_cons, decodeNat_succ, Nat.unpair_pair]
    simp [decodeNat_encodeNat a, decodeNat_encodeNat b]

@[simp] theorem encodeNat_decodeNat (n : ℕ) : encodeNat (decodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [decodeNat_succ, encodeNat_cons, ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le n)),
        ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n)), Nat.pair_unpair]

/-- `Data ≃ ℕ`. -/
def equivNat : Data ≃ ℕ where
  toFun := encodeNat
  invFun := decodeNat
  left_inv := decodeNat_encodeNat
  right_inv := encodeNat_decodeNat

instance : Denumerable Data := Denumerable.mk' equivNat

theorem encode_eq (d : Data) : Encodable.encode d = encodeNat d := rfl

theorem ofNat_eq (n : ℕ) : Denumerable.ofNat Data n = decodeNat n := by
  have h := Denumerable.decode_eq_ofNat Data n
  rw [show (Encodable.decode n : Option Data) = some (decodeNat n) from rfl] at h
  exact (Option.some.inj h).symm

/-! ## Primitive recursive constructor and projections -/

theorem primrec_decodeNat : Primrec decodeNat := (Primrec.ofNat Data).of_eq ofNat_eq

theorem primrec_cons : Primrec₂ Data.cons := by
  refine Primrec₂.encode_iff.1 ?_
  refine (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd))).of_eq ?_
  rintro ⟨a, b⟩
  rfl

/-- The head of a pair (`nil` on `nil`). -/
def left : Data → Data
  | nil => nil
  | cons a _ => a

/-- The tail of a pair (`nil` on `nil`). -/
def right : Data → Data
  | nil => nil
  | cons _ b => b

@[simp] theorem left_nil : left nil = nil := rfl
@[simp] theorem left_cons (a b : Data) : left (cons a b) = a := rfl
@[simp] theorem right_nil : right nil = nil := rfl
@[simp] theorem right_cons (a b : Data) : right (cons a b) = b := rfl

theorem encodeNat_left (d : Data) : encodeNat (left d) =
    if encodeNat d = 0 then 0 else (Nat.unpair (Nat.pred (encodeNat d))).1 := by
  cases d <;> simp [Nat.unpair_pair]

theorem encodeNat_right (d : Data) : encodeNat (right d) =
    if encodeNat d = 0 then 0 else (Nat.unpair (Nat.pred (encodeNat d))).2 := by
  cases d <;> simp [Nat.unpair_pair]

theorem primrec_left : Primrec left := by
  refine Primrec.encode_iff.1 ?_
  refine (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.encode (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp Primrec.encode)))).of_eq ?_
  intro d
  exact (encodeNat_left d).symm

theorem primrec_right : Primrec right := by
  refine Primrec.encode_iff.1 ?_
  refine (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.encode (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp Primrec.encode)))).of_eq ?_
  intro d
  exact (encodeNat_right d).symm

/-- Case analysis on `Data`, primitive recursively. -/
theorem primrec_ite_nil {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α → Data}
    {g : α → σ} {h : α → Data → Data → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec fun p : α × Data × Data => h p.1 p.2.1 p.2.2) :
    Primrec fun a => if f a = nil then g a else h a (left (f a)) (right (f a)) :=
  Primrec.ite (PrimrecRel.comp Primrec.eq hf (Primrec.const nil)) hg
    (hh.comp (Primrec.pair Primrec.id
      (Primrec.pair (primrec_left.comp hf) (primrec_right.comp hf))))

/-! ## Tree recursion -/

/-- Structural recursion on `Data` with a first-order result. -/
def recD {σ : Type*} (base : σ) (step : Data → Data → σ → σ → σ) : Data → σ
  | nil => base
  | cons a b => step a b (recD base step a) (recD base step b)

@[simp] theorem recD_nil {σ : Type*} (base : σ) (step : Data → Data → σ → σ → σ) :
    recD base step nil = base := rfl

@[simp] theorem recD_cons {σ : Type*} (base : σ) (step : Data → Data → σ → σ → σ)
    (a b : Data) : recD base step (cons a b) = step a b (recD base step a) (recD base step b) :=
  rfl

theorem getD_range_map {σ : Type*} [Inhabited σ] (F : ℕ → σ) {n i : ℕ} (hi : i < n) :
    ((List.range n).map F).getD i default = F i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Tree recursion is primitive recursive (through the pairing encoding, structural
recursion on `Data` is strong recursion on `ℕ`). -/
theorem primrec_recD {σ : Type*} [Primcodable σ] [Inhabited σ] (base : σ)
    (step : Data → Data → σ → σ → σ)
    (hstep : Primrec fun p : (Data × Data) × σ × σ => step p.1.1 p.1.2 p.2.1 p.2.2) :
    Primrec (recD base step) := by
  have hlen : Primrec fun p : Unit × List σ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hidx : Primrec fun p : Unit × List σ => Nat.unpair (Nat.pred p.2.length) :=
    Primrec.unpair.comp (Primrec.pred.comp hlen)
  have h1 : Primrec fun p : Unit × List σ => decodeNat (Nat.unpair (Nat.pred p.2.length)).1 :=
    primrec_decodeNat.comp (Primrec.fst.comp hidx)
  have h2 : Primrec fun p : Unit × List σ => decodeNat (Nat.unpair (Nat.pred p.2.length)).2 :=
    primrec_decodeNat.comp (Primrec.snd.comp hidx)
  have h3 : Primrec fun p : Unit × List σ =>
      p.2.getD (Nat.unpair (Nat.pred p.2.length)).1 default :=
    (Primrec.list_getD default).comp Primrec.snd (Primrec.fst.comp hidx)
  have h4 : Primrec fun p : Unit × List σ =>
      p.2.getD (Nat.unpair (Nat.pred p.2.length)).2 default :=
    (Primrec.list_getD default).comp Primrec.snd (Primrec.snd.comp hidx)
  have hg' : Primrec₂ fun (_ : Unit) (l : List σ) =>
      if l.length = 0 then base else
        step (decodeNat (Nat.unpair (Nat.pred l.length)).1)
          (decodeNat (Nat.unpair (Nat.pred l.length)).2)
          (l.getD (Nat.unpair (Nat.pred l.length)).1 default)
          (l.getD (Nat.unpair (Nat.pred l.length)).2 default) :=
    Primrec.ite (PrimrecRel.comp Primrec.eq hlen (Primrec.const 0)) (Primrec.const base)
      (hstep.comp (Primrec.pair (Primrec.pair h1 h2) (Primrec.pair h3 h4)))
  have hg : Primrec₂ fun (_ : Unit) (l : List σ) =>
      some (if l.length = 0 then base else
        step (decodeNat (Nat.unpair (Nat.pred l.length)).1)
          (decodeNat (Nat.unpair (Nat.pred l.length)).2)
          (l.getD (Nat.unpair (Nat.pred l.length)).1 default)
          (l.getD (Nat.unpair (Nat.pred l.length)).2 default)) :=
    Primrec₂.option_some_iff.2 hg'
  have H : ∀ (_ : Unit) (n : ℕ),
      (fun (_ : Unit) (l : List σ) => some (if l.length = 0 then base else
        step (decodeNat (Nat.unpair (Nat.pred l.length)).1)
          (decodeNat (Nat.unpair (Nat.pred l.length)).2)
          (l.getD (Nat.unpair (Nat.pred l.length)).1 default)
          (l.getD (Nat.unpair (Nat.pred l.length)).2 default))) ()
        ((List.range n).map fun m => recD base step (decodeNat m)) =
      some (recD base step (decodeNat n)) := by
    intro _ n
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_map, List.length_range, Nat.pred_succ, Nat.succ_ne_zero,
        if_false, decodeNat_succ, recD_cons]
      rw [getD_range_map _ (Nat.lt_succ_of_le (Nat.unpair_left_le n)),
        getD_range_map _ (Nat.lt_succ_of_le (Nat.unpair_right_le n))]
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => recD base step (decodeNat n)) hg H
  refine (this.comp (Primrec.const ()) Primrec.encode).of_eq fun d => ?_
  rw [encode_eq, decodeNat_encodeNat]

/-! ## Unary numerals and list indexing -/

theorem ofNat_eq_iterate (n : ℕ) : Data.ofNat n = (fun d => cons nil d)^[n] nil := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem primrec_ofNat : Primrec Data.ofNat := by
  have hh : Primrec₂ fun (_ : ℕ) (d : Data) => cons nil d :=
    primrec_cons.comp (Primrec.const nil) Primrec.snd
  exact (Primrec.nat_iterate Primrec.id (Primrec.const nil) hh).of_eq fun n =>
    (ofNat_eq_iterate n).symm

/-- The length of the right spine: reads a unary numeral (`unaryToNat (ofNat n) = n`). -/
def unaryToNat : Data → ℕ := recD 0 fun _ _ _ rb => rb + 1

@[simp] theorem unaryToNat_nil : unaryToNat nil = 0 := rfl

@[simp] theorem unaryToNat_cons (a b : Data) : unaryToNat (cons a b) = unaryToNat b + 1 := rfl

@[simp] theorem unaryToNat_ofNat (n : ℕ) : unaryToNat (Data.ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Data.ofNat, ih]

theorem primrec_unaryToNat : Primrec unaryToNat :=
  primrec_recD 0 _ (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))

/-- The `n`-th element of a `cons`-chain (`nil` beyond the end). -/
def getList (d : Data) (n : ℕ) : Data := left (right^[n] d)

theorem primrec_getList : Primrec₂ getList :=
  primrec_left.comp (Primrec.nat_iterate Primrec.snd Primrec.fst
    (primrec_right.comp Primrec.snd).to₂)

theorem getList_list (l : List Data) (i : ℕ) : getList (Data.list l) i = Env.get l i := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    unfold getList
    rw [Function.iterate_succ_apply]
    cases l with
    | nil => simp [Function.iterate_fixed right_nil, Env.get_nil]
    | cons a l => simpa [getList, Function.iterate_succ_apply] using ih l

/-! ## Decoding bit strings -/

theorem toBool?_eq (d : Data) : toBool? d =
    if d = nil then some false else if d = cons nil nil then some true else none := by
  rcases d with _ | ⟨_ | ⟨a, b⟩, _ | ⟨c, e⟩⟩ <;> simp [toBool?]

theorem primrec_toBool? : Primrec toBool? :=
  (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const nil))
    (Primrec.const (some false))
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const (cons nil nil)))
      (Primrec.const (some true)) (Primrec.const none))).of_eq fun d => (toBool?_eq d).symm

theorem toList?_eq_recD {α : Type*} (g : Data → Option α) (d : Data) :
    toList? g d = recD (some []) (fun a _ _ rb => (g a).bind fun x => rb.map (x :: ·)) d := by
  induction d with
  | nil => rfl
  | cons a d _ ihd =>
    rw [recD_cons, ← ihd]
    simp only [toList?]
    cases g a <;> cases toList? g d <;> rfl

theorem primrec_toList? {α : Type*} [Primcodable α] {g : Data → Option α} (hg : Primrec g) :
    Primrec (toList? g) := by
  have hstep : Primrec fun p : (Data × Data) × Option (List α) × Option (List α) =>
      (g p.1.1).bind fun x => p.2.2.map (x :: ·) :=
    Primrec.option_bind (hg.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (primrec_recD (some []) _ hstep).of_eq fun d => (toList?_eq_recD g d).symm

/-- Decoding bit strings from `Data` is primitive recursive. -/
theorem primrec_decode_bitStr :
    Primrec fun d : Data => (SizedEncoding.decode d : Option BitStr) :=
  primrec_toList? primrec_toBool?

/-! ## Encoding naturals

The companion of `primrec_decode_bitStr` in the other direction. A natural is encoded as the
bit string of `Nat.bits`, so its encoding satisfies the halving recursion below, and strong
recursion on `ℕ` turns that into a primitive recursive definition. Every budgeted run of the
tabulation feeds the machine an `encode (n, …)`, so this is on the critical path of
`MIPRE.Halting.tab_computable`. -/

/-- The binary encoding of a natural as data, in recursive form. -/
theorem encode_nat_rec (n : ℕ) : (encode n : Data) =
    if n = 0 then Data.nil
    else Data.cons (if n % 2 = 1 then Data.cons Data.nil Data.nil else Data.nil)
      (encode (n / 2) : Data) := by
  by_cases h : n = 0
  · subst h; rfl
  rw [if_neg h]
  show (encode n.bits : Data) = Data.cons _ (encode (n / 2).bits : Data)
  rcases Nat.even_or_odd n with he | ho
  · have h0 : n % 2 = 0 := Nat.even_iff.1 he
    have h2 : n = 2 * (n / 2) := by omega
    have hne : n / 2 ≠ 0 := by omega
    rw [if_neg (by omega)]
    conv_lhs => rw [h2]
    rw [Nat.bit0_bits _ hne]
    rfl
  · have h1 : n % 2 = 1 := Nat.odd_iff.1 ho
    have h2 : n = 2 * (n / 2) + 1 := by omega
    rw [if_pos h1]
    conv_lhs => rw [h2]
    rw [Nat.bit1_bits]
    rfl

/-- Encoding a natural as data is primitive recursive. -/
theorem primrec_encode_nat : Primrec fun n : ℕ => (encode n : Data) := by
  have hstep : Primrec₂ (fun (_ : Unit) (l : List Data) =>
      some (if l.length = 0 then Data.nil
        else Data.cons (if l.length % 2 = 1 then Data.cons Data.nil Data.nil else Data.nil)
          (l.getD (l.length / 2) Data.nil))) := by
    have hlen : Primrec fun p : Unit × List Data => p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have body : Primrec fun p : Unit × List Data =>
        (if p.2.length = 0 then Data.nil
          else Data.cons (if p.2.length % 2 = 1 then Data.cons Data.nil Data.nil else Data.nil)
            (p.2.getD (p.2.length / 2) Data.nil)) := ?_
    · exact (Primrec.option_some.comp body).to₂
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const Data.nil) ?_
    refine primrec_cons.comp ?_ ?_
    · exact Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1))
        (Primrec.const (Data.cons Data.nil Data.nil)) (Primrec.const Data.nil)
    · exact (Primrec.list_getD Data.nil).comp Primrec.snd
        (Primrec.nat_div.comp hlen (Primrec.const 2))
  have H : ∀ (_ : Unit) (n : ℕ),
      (fun (_ : Unit) (l : List Data) =>
        some (if l.length = 0 then Data.nil
          else Data.cons (if l.length % 2 = 1 then Data.cons Data.nil Data.nil else Data.nil)
            (l.getD (l.length / 2) Data.nil))) ()
        ((List.range n).map fun m => (encode m : Data)) = some (encode n : Data) := by
    intro _ n
    simp only [List.length_map, List.length_range]
    by_cases h : n = 0
    · subst h; rfl
    rw [if_neg h]
    conv_rhs => rw [encode_nat_rec n, if_neg h]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  exact (Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) => (encode n : Data)) hstep H).comp
    (Primrec.const ()) Primrec.id

end Data

/-! ## Two small gaps in the ambient library -/

/-- Exponentiation is primitive recursive. Mathlib has `Nat.Primrec.pow` on the unpaired
form but no `Primrec₂` spelling. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Two `LawfulBEq` instances give the same `List.idxOf`. `List Bool` has its own `BEq`, while
Mathlib's `Primrec.list_idxOf` is stated at the one derived from `DecidableEq`; the two are
propositionally equal, but reducing them to a common normal form sends `whnf` a very long way
indeed, so the bridge is proved once, here, rather than left to unification. -/
theorem List.idxOf_congr_inst {α : Type*} (i1 i2 : BEq α) [@LawfulBEq α i1] [@LawfulBEq α i2]
    (a : α) (l : List α) : @List.idxOf α i1 a l = @List.idxOf α i2 a l := by
  show @List.findIdx α _ l = @List.findIdx α _ l
  congr 1
  funext b
  exact Bool.eq_iff_iff.2 (by rw [@beq_iff_eq α i1 _, @beq_iff_eq α i2 _])

/-- The index of a bit string in a list of bit strings, at the instance the enumerations of
`Halting/Enumerate.lean` actually elaborate to. -/
theorem primrec_idxOf_bitStr :
    Primrec₂ (fun (a : BitStr) (l : List BitStr) => @List.idxOf BitStr List.instBEq a l) :=
  Primrec.list_idxOf.of_eq fun a l => List.idxOf_congr_inst instBEqOfDecidableEq List.instBEq a l

end MIPRE.Cost

end


