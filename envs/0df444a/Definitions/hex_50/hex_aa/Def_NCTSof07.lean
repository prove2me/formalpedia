-- Prove2me | Definitions.hex_50.hex_aa.Def_NCTSof07
-- name    : NCTSof07
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:12:28.640913+00:00
-- url     : https://prove2.me/theorems/50aafcb0-c204-59b3-a046-41f6281ee651
-- title:
--   Game quotients, trace strategies and rational operator approximations
-- statement:
--   The constraint words define a quotient in which perfect play is expressed by trace identities. Rational approximations of finite matrices and the Cayley transform give finite descriptions for testing achievable game values.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/ValueApprox/Projective.lean
--   Companion modules in the same revision include MIPRE.Tailored.Sofic.ConsWord, MIPRE.Tailored.Sofic.Quotient, MIPRE.Tailored.Sofic.TraceSound, MIPRE.Tailored.Sofic.TraceComplete, MIPRE.Foundations.ValueApprox.RawInt.

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Definitions.hex_28.hex_3a.Def_NCTSof06
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Tailored.Sofic.ConsWord -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The signed permutation of a constraint word

Given a signed permutation `γ k` for each generator `k`, a word `w` has the signed permutation
`wordSP γ w`, the product of its letters. When `γ J = -1` and `γ X(z, i)` has matrix `U z i`, the
matrix of the constraint word of `c` is `consMat c = (-1)^{c_J} U^α V^β`
(`toMatrix_wordSP_consWord`): the word is `J^{c_J} ∏ X(x, i)^{c_i} ∏ X(y, i)^{c_{ℓ(x)+i}}` and
`U^α` is the same product over `Fin Λ`, the coefficients beyond `ℓ(x)` being zero.

The diagonal entries of a signed permutation matrix are `1` at the points it fixes with sign
`+`, and otherwise `-1` or `0` (`toMatrix_apply_self_eq_one_iff`, `re_one_sub_toMatrix_apply_self`).
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

/-! ## Signed permutations of words -/

section WordSP

variable {Ω : Type*} (γ : ℕ → SignedPerm Ω)

/-- The signed permutation of a word, the product of its letters, a letter `(k, b)` acting as
`γ k`, inverted when `b`. -/
def wordSP (w : Word) : SignedPerm Ω :=
  (w.map fun l => if l.2 then (γ l.1)⁻¹ else γ l.1).prod

@[simp] theorem wordSP_nil : wordSP γ [] = 1 := rfl

@[simp] theorem wordSP_append (u v : Word) : wordSP γ (u ++ v) = wordSP γ u * wordSP γ v := by
  simp [wordSP]

@[simp] theorem wordSP_genW (k : ℕ) : wordSP γ (genW k) = γ k := by
  simp [wordSP, genW]

@[simp] theorem wordSP_wJ : wordSP γ wJ = γ genJ := wordSP_genW γ genJ

theorem wordSP_flatMap_genW (l : List ℕ) (f : ℕ → ℕ) :
    wordSP γ (l.flatMap fun i => genW (f i)) = (l.map fun i => γ (f i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons, ih]

end WordSP

section Diag

variable {Ω : Type*} [DecidableEq Ω]

theorem toMatrix_apply_self (s : SignedPerm Ω) (j : Ω) :
    s.toMatrix j j = if s.perm j = j then bitSign (s.sign j) else 0 :=
  SignedPerm.toMatrix_apply s j j

theorem toMatrix_apply_self_eq_one_iff (s : SignedPerm Ω) (j : Ω) :
    s.toMatrix j j = 1 ↔ s.perm j = j ∧ s.sign j = false := by
  rw [toMatrix_apply_self]
  split_ifs with h
  · simp [h, bitSign_eq_one_iff]
  · simp [h]

/-- `Re (1 - M_{jj}) / 2` is `0` where the signed permutation fixes `j` with sign `+`, and at
most `1` elsewhere. -/
theorem re_one_sub_toMatrix_apply_self_le (s : SignedPerm Ω) (j : Ω) :
    ((1 / 2 : ℂ) * (1 - s.toMatrix j j)).re ≤
      if s.perm j = j ∧ s.sign j = false then 0 else 1 := by
  rw [toMatrix_apply_self]
  by_cases h : s.perm j = j
  · cases s.sign j <;> norm_num [h, bitSign]
  · norm_num [h]

theorem re_one_sub_toMatrix_apply_self_nonneg (s : SignedPerm Ω) (j : Ω) :
    0 ≤ ((1 / 2 : ℂ) * (1 - s.toMatrix j j)).re := by
  rw [toMatrix_apply_self]
  by_cases h : s.perm j = j
  · cases s.sign j <;> norm_num [h, bitSign]
  · norm_num [h]

end Diag

/-! ## The matrix of a constraint word -/

/-- A product over the filtered indices, as a product of `ite`s. -/
theorem list_prod_map_filter {M : Type*} [Monoid M] (l : List ℕ) (p : ℕ → Bool) (f : ℕ → M) :
    ((l.filter p).map f).prod = (l.map fun i => if p i then f i else 1).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : p i
    · simp [h, ih]
    · simp [h, ih]

namespace ZStrat

variable {g : TailoredGameData} (S : ZStrat g)

/-- The observable `U z i`, for a natural `i`, the identity beyond `Λ`. -/
noncomputable def Unat (z : Fin (g.nV + 1)) (i : ℕ) : Matrix (Fin S.m) (Fin S.m) ℂ :=
  if h : i < g.ansLen then S.U z ⟨i, h⟩ else 1

/-- `U^α`, for `α` supported on the first `ℓ` coordinates, as a product over `range ℓ`. -/
theorem obsChar_eq_prod (z : Fin (g.nV + 1)) (ℓ : ℕ) (hℓ : ℓ ≤ g.ansLen) (q : ℕ → Bool) :
    obsChar (S.U z) (fun i => decide (i.val < ℓ) && q i.val) =
      (((List.range ℓ).filter q).map (S.Unat z)).prod := by
  rw [list_prod_map_filter, obsChar]
  have e1 : (List.finRange g.ansLen).map (fun i => if (decide (i.val < ℓ) && q i.val) then
      S.U z i else 1) = (List.range g.ansLen).map fun i =>
        if (decide (i < ℓ) && q i) then S.Unat z i else 1 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < g.ansLen := by simpa using h2
    simp [Unat, hi]
  rw [e1]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hℓ
  rw [show List.range g.ansLen = List.range (ℓ + k) by rw [hk], List.range_add, List.map_append,
    List.prod_append, List.map_map]
  rw [List.prod_eq_one (l := List.map _ (List.range k)) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    simp), mul_one]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  simp [List.mem_range.mp hi]

theorem obsChar_coefX (x : Fin (g.nV + 1)) (c : List Bool) :
    obsChar (S.U x) (coefX g x c) =
      (((List.range (g.lenAt x.val)).filter fun i => c.getD i false).map (S.Unat x)).prod := by
  unfold coefX
  exact S.obsChar_eq_prod x _ (lenAt_le_ansLen_fin g x) (fun i => c.getD i false)

theorem obsChar_coefY (x y : Fin (g.nV + 1)) (c : List Bool) :
    obsChar (S.U y) (coefY g x y c) =
      (((List.range (g.lenAt y.val)).filter fun i => c.getD (g.lenAt x.val + i) false).map
        (S.Unat y)).prod := by
  unfold coefY
  exact S.obsChar_eq_prod y _ (lenAt_le_ansLen_fin g y) (fun i => c.getD (g.lenAt x.val + i) false)

/-- **The matrix of a constraint word is the constraint's matrix**, for generators whose signed
permutations have matrices `-1` (for `J`) and the observables (for the variables). -/
theorem toMatrix_wordSP_consWord (x y : Fin (g.nV + 1)) (γ : ℕ → SignedPerm (Fin S.m))
    (hJ : (γ genJ).toMatrix = -1)
    (hX : ∀ (z : Fin (g.nV + 1)) (i : ℕ), i < g.lenAt z.val → (γ (genX g z i)).toMatrix = S.Unat z i)
    (c : List Bool) :
    (wordSP γ (consWord g x y c)).toMatrix = S.consMat x y c := by
  unfold consWord consMat
  by_cases hc : c.length = g.lenAt x.val + g.lenAt y.val + 1
  · rw [if_pos hc, if_pos hc]
    have hmap : ∀ (z : Fin (g.nV + 1)) (l : List ℕ), (∀ i ∈ l, i < g.lenAt z.val) →
        (wordSP γ (l.flatMap (wX g z.val))).toMatrix = (l.map (S.Unat z)).prod := by
      intro z l hl
      rw [show l.flatMap (wX g z.val) = l.flatMap fun i => genW (genX g z.val i) from rfl,
        wordSP_flatMap_genW, ← SignedPerm.toMatrixHom_apply, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      exact hX z i (hl i hi)
    have hfx : ∀ i ∈ (List.range (g.lenAt x.val)).filter (fun i => c.getD i false),
        i < g.lenAt x.val := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hfy : ∀ i ∈ (List.range (g.lenAt y.val)).filter
        (fun i => c.getD (g.lenAt x.val + i) false), i < g.lenAt y.val :=
      fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    rw [wordSP_append, wordSP_append, SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul,
      hmap x _ hfx, hmap y _ hfy, ← S.obsChar_coefX, ← S.obsChar_coefY, coefJ]
    by_cases hJc : c.getD (g.lenAt x.val + g.lenAt y.val) false = true
    · rw [if_pos hJc, wordSP_wJ, hJ, hJc, bitSign_true, neg_one_smul, Matrix.neg_mul,
        Matrix.one_mul, Matrix.neg_mul]
    · rw [if_neg hJc, wordSP_nil, SignedPerm.toMatrix_one, Bool.eq_false_iff.mpr hJc,
        bitSign_false, one_smul, Matrix.one_mul]
  · rw [if_neg hc, if_neg hc, wordSP_wJ, hJ]

end ZStrat

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Quotient -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The quotient of an action by a fixed-point-free involution

Paper I, Proposition I:2279, first half: an action passing Checks 1–3 of the associated test is a
Z-aligned permutation strategy. Let `J` be a fixed-point-free involution of `Fin N`. Its orbits
are the pairs `{p, J p}`, with representatives `Reps J`, the points `p < J p`. A permutation `τ`
commuting with `J` (`CommJ J τ`) permutes the orbits, and the choice of representatives makes
this a signed permutation `ind J τ` of `Reps J`: the representative `r` goes to the
representative of `τ r`, with sign `-` when `τ r` is not itself a representative. This is the
action of `τ` on the `(-1)`-eigenspace of `J`, in the basis `e_r - e_{J r}`.

* `ind_mul`, `ind_one`, `ind_J`: `ind J` is multiplicative on the centralizer of `J`, and sends
  `J` to `-1`.
* `ind_fix_iff`: `ind J τ` fixes `r` with sign `+` exactly when `τ` fixes `r`.
* `quotStrat σ hσ`: for an action `σ` passing Checks 1–3, the Z-aligned permutation strategy of
  the signed permutations `ind J X(x, i)`, transported to `Fin m`, `m = |Reps J| = N / 2`.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

section Involution

variable {N : ℕ} (J : Equiv.Perm (Fin N))

/-- `τ` commutes with `J`. -/
def CommJ (τ : Equiv.Perm (Fin N)) : Prop := ∀ p, τ (J p) = J (τ p)

/-- `J` is a fixed-point-free involution. -/
def FFInvol : Prop := (∀ p, J (J p) = p) ∧ ∀ p, J p ≠ p

/-- The representatives of the `J`-orbits: the points `p < J p`. -/
abbrev Reps : Type := {p : Fin N // p < J p}

/-- The representative of the orbit of `p`. -/
def rep (p : Fin N) : Fin N := if p < J p then p else J p

variable {J}

theorem CommJ.one : CommJ J 1 := fun _ => rfl

theorem CommJ.mul {τ₁ τ₂ : Equiv.Perm (Fin N)} (h₁ : CommJ J τ₁) (h₂ : CommJ J τ₂) :
    CommJ J (τ₁ * τ₂) := fun p => by
  simp only [Equiv.Perm.mul_apply, h₂ p]
  exact h₁ _

theorem CommJ.inv {τ : Equiv.Perm (Fin N)} (h : CommJ J τ) : CommJ J τ⁻¹ := fun p => by
  rw [Equiv.Perm.inv_eq_iff_eq, h]
  simp

theorem CommJ.self : CommJ J J := fun _ => rfl

variable (hJ : FFInvol J)
include hJ

theorem FFInvol.lt_J_J_iff (p : Fin N) : J p < J (J p) ↔ ¬p < J p := by
  rw [hJ.1 p]
  constructor
  · intro h h'; exact lt_asymm h h'
  · intro h; exact lt_of_le_of_ne (not_lt.mp h) (hJ.2 p)

theorem FFInvol.decide_lt_J_J (p : Fin N) :
    decide (J p < J (J p)) = !decide (p < J p) := by
  by_cases h : p < J p
  · simp [h, (hJ.lt_J_J_iff p).not.mpr (not_not.mpr h)]
  · simp [h, (hJ.lt_J_J_iff p).mpr h]

theorem FFInvol.rep_lt (p : Fin N) : rep J p < J (rep J p) := by
  unfold rep
  split_ifs with h
  · exact h
  · exact (hJ.lt_J_J_iff p).mpr h

omit hJ in
theorem FFInvol.rep_of_lt {p : Fin N} (h : p < J p) : rep J p = p := by
  simp [rep, h]

theorem FFInvol.rep_J (p : Fin N) : rep J (J p) = rep J p := by
  unfold rep
  by_cases h : p < J p
  · rw [if_neg ((hJ.lt_J_J_iff p).not.mpr (not_not.mpr h)), hJ.1 p, if_pos h]
  · rw [if_pos ((hJ.lt_J_J_iff p).mpr h), if_neg h]

omit hJ in
theorem FFInvol.rep_eq (p : Fin N) : rep J p = p ∨ rep J p = J p := by
  unfold rep; split_ifs <;> simp

theorem FFInvol.rep_rep_comm {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ) (p : Fin N) :
    rep J (τ (rep J p)) = rep J (τ p) := by
  rcases FFInvol.rep_eq p with h | h <;> rw [h]
  rw [hτ, hJ.rep_J]

end Involution

/-! ## The induced signed permutation -/

section Induced

variable {N : ℕ} {J : Equiv.Perm (Fin N)}

/-- The permutation of the representatives induced by `τ`. -/
def indPerm (hJ : FFInvol J) (τ : Equiv.Perm (Fin N)) (hτ : CommJ J τ) : Equiv.Perm (Reps J) where
  toFun r := ⟨rep J (τ r.1), hJ.rep_lt _⟩
  invFun r := ⟨rep J (τ⁻¹ r.1), hJ.rep_lt _⟩
  left_inv r := Subtype.ext (by
    simp only
    rw [hJ.rep_rep_comm hτ.inv]
    simpa using FFInvol.rep_of_lt r.2)
  right_inv r := Subtype.ext (by
    simp only
    rw [hJ.rep_rep_comm hτ]
    simpa using FFInvol.rep_of_lt r.2)

open Classical in
/-- **The signed permutation of the representatives induced by `τ`**: `r ↦ ± rep(τ r)`, with
sign `-` when `τ r` is not a representative (the identity when `J` is not a fixed-point-free
involution or `τ` does not commute with it). -/
noncomputable def ind (J : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N)) : SignedPerm (Reps J) :=
  if h : FFInvol J ∧ CommJ J τ then ⟨indPerm h.1 τ h.2, fun r => decide ¬(τ r.1 < J (τ r.1))⟩
  else 1

variable (hJ : FFInvol J)
include hJ

theorem ind_perm_apply {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ) (r : Reps J) :
    ((ind J τ).perm r).1 = rep J (τ r.1) := by
  simp [ind, hJ, hτ, indPerm]

theorem ind_sign {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ) (r : Reps J) :
    (ind J τ).sign r = decide ¬(τ r.1 < J (τ r.1)) := by
  simp [ind, hJ, hτ]

theorem ind_mul {τ₁ τ₂ : Equiv.Perm (Fin N)} (h₁ : CommJ J τ₁) (h₂ : CommJ J τ₂) :
    ind J (τ₁ * τ₂) = ind J τ₁ * ind J τ₂ := by
  ext r
  · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply]
    rw [ind_perm_apply hJ (h₁.mul h₂), ind_perm_apply hJ h₁, ind_perm_apply hJ h₂,
      Equiv.Perm.mul_apply, hJ.rep_rep_comm h₁]
  · simp only [SignedPerm.mul_sign]
    rw [ind_sign hJ (h₁.mul h₂), ind_sign hJ h₁, ind_sign hJ h₂, ind_perm_apply hJ h₂]
    simp only [Equiv.Perm.mul_apply]
    by_cases h : τ₂ r.1 < J (τ₂ r.1)
    · rw [FFInvol.rep_of_lt h]; simp [h]
    · have hr : rep J (τ₂ r.1) = J (τ₂ r.1) := by simp [rep, h]
      rw [hr, h₁]
      have h3 := hJ.lt_J_J_iff (τ₁ (τ₂ r.1))
      by_cases h4 : τ₁ (τ₂ r.1) < J (τ₁ (τ₂ r.1))
      · have h5 : ¬J (τ₁ (τ₂ r.1)) < J (J (τ₁ (τ₂ r.1))) := fun h' => h3.mp h' h4
        simp [h, h4, h5]
      · simp [h, h4, h3.mpr h4]

theorem ind_one : ind J 1 = 1 := by
  ext r
  · rw [ind_perm_apply hJ CommJ.one, SignedPerm.one_perm, Equiv.Perm.coe_one, id,
      Equiv.Perm.coe_one, id, FFInvol.rep_of_lt r.2]
  · rw [ind_sign hJ CommJ.one]; simp [r.2]

theorem ind_J : ind J J = SignedPerm.negOne := by
  ext r
  · rw [ind_perm_apply hJ CommJ.self, hJ.rep_J, FFInvol.rep_of_lt r.2]; rfl
  · rw [ind_sign hJ CommJ.self]
    simp only [decide_not, hJ.decide_lt_J_J]
    simp [r.2, SignedPerm.negOne]

/-- **`ind J τ` fixes `r` with sign `+` exactly when `τ` fixes `r`.** -/
theorem ind_fix_iff {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ) (r : Reps J) :
    ((ind J τ).perm r = r ∧ (ind J τ).sign r = false) ↔ τ r.1 = r.1 := by
  rw [ind_sign hJ hτ, Subtype.ext_iff, ind_perm_apply hJ hτ, decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨h1, h2⟩
    rwa [FFInvol.rep_of_lt h2] at h1
  · intro h
    rw [h]
    exact ⟨FFInvol.rep_of_lt r.2, r.2⟩

/-- A readable variable induces a diagonal signed permutation. -/
theorem ind_perm_eq_one {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ)
    (hr : ∀ p, τ p = p ∨ τ p = J p) : (ind J τ).perm = 1 := by
  ext r
  rw [ind_perm_apply hJ hτ, Equiv.Perm.coe_one, id]
  rcases hr r.1 with h | h <;> rw [h]
  · rw [FFInvol.rep_of_lt r.2]
  · rw [hJ.rep_J, FFInvol.rep_of_lt r.2]

theorem ind_sign_eq {τ : Equiv.Perm (Fin N)} (hτ : CommJ J τ)
    (hr : ∀ p, τ p = p ∨ τ p = J p) (r : Reps J) : (ind J τ).sign r = decide (τ r.1 ≠ r.1) := by
  rw [ind_sign hJ hτ]
  rcases hr r.1 with h | h <;> rw [h]
  · simp [r.2]
  · simp only [decide_not, hJ.decide_lt_J_J]
    simp [r.2, hJ.2 r.1]

/-- **There are `N / 2` orbits**: `N ≤ 2 |Reps J|`. -/
theorem card_le_two_mul_card_reps : N ≤ 2 * Fintype.card (Reps J) := by
  classical
  rw [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun p => p < J p)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : (Finset.univ.filter fun p => ¬p < J p).card ≤
      (Finset.univ.filter fun p => p < J p).card := by
    refine Finset.card_le_card_of_injOn J (fun p hp => ?_) (fun p _ q _ hpq => J.injective hpq)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact (hJ.lt_J_J_iff p).mpr hp
  omega

theorem reps_nonempty (hN : 0 < N) : Nonempty (Reps J) :=
  ⟨⟨rep J ⟨0, hN⟩, hJ.rep_lt _⟩⟩

end Induced

/-! ## The quotient strategy -/

section Strategy

variable {g : TailoredGameData} {σ : FiniteAction (nGen g)}

theorem Checks.ffInvol (hσ : Checks g σ) : FFInvol (genPerm σ genJ) := ⟨hσ.J_invol, hσ.J_free⟩

theorem Checks.commJ_X (hσ : Checks g σ) {x i : ℕ} (hx : x < g.nV + 1) (hi : i < g.lenAt x) :
    CommJ (genPerm σ genJ) (genPerm σ (genX g x i)) := fun p => by
  have h := congrArg (fun τ : Equiv.Perm (Fin σ.N) => τ p) (hσ.J_comm x i hx hi)
  simpa using h.symm

theorem Checks.readable' (hσ : Checks g σ) {x i : ℕ} (hx : x < g.nV + 1) (hi : i < g.lenRAt x) :
    ∀ p, genPerm σ (genX g x i) p = p ∨ genPerm σ (genX g x i) p = genPerm σ genJ p :=
  hσ.readable x i hx hi

/-- The enumeration of the representatives. -/
noncomputable def repEquiv (σ : FiniteAction (nGen g)) : Reps (genPerm σ genJ) ≃
    Fin (Fintype.card (Reps (genPerm σ genJ))) :=
  Fintype.equivFin _

/-- The induced signed permutation, on `Fin m`. -/
noncomputable def indF (σ : FiniteAction (nGen g)) (τ : Equiv.Perm (Fin σ.N)) :
    SignedPerm (Fin (Fintype.card (Reps (genPerm σ genJ)))) :=
  (ind (genPerm σ genJ) τ).map (repEquiv σ)

theorem SignedPerm.map_mul' {Ω Ω' : Type*} (e : Ω ≃ Ω') (s t : SignedPerm Ω) :
    (s * t).map e = s.map e * t.map e := by
  ext j
  · simp [SignedPerm.map, Equiv.permCongr_mul]
  · simp [SignedPerm.map, Equiv.permCongr_apply]

theorem SignedPerm.map_one' {Ω Ω' : Type*} (e : Ω ≃ Ω') : (1 : SignedPerm Ω).map e = 1 := by
  ext j
  · simp [SignedPerm.map]
  · simp [SignedPerm.map]

theorem indF_mul (hσ : Checks g σ) {τ₁ τ₂ : Equiv.Perm (Fin σ.N)}
    (h₁ : CommJ (genPerm σ genJ) τ₁) (h₂ : CommJ (genPerm σ genJ) τ₂) :
    indF σ (τ₁ * τ₂) = indF σ τ₁ * indF σ τ₂ := by
  rw [indF, ind_mul hσ.ffInvol h₁ h₂, SignedPerm.map_mul']; rfl

theorem indF_one (hσ : Checks g σ) : indF σ 1 = 1 := by
  rw [indF, ind_one hσ.ffInvol, SignedPerm.map_one']

theorem toMatrix_indF_J (hσ : Checks g σ) : (indF σ (genPerm σ genJ)).toMatrix = -1 := by
  rw [indF, ind_J hσ.ffInvol]
  have : (SignedPerm.negOne : SignedPerm (Reps (genPerm σ genJ))).map (repEquiv σ) =
      SignedPerm.negOne := by
    ext j
    · simp [SignedPerm.map, SignedPerm.negOne]
    · simp [SignedPerm.map, SignedPerm.negOne]
  rw [this, SignedPerm.toMatrix_negOne]

/-- The point of `Fin N` representing the basis point `j`. -/
noncomputable def repPt (σ : FiniteAction (nGen g)) (j : Fin (Fintype.card (Reps (genPerm σ genJ)))) :
    Fin σ.N :=
  ((repEquiv σ).symm j).1

theorem indF_fix_iff (hσ : Checks g σ) {τ : Equiv.Perm (Fin σ.N)} (hτ : CommJ (genPerm σ genJ) τ)
    (j : Fin (Fintype.card (Reps (genPerm σ genJ)))) :
    ((indF σ τ).perm j = j ∧ (indF σ τ).sign j = false) ↔ τ (repPt σ j) = repPt σ j := by
  rw [repPt, ← ind_fix_iff hσ.ffInvol hτ]
  simp only [indF, SignedPerm.map, Equiv.permCongr_apply, Function.comp_apply]
  rw [← Equiv.eq_symm_apply]

theorem indF_perm_eq_one (hσ : Checks g σ) {τ : Equiv.Perm (Fin σ.N)}
    (hτ : CommJ (genPerm σ genJ) τ) (hr : ∀ p, τ p = p ∨ τ p = genPerm σ genJ p) :
    (indF σ τ).perm = 1 := by
  ext j
  simp [indF, SignedPerm.map, Equiv.permCongr_apply, ind_perm_eq_one hσ.ffInvol hτ hr]

theorem indF_sign_eq (hσ : Checks g σ) {τ : Equiv.Perm (Fin σ.N)}
    (hτ : CommJ (genPerm σ genJ) τ) (hr : ∀ p, τ p = p ∨ τ p = genPerm σ genJ p)
    (j : Fin (Fintype.card (Reps (genPerm σ genJ)))) :
    (indF σ τ).sign j = decide (τ (repPt σ j) ≠ repPt σ j) := by
  simp only [indF, SignedPerm.map, Function.comp_apply]
  exact ind_sign_eq hσ.ffInvol hτ hr _

/-- The observable of the quotient strategy, before packaging. -/
noncomputable def quotU (σ : FiniteAction (nGen g)) (x : Fin (g.nV + 1)) (i : Fin g.ansLen) :
    Matrix (Fin (Fintype.card (Reps (genPerm σ genJ))))
      (Fin (Fintype.card (Reps (genPerm σ genJ)))) ℂ :=
  if i.val < g.lenAt x.val then (indF σ (genPerm σ (genX g x.val i.val))).toMatrix else 1

/-- **The quotient strategy** (Proposition I:2279): an action passing Checks 1–3 gives a Z-aligned
permutation strategy on the `J`-orbits. -/
noncomputable abbrev quotStrat (σ : FiniteAction (nGen g)) (hσ : Checks g σ) : ZStrat g where
  m := Fintype.card (Reps (genPerm σ genJ))
  m_pos := @Fintype.card_pos _ _ (reps_nonempty hσ.ffInvol σ.N_pos)
  U := quotU σ
  signedPerm x i := by
    unfold quotU
    split_ifs
    · exact SignedPerm.isSignedPerm_toMatrix _
    · exact IsSignedPerm.one
  invol x i := by
    unfold quotU
    split_ifs with hi
    · have hc := hσ.commJ_X x.isLt hi
      rw [← SignedPerm.toMatrix_mul, ← indF_mul hσ hc hc]
      have : genPerm σ (genX g x.val i.val) * genPerm σ (genX g x.val i.val) = 1 :=
        Equiv.ext fun p => hσ.X_invol x.val i.val x.isLt hi p
      rw [this, indF_one hσ, SignedPerm.toMatrix_one]
    · exact Matrix.one_mul 1
  comm x i j := by
    unfold quotU
    split_ifs with hi hj hj
    · rw [← SignedPerm.toMatrix_mul, ← SignedPerm.toMatrix_mul,
        ← indF_mul hσ (hσ.commJ_X x.isLt hi) (hσ.commJ_X x.isLt hj),
        ← indF_mul hσ (hσ.commJ_X x.isLt hj) (hσ.commJ_X x.isLt hi),
        hσ.X_comm x.val i.val j.val x.isLt hi hj]
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rfl
  pad x i hi := by
    unfold quotU
    rw [if_neg (not_lt.mpr hi)]
  zAligned x i hi := by
    have hi' : i.val < g.lenAt x.val := lt_of_lt_of_le hi (Nat.le_add_right _ _)
    unfold quotU
    rw [if_pos hi', SignedPerm.isDiag_toMatrix_iff]
    exact indF_perm_eq_one hσ (hσ.commJ_X x.isLt hi') (hσ.readable' x.isLt hi)

end Strategy

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.TraceSound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of the associated test (Proposition I:2279)

An action `σ` passing Checks 1–3 of `assocTest g` everywhere gives the Z-aligned permutation
strategy `quotStrat σ hσ`, whose rejection probability at each question pair `(x, y)` is at most
`2 |consWords x y|` times the probability that `σ` fails the challenge at `(x, y)`
(`rej_quotStrat_le`). With at most `2^{2(Λ+1)}` distinct constraint words, this gives
(`gameValue_ge_of_checks`)

`1 - Cq · 2^{2(Λ+1)} · (1 - val(T̃, σ)) ≤ val(G)`, `Cq = 2`.

The proof, for each distinct constraint word `w` at `(x, y)`:

* a rejected answer pair with nonzero weight violates some constraint, whose word is one of the
  `w` (`rej_le_sum_viol`): malformed answers have zero projection, unequal answers at a loop
  orthogonal ones;
* the probability of violating a constraint with word `w` is
  `(1/m) ∑_{j ∈ R_w} Re ((1 - M_w)/2)_{jj}`, `R_w` the basis points whose readable signs are the
  readable value of such a constraint (`sum_viol_eq`, from the trace identity); all constraints
  with the word `w` have the same matrix `M_w`, the induced signed permutation of `w`, so the
  violated ones are those of sign `-1`;
* `((1 - M_w)/2)_{jj}` vanishes when `w` fixes the representative `j`, and the representatives
  of `R_w` that `w` moves fail the challenge (`passes_iff`).
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

/-- The constant of Proposition I:2279. -/
def Cq : ℝ := 2

variable {g : TailoredGameData}

open Classical in
/-- The answer pair `(a, b)` violates a constraint at `(x, y)` whose word is `w`. -/
def ViolW (g : TailoredGameData) (x y : Fin (g.nV + 1)) (w : Word) (a b : Fin g.ansLen → Bool) :
    Prop :=
  ∃ e ∈ consAt g x y, consWord g x y e.2.2.2 = w ∧ e.2.2.1 = g.readable x a ++ g.readable y b ∧
    ¬TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true])

/-- The readable value `r` carries a constraint at `(x, y)` whose word is `w`. -/
def ReadW (g : TailoredGameData) (x y : Fin (g.nV + 1)) (w : Word) (r : List Bool) : Prop :=
  ∃ e ∈ consAt g x y, consWord g x y e.2.2.2 = w ∧ e.2.2.1 = r

theorem mem_consAt {x y : ℕ} {e : ℕ × ℕ × List Bool × List Bool} :
    e ∈ consAt g x y ↔ e ∈ g.cons ∧ e.1 = x ∧ e.2.1 = y := by
  simp [consAt]

namespace ZStrat

variable (S : ZStrat g)

open Classical in
/-- **A rejected answer pair violates a constraint** (union bound over the distinct words). -/
theorem rej_le_sum_viol (x y : Fin (g.nV + 1)) :
    S.rej x y ≤ ∑ w ∈ (consWords g x y).toFinset, ∑ a, ∑ b,
      (if ViolW g x y w a b then (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0) := by
  unfold rej
  have hswap : ∀ F : (Fin g.ansLen → Bool) → (Fin g.ansLen → Bool) → Word → ℝ,
      ∑ a, ∑ b, ∑ w ∈ (consWords g x y).toFinset, F a b w =
        ∑ w ∈ (consWords g x y).toFinset, ∑ a, ∑ b, F a b w := by
    intro F
    calc ∑ a, ∑ b, ∑ w ∈ (consWords g x y).toFinset, F a b w
        = ∑ a, ∑ w ∈ (consWords g x y).toFinset, ∑ b, F a b w :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine le_of_le_of_eq (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    (?_ : (if g.Accepts x y a b then (0 : ℝ) else 1) *
      ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ)) ≤ ∑ w ∈ (consWords g x y).toFinset,
        if ViolW g x y w a b then (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0))
    (hswap fun a b w =>
      if ViolW g x y w a b then (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0)
  have hτ : 0 ≤ (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) :=
    div_nonneg (S.re_trace_proj_mul_proj_nonneg x y a b) (Nat.cast_nonneg _)
  have hnn : 0 ≤ ∑ w ∈ (consWords g x y).toFinset,
      (if ViolW g x y w a b then (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0) :=
    Finset.sum_nonneg fun w _ => by split_ifs <;> simp [hτ]
  by_cases hA : g.Accepts x y a b
  · rw [if_pos hA, zero_mul]
    exact hnn
  rw [if_neg hA, one_mul]
  by_cases hbad : (x = y ∧ a ≠ b) ∨ ¬g.WellFormatted x a ∨ ¬g.WellFormatted y b
  · have h0 : S.proj x a * S.proj y b = 0 := by
      rcases hbad with ⟨rfl, hab⟩ | ha | hb
      · exact S.proj_mul_proj_of_ne x hab
      · rw [S.proj_eq_zero_of_not_wellFormatted x a ha, Matrix.zero_mul]
      · rw [S.proj_eq_zero_of_not_wellFormatted y b hb, Matrix.mul_zero]
    rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div]
    exact Finset.sum_nonneg fun w _ => by split_ifs <;> rfl
  push Not at hbad
  obtain ⟨hxy, ha, hb⟩ := hbad
  have hviol : ∃ e ∈ g.cons, e.1 = x.val ∧ e.2.1 = y.val ∧
      e.2.2.1 = g.readable x a ++ g.readable y b ∧
      ¬TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true]) := by
    by_contra hcon
    push Not at hcon
    exact hA ⟨hxy, ha, hb, fun e he h1 h2 h3 => hcon e he h1 h2 h3⟩
  obtain ⟨e, he, h1, h2, h3, h4⟩ := hviol
  have he' : e ∈ consAt g x y := mem_consAt.mpr ⟨he, h1, h2⟩
  have hw : consWord g x y e.2.2.2 ∈ (consWords g x y).toFinset :=
    List.mem_toFinset.mpr (consWord_mem_consWords he')
  refine le_trans ?_ (Finset.single_le_sum (f := fun w =>
    if ViolW g x y w a b then (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0)
    (fun w _ => by split_ifs <;> simp [hτ]) hw)
  rw [if_pos ⟨e, he', rfl, h3, h4⟩]

open Classical in
/-- **The probability of violating a constraint with word `w`, by the trace identity**, for a
matrix `M` that is the matrix of every constraint with word `w`. -/
theorem sum_viol_eq (x y : Fin (g.nV + 1)) (w : Word) (M : Matrix (Fin S.m) (Fin S.m) ℂ)
    (hM : ∀ e ∈ consAt g x y, consWord g x y e.2.2.2 = w → S.consMat x y e.2.2.2 = M) :
    ∑ a, ∑ b, (if ViolW g x y w a b then
        (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0) =
      (∑ j, if ReadW g x y w (S.rsgn x j ++ S.rsgn y j) then
        ((1 / 2 : ℂ) * (1 - M j j)) else 0).re / (S.m : ℝ) := by
  have key : ∀ a b, (if ViolW g x y w a b then
      (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0) =
      (if ReadW g x y w (g.readable x a ++ g.readable y b) then
        (S.proj x a * ((1 / 2 : ℂ) • (1 - M)) * S.proj y b).trace else 0).re / (S.m : ℝ) := by
    intro a b
    by_cases hV : ViolW g x y w a b
    · obtain ⟨e, he, hw, hr, hs⟩ := hV
      rw [if_pos ⟨e, he, hw, hr, hs⟩, if_pos ⟨e, he, hw, hr⟩, ← hM e he hw,
        ← S.ite_satisfies_smul, if_neg hs, one_smul]
    · rw [if_neg hV]
      by_cases hR : ReadW g x y w (g.readable x a ++ g.readable y b)
      · obtain ⟨e, he, hw, hr⟩ := hR
        have hs : TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true]) := by
          by_contra hs; exact hV ⟨e, he, hw, hr, hs⟩
        rw [if_pos ⟨e, he, hw, hr⟩, ← hM e he hw, ← S.ite_satisfies_smul, if_pos hs,
          zero_smul, Matrix.trace_zero, Complex.zero_re, zero_div]
      · rw [if_neg hR, Complex.zero_re, zero_div]
  simp_rw [key, ← Finset.sum_div, ← Complex.re_sum]
  congr 2
  rw [S.sum_trace_proj_mul_mul_proj x y (ReadW g x y w)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq]
  · rfl

end ZStrat

/-! ## The quotient strategy -/

section Quotient

variable {σ : FiniteAction (nGen g)} (hσ : Checks g σ)
include hσ

theorem unat_quotStrat (z : Fin (g.nV + 1)) (i : ℕ) (hi : i < g.lenAt z.val) :
    (quotStrat σ hσ).Unat z i = (indF σ (genPerm σ (genX g z.val i))).toMatrix := by
  unfold ZStrat.Unat
  rw [dif_pos (hi.trans_le (lenAt_le_ansLen_fin g z))]
  show quotU σ z _ = _
  unfold quotU
  rw [if_pos hi]

theorem consMat_quotStrat (x y : Fin (g.nV + 1)) (c : List Bool) :
    (quotStrat σ hσ).consMat x y c =
      (wordSP (fun k => indF σ (genPerm σ k)) (consWord g x y c)).toMatrix :=
  ((quotStrat σ hσ).toMatrix_wordSP_consWord x y _ (toMatrix_indF_J hσ)
    (fun z i hi => (unat_quotStrat hσ z i hi).symm) c).symm

omit hσ in
theorem mem_consWord {x y : Fin (g.nV + 1)} {c : List Bool} {l : Letter}
    (hl : l ∈ consWord g x y c) :
    l = (genJ, false) ∨ ∃ z : Fin (g.nV + 1), ∃ i < g.lenAt z.val, l = (genX g z.val i, false) := by
  unfold consWord at hl
  by_cases hc : c.length = g.lenAt x.val + g.lenAt y.val + 1
  · rw [if_pos hc] at hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · by_cases hJ : c.getD (g.lenAt x.val + g.lenAt y.val) false = true
      · rw [if_pos hJ] at hl
        left; simpa [wJ, genW] using hl
      · rw [if_neg hJ] at hl
        simp at hl
    · obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hl
      right
      exact ⟨x, i, List.mem_range.mp (List.mem_filter.mp hi).1, by simpa [wX, genW] using hl⟩
    · obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hl
      right
      exact ⟨y, i, List.mem_range.mp (List.mem_filter.mp hi).1, by simpa [wX, genW] using hl⟩
  · rw [if_neg hc] at hl
    left; simpa [wJ, genW] using hl

theorem indF_wordPerm (w : Word)
    (hw : ∀ l ∈ w, l.2 = false ∧ CommJ (genPerm σ genJ) (genPerm σ l.1)) :
    CommJ (genPerm σ genJ) (σ.wordPerm w) ∧
      indF σ (σ.wordPerm w) = wordSP (fun k => indF σ (genPerm σ k)) w := by
  induction w with
  | nil => exact ⟨CommJ.one, by rw [wordPerm_nil, indF_one hσ, wordSP_nil]⟩
  | cons l w ih =>
    obtain ⟨hc, hi⟩ := ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    obtain ⟨hl2, hl1⟩ := hw l List.mem_cons_self
    have hlp : σ.letterPerm l = genPerm σ l.1 := by
      obtain ⟨k, b⟩ := l
      simp only at hl2
      rw [hl2, letterPerm_eq]
      rfl
    rw [wordPerm_cons, hlp]
    refine ⟨hl1.mul hc, ?_⟩
    rw [indF_mul hσ hl1 hc, hi]
    simp [wordSP, hl2]

theorem consWord_indF (x y : Fin (g.nV + 1)) (c : List Bool) :
    CommJ (genPerm σ genJ) (σ.wordPerm (consWord g x y c)) ∧
      (quotStrat σ hσ).consMat x y c = (indF σ (σ.wordPerm (consWord g x y c))).toMatrix := by
  have hw : ∀ l ∈ consWord g x y c, l.2 = false ∧ CommJ (genPerm σ genJ) (genPerm σ l.1) := by
    intro l hl
    rcases mem_consWord hl with rfl | ⟨z, i, hi, rfl⟩
    · exact ⟨rfl, CommJ.self⟩
    · exact ⟨rfl, hσ.commJ_X z.isLt hi⟩
  obtain ⟨hc, he⟩ := indF_wordPerm hσ _ hw
  exact ⟨hc, by rw [consMat_quotStrat hσ, he]⟩

theorem rbit_quotStrat (x : Fin (g.nV + 1)) (i : ℕ) (hi : i < g.lenRAt x.val)
    (j : Fin (quotStrat σ hσ).m) :
    (quotStrat σ hσ).rbit x i j =
      decide (genPerm σ (genX g x.val i) (repPt σ j) ≠ repPt σ j) := by
  have hi' : i < g.lenAt x.val := lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hc := hσ.commJ_X x.isLt hi'
  have hr := hσ.readable' x.isLt hi
  have key : ∀ j' : Fin (Fintype.card (Reps (genPerm σ genJ))),
      (indF σ (genPerm σ (genX g x.val i))).toMatrix j' j' =
        bitSign (decide (genPerm σ (genX g x.val i) (repPt σ j') ≠ repPt σ j')) := by
    intro j'
    rw [toMatrix_apply_self, indF_perm_eq_one hσ hc hr, indF_sign_eq hσ hc hr]
    simp
  unfold ZStrat.rbit
  rw [dif_pos (hi'.trans_le (lenAt_le_ansLen_fin g x))]
  show decide (quotU σ x _ j j = -1) = _
  simp only [quotU, hi', ite_true]
  rw [key j]
  by_cases h : genPerm σ (genX g x.val i) (repPt σ j) = repPt σ j <;> norm_num [h, bitSign]

theorem rsgn_quotStrat (x y : Fin (g.nV + 1)) (j : Fin (quotStrat σ hσ).m) :
    (quotStrat σ hσ).rsgn x j ++ (quotStrat σ hσ).rsgn y j = rdv σ x y (repPt σ j) := by
  simp only [ZStrat.rsgn, rdv, readVars, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [rbit_quotStrat hσ x i (List.mem_range.mp hi)]
    simp
  · refine List.map_congr_left fun i hi => ?_
    rw [rbit_quotStrat hσ y i (List.mem_range.mp hi)]
    simp

omit hσ in
/-- The failure probability of a challenge. -/
theorem one_sub_passProb (K : List Word) (cl : List (List (ℕ × Bool))) :
    1 - σ.passProb K cl =
      ((Finset.univ.filter fun p => ¬σ.Passes K cl p).card : ℝ) / σ.N := by
  have hN : (σ.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.N_pos.ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin σ.N)))
    (fun p => σ.Passes K cl p)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' : (σ.N : ℝ) = ((Finset.univ.filter fun p => σ.Passes K cl p).card : ℝ) +
      ((Finset.univ.filter fun p => ¬σ.Passes K cl p).card : ℝ) := by exact_mod_cast h.symm
  unfold FiniteAction.passProb
  rw [eq_div_iff hN, sub_mul, div_mul_cancel₀ _ hN, one_mul, h']
  ring

open Classical in
/-- **The rejection probability of the quotient strategy at a question pair** is at most
`2 |consWords|` times the failure probability of the challenge. -/
theorem rej_quotStrat_le (x y : Fin (g.nV + 1)) :
    (quotStrat σ hσ).rej x y ≤
      2 * (consWords g x y).length * (1 - σ.passProb (words g x y) (clauses g x y)) := by
  set F := Finset.univ.filter fun p => ¬σ.Passes (words g x y) (clauses g x y) p
  have hm : (0 : ℝ) < (quotStrat σ hσ).m := Nat.cast_pos.mpr (quotStrat σ hσ).m_pos
  have hNm : (σ.N : ℝ) ≤ 2 * (quotStrat σ hσ).m := by
    exact_mod_cast card_le_two_mul_card_reps hσ.ffInvol
  -- each distinct word contributes at most `2 (1 - passProb)`
  have hw : ∀ w ∈ (consWords g x y).toFinset, ∑ a, ∑ b,
      (if ViolW g x y w a b then ((quotStrat σ hσ).proj x a * (quotStrat σ hσ).proj y b).trace.re / ((quotStrat σ hσ).m : ℝ) else 0) ≤
        2 * (1 - σ.passProb (words g x y) (clauses g x y)) := by
    intro w hw
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
    obtain ⟨hcomm, hM₀⟩ := consWord_indF hσ x y e₀.2.2.2
    rw [(quotStrat σ hσ).sum_viol_eq x y _ _ (fun e he hew => by
      rw [(consWord_indF hσ x y e.2.2.2).2, hew, ← hM₀])]
    rw [one_sub_passProb, Complex.re_sum]
    -- the diagonal bound
    have hdiag : ∀ j, (if ReadW g x y (consWord g x y e₀.2.2.2) ((quotStrat σ hσ).rsgn x j ++ (quotStrat σ hσ).rsgn y j) then
        (1 / 2 : ℂ) * (1 - (quotStrat σ hσ).consMat x y e₀.2.2.2 j j) else 0).re ≤
          if ¬σ.Passes (words g x y) (clauses g x y) (repPt σ j) then 1 else 0 := by
      intro j
      by_cases hR : ReadW g x y (consWord g x y e₀.2.2.2) ((quotStrat σ hσ).rsgn x j ++ (quotStrat σ hσ).rsgn y j)
      · rw [if_pos hR, hM₀]
        refine (re_one_sub_toMatrix_apply_self_le
          (indF σ (σ.wordPerm (consWord g x y e₀.2.2.2))) j).trans ?_
        by_cases hP : σ.Passes (words g x y) (clauses g x y) (repPt σ j)
        · obtain ⟨e, he, hew, her⟩ := hR
          rw [rsgn_quotStrat hσ] at her
          have hfix := (passes_iff hσ x.isLt y.isLt _).mp hP e he her
          rw [if_pos ((indF_fix_iff hσ hcomm j).mpr (hew ▸ hfix))]
          rw [if_neg (not_not.mpr hP)]
        · rw [if_pos hP]
          split_ifs <;> norm_num
      · rw [if_neg hR, Complex.zero_re]
        split_ifs <;> norm_num
    have hN : (0 : ℝ) < σ.N := Nat.cast_pos.mpr σ.N_pos
    have hc : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    have hsum : (∑ j, (if ReadW g x y (consWord g x y e₀.2.2.2) ((quotStrat σ hσ).rsgn x j ++ (quotStrat σ hσ).rsgn y j) then
        (1 / 2 : ℂ) * (1 - (quotStrat σ hσ).consMat x y e₀.2.2.2 j j) else 0).re) ≤ F.card := by
      calc _ ≤ ∑ j : Fin (quotStrat σ hσ).m,
            (if ¬σ.Passes (words g x y) (clauses g x y) (repPt σ j) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun j _ => hdiag j
        _ = ((Finset.univ.filter fun j : Fin (quotStrat σ hσ).m =>
              ¬σ.Passes (words g x y) (clauses g x y) (repPt σ j)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ F.card := by
            exact_mod_cast Finset.card_le_card_of_injOn (repPt σ)
              (fun j hj => by
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, F]
                  at hj ⊢
                exact hj)
              (fun j _ k _ hjk => (repEquiv σ).symm.injective (Subtype.val_injective hjk))
    calc _ ≤ (F.card : ℝ) / (quotStrat σ hσ).m := div_le_div_of_nonneg_right hsum hm.le
      _ ≤ 2 * ((F.card : ℝ) / σ.N) := by
        rw [div_le_iff₀ hm]
        calc (F.card : ℝ) = F.card / σ.N * σ.N := by field_simp
          _ ≤ F.card / σ.N * (2 * (quotStrat σ hσ).m) := mul_le_mul_of_nonneg_left hNm (div_nonneg hc hN.le)
          _ = 2 * (F.card / σ.N) * (quotStrat σ hσ).m := by ring
  calc (quotStrat σ hσ).rej x y ≤ ∑ w ∈ (consWords g x y).toFinset,
        2 * (1 - σ.passProb (words g x y) (clauses g x y)) :=
        ((quotStrat σ hσ).rej_le_sum_viol x y).trans (Finset.sum_le_sum hw)
    _ = 2 * (consWords g x y).length * (1 - σ.passProb (words g x y) (clauses g x y)) := by
        rw [Finset.sum_const, List.toFinset_card_of_nodup
          (show (consWords g x y).Nodup from List.nodup_dedup _), nsmul_eq_mul]
        ring

end Quotient

/-! ## Proposition I:2279 -/

theorem length_consWords_le_pow (x y : Fin (g.nV + 1)) :
    ((consWords g x y).length : ℝ) ≤ 2 ^ (2 * (g.ansLen + 1)) := by
  have h := length_consWords_le' (g := g) x y
  have hx := lenAt_le_ansLen_fin g x
  have hy := lenAt_le_ansLen_fin g y
  have h2 : 2 ^ (g.lenAt x + g.lenAt y + 1) + 1 ≤ 2 ^ (2 * (g.ansLen + 1)) := by
    have h3 : 2 ^ (g.lenAt x + g.lenAt y + 1) ≤ 2 ^ (2 * g.ansLen + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 1 ≤ 2 ^ (2 * g.ansLen + 1) := Nat.one_le_two_pow
    calc _ ≤ 2 ^ (2 * g.ansLen + 1) + 2 ^ (2 * g.ansLen + 1) := by omega
      _ = 2 ^ (2 * (g.ansLen + 1)) := by ring
  exact_mod_cast h.trans h2

theorem passProb_le_one {n : ℕ} (σ : FiniteAction n) (K : List Word)
    (cl : List (List (ℕ × Bool))) : σ.passProb K cl ≤ 1 := by
  unfold FiniteAction.passProb
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have := Finset.card_filter_le (Finset.univ : Finset (Fin σ.N)) (fun x => σ.Passes K cl x)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- **Soundness half of Proposition I:2279**: an action passing Checks 1–3 everywhere loses the
game at most `Cq · 2^{2(Λ+1)}` times as often as it loses the test. -/
theorem gameValue_ge_of_checks (g : TailoredGameData) (σ : FiniteAction (nGen g))
    (hσ : Checks g σ) :
    1 - Cq * 2 ^ (2 * (g.ansLen + 1)) * (1 - (assocTest g).value σ) ≤
      HaltingGameValue.gameValue g.toGame := by
  set K : ℝ := Cq * 2 ^ (2 * (g.ansLen + 1))
  have hrej : ∀ x y : Fin (g.nV + 1), (quotStrat σ hσ).rej x y ≤
      K * (1 - σ.passProb (words g x y) (clauses g x y)) := by
    intro x y
    refine (rej_quotStrat_le hσ x y).trans ?_
    have h1 : 0 ≤ 1 - σ.passProb (words g x y) (clauses g x y) := by
      linarith [passProb_le_one σ (words g x y) (clauses g x y)]
    have h2 := length_consWords_le_pow (g := g) x y
    simp only [K, Cq]
    exact mul_le_mul_of_nonneg_right (by linarith) h1
  calc 1 - K * (1 - (assocTest g).value σ)
      = ∑ x, ∑ y, g.toGame.μ x y * (1 - K * (1 - σ.passProb (words g x y) (clauses g x y))) := by
        have e : ∀ x y : Fin (g.nV + 1),
            g.toGame.μ x y * (1 - K * (1 - σ.passProb (words g x y) (clauses g x y))) =
              (1 - K) * g.toGame.μ x y +
                K * (g.toGame.μ x y * σ.passProb (words g x y) (clauses g x y)) :=
          fun x y => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, g.toGame.μ_sum_one]
        rw [value_eq_sum σ]
        ring
    _ ≤ ∑ x, ∑ y, g.toGame.μ x y * (1 - (quotStrat σ hσ).rej x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (by linarith [hrej x y]) (g.toGame.μ_nonneg x y)
    _ = (quotStrat σ hσ).value := ((quotStrat σ hσ).value_eq_sum_rej).symm
    _ ≤ HaltingGameValue.gameValue g.toGame := (quotStrat σ hσ).value_le_gameValue


end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.TraceComplete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Completeness of the associated test (Theorem I:2126 (1))

A perfect Z-aligned permutation strategy of `g` gives an action of value `1` on the associated
test (`exists_value_one_of_hasPerfectZPC`). A signed permutation `s` of `Fin m` is a permutation
`liftSP s` of `Bool × Fin m`, `(b, j) ↦ (b ⊕ s_j, s(j))`, multiplicatively; the action lets the
generator `J` act as the lift of `-1` and `X(x, i)` as the lift of the signed permutation of
`U x i`, on `Fin (2m) ≃ Bool × Fin m`. It passes Checks 1–3, and a point `(b, j)` passes the
challenge at `(x, y)` when every constraint word of the readable class of `j` fixes `(b, j)`:
when the matrix of the word has `1` at `(j, j)`. The trace identity at value `1` gives exactly
this for the pairs of positive weight (`consMat_apply_self_eq_one`). Commutation along edges is
not used.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue

/-! ## Lifting signed permutations -/

section Lift

variable {Ω : Type*}

/-- A signed permutation of `Ω` as a permutation of `Bool × Ω`. -/
def liftSP (s : SignedPerm Ω) : Equiv.Perm (Bool × Ω) where
  toFun q := (xor q.1 (s.sign q.2), s.perm q.2)
  invFun q := (xor q.1 (s.sign (s.perm⁻¹ q.2)), s.perm⁻¹ q.2)
  left_inv q := by simp
  right_inv q := by simp

@[simp] theorem liftSP_apply (s : SignedPerm Ω) (b : Bool) (j : Ω) :
    liftSP s (b, j) = (xor b (s.sign j), s.perm j) := rfl

theorem liftSP_mul (s t : SignedPerm Ω) : liftSP (s * t) = liftSP s * liftSP t := by
  ext ⟨b, j⟩
  · simp only [liftSP_apply, SignedPerm.mul_sign, SignedPerm.mul_perm, Equiv.Perm.mul_apply]
    cases b <;> cases s.sign (t.perm j) <;> cases t.sign j <;> rfl
  · simp

theorem liftSP_one : liftSP (1 : SignedPerm Ω) = 1 := by
  ext ⟨b, j⟩ <;> simp

/-- The lift as a homomorphism to the permutations of `Fin N`, along `e`. -/
def liftHom {N : ℕ} (e : Bool × Ω ≃ Fin N) : SignedPerm Ω →* Equiv.Perm (Fin N) where
  toFun s := e.permCongr (liftSP s)
  map_one' := by rw [liftSP_one]; ext p; simp [Equiv.permCongr_apply]
  map_mul' s t := by rw [liftSP_mul, Equiv.permCongr_mul]

theorem liftHom_apply {N : ℕ} (e : Bool × Ω ≃ Fin N) (s : SignedPerm Ω) (b : Bool) (j : Ω) :
    liftHom e s (e (b, j)) = e (xor b (s.sign j), s.perm j) := by
  simp [liftHom, Equiv.permCongr_apply]

theorem liftHom_fix_iff {N : ℕ} (e : Bool × Ω ≃ Fin N) (s : SignedPerm Ω) (b : Bool) (j : Ω) :
    liftHom e s (e (b, j)) = e (b, j) ↔ s.perm j = j ∧ s.sign j = false := by
  rw [liftHom_apply, e.apply_eq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by cases b <;> cases h : s.sign j <;> simp_all⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem negOne_mul_negOne : (SignedPerm.negOne : SignedPerm Ω) * SignedPerm.negOne = 1 := by
  ext j <;> simp [SignedPerm.negOne]

end Lift

theorem re_half_one_sub_eq_zero {Ω : Type*} [DecidableEq Ω] (s : SignedPerm Ω) (j : Ω)
    (h : ((1 / 2 : ℂ) * (1 - s.toMatrix j j)).re = 0) : s.perm j = j ∧ s.sign j = false := by
  rw [toMatrix_apply_self] at h
  by_cases hp : s.perm j = j
  · cases hs : s.sign j
    · exact ⟨hp, rfl⟩
    · simp [hp, hs, bitSign] at h
  · simp [hp] at h

/-! ## The action of a Z-aligned permutation strategy -/

namespace ZStrat

variable {g : TailoredGameData} (S : ZStrat g)

/-- The signed permutation of an observable. -/
noncomputable def spU (x : Fin (g.nV + 1)) (i : Fin g.ansLen) : SignedPerm (Fin S.m) :=
  Classical.choose (isSignedPerm_iff.mp (S.signedPerm x i))

theorem toMatrix_spU (x : Fin (g.nV + 1)) (i : Fin g.ansLen) : (S.spU x i).toMatrix = S.U x i :=
  Classical.choose_spec (isSignedPerm_iff.mp (S.signedPerm x i))

/-- The signed permutation of each generator: `-1` for `J`, that of `U x i` for `X(x, i)`. -/
noncomputable def genSP (k : ℕ) : SignedPerm (Fin S.m) :=
  if k = 0 then SignedPerm.negOne
  else if h : (k - 1) / g.ansLen < g.nV + 1 ∧ (k - 1) % g.ansLen < g.ansLen then
    S.spU ⟨(k - 1) / g.ansLen, h.1⟩ ⟨(k - 1) % g.ansLen, h.2⟩
  else 1

theorem genSP_J : S.genSP genJ = SignedPerm.negOne := rfl

theorem genSP_X (x : Fin (g.nV + 1)) (i : Fin g.ansLen) :
    S.genSP (genX g x.val i.val) = S.spU x i := by
  have hΛ : 0 < g.ansLen := i.pos
  have hk : genX g x.val i.val - 1 = x.val * g.ansLen + i.val := by unfold genX; omega
  have hdiv : (x.val * g.ansLen + i.val) / g.ansLen = x.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΛ, Nat.div_eq_of_lt i.isLt, zero_add]
  have hmod : (x.val * g.ansLen + i.val) % g.ansLen = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  unfold genSP
  rw [if_neg (by unfold genX; omega)]
  simp only [hk, hdiv, hmod, x.isLt, i.isLt, and_self, dite_true]

theorem genSP_of_ge (k : ℕ) (hk : nGen g ≤ k) : S.genSP k = 1 := by
  unfold genSP nGen at *
  rw [if_neg (by omega)]
  rw [dif_neg]
  rintro ⟨h1, h2⟩
  have hΛ : 0 < g.ansLen := Nat.pos_of_ne_zero fun h => by simp [h] at h2
  have : (g.nV + 1) * g.ansLen ≤ k - 1 := by omega
  have := (Nat.le_div_iff_mul_le hΛ).mpr this
  omega

theorem toMatrix_genSP_X (z : Fin (g.nV + 1)) (i : ℕ) (hi : i < g.lenAt z.val) :
    (S.genSP (genX g z.val i)).toMatrix = S.Unat z i := by
  have hΛ : i < g.ansLen := hi.trans_le (lenAt_le_ansLen_fin g z)
  rw [show i = (⟨i, hΛ⟩ : Fin g.ansLen).val from rfl, genSP_X, toMatrix_spU]
  simp [ZStrat.Unat, hΛ]

theorem spU_mul_self (x : Fin (g.nV + 1)) (i : Fin g.ansLen) : S.spU x i * S.spU x i = 1 := by
  rw [← SignedPerm.toMatrix_inj, SignedPerm.toMatrix_mul, toMatrix_spU, SignedPerm.toMatrix_one,
    S.invol]

theorem spU_comm (x : Fin (g.nV + 1)) (i j : Fin g.ansLen) :
    S.spU x i * S.spU x j = S.spU x j * S.spU x i := by
  rw [← SignedPerm.toMatrix_inj, SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul, toMatrix_spU,
    toMatrix_spU, S.comm]

theorem spU_perm (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (hi : i.val < g.lenRAt x.val) :
    (S.spU x i).perm = 1 := by
  rw [← SignedPerm.isDiag_toMatrix_iff, toMatrix_spU]
  exact S.zAligned x i hi

/-- The points `Bool × Fin m` as `Fin (2m)`. -/
def ptEquiv (m : ℕ) : Bool × Fin m ≃ Fin (2 * m) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

/-- **The action of a Z-aligned permutation strategy.** -/
noncomputable abbrev toAction : FiniteAction (nGen g) where
  N := 2 * S.m
  N_pos := by have := S.m_pos; omega
  σ k := liftHom (ptEquiv S.m) (S.genSP k.val)

theorem genPerm_toAction (k : ℕ) :
    genPerm S.toAction k = liftHom (ptEquiv S.m) (S.genSP k) := by
  unfold genPerm FiniteAction.letterPerm
  by_cases hk : k < nGen g
  · simp [hk, toAction]
  · simp only [hk, dite_false, S.genSP_of_ge k (not_lt.mp hk), map_one]

theorem wordPerm_toAction (w : Word) :
    S.toAction.wordPerm w = liftHom (ptEquiv S.m) (wordSP S.genSP w) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨k, b⟩ := l
    rw [wordPerm_cons, ih, letterPerm_eq, genPerm_toAction]
    simp only [wordSP, List.map_cons, List.prod_cons, map_mul]
    cases b <;> simp

theorem exists_pt (p : Fin S.toAction.N) : ∃ b j, p = ptEquiv S.m (b, j) :=
  ⟨((ptEquiv S.m).symm p).1, ((ptEquiv S.m).symm p).2, by simp⟩

/-- **The action passes Checks 1–3.** -/
theorem checks_toAction : Checks g S.toAction where
  J_invol p := by
    rw [genPerm_toAction, genSP_J, ← Equiv.Perm.mul_apply, ← map_mul, negOne_mul_negOne, map_one,
      Equiv.Perm.one_apply]
  J_free p := by
    obtain ⟨b, j, rfl⟩ := S.exists_pt p
    rw [genPerm_toAction, genSP_J, Ne, liftHom_fix_iff]
    simp [SignedPerm.negOne]
  J_comm x i hx hi := by
    rw [genPerm_toAction, genPerm_toAction, ← map_mul, ← map_mul, genSP_J, SignedPerm.negOne_comm]
  X_invol x i hx hi p := by
    have hΛ : i < g.ansLen := hi.trans_le (lenAt_le_ansLen_fin g ⟨x, hx⟩)
    rw [genPerm_toAction, ← Equiv.Perm.mul_apply, ← map_mul,
      show x = (⟨x, hx⟩ : Fin (g.nV + 1)).val from rfl,
      show i = (⟨i, hΛ⟩ : Fin g.ansLen).val from rfl, genSP_X, spU_mul_self, map_one,
      Equiv.Perm.one_apply]
  X_comm x i i' hx hi hi' := by
    have hΛ : i < g.ansLen := hi.trans_le (lenAt_le_ansLen_fin g ⟨x, hx⟩)
    have hΛ' : i' < g.ansLen := hi'.trans_le (lenAt_le_ansLen_fin g ⟨x, hx⟩)
    rw [genPerm_toAction, genPerm_toAction, ← map_mul, ← map_mul,
      show x = (⟨x, hx⟩ : Fin (g.nV + 1)).val from rfl,
      show i = (⟨i, hΛ⟩ : Fin g.ansLen).val from rfl,
      show i' = (⟨i', hΛ'⟩ : Fin g.ansLen).val from rfl, genSP_X, genSP_X, spU_comm]
  readable x i hx hi p := by
    obtain ⟨b, j, rfl⟩ := S.exists_pt p
    have hΛ : i < g.ansLen :=
      (lt_of_lt_of_le hi (Nat.le_add_right _ _)).trans_le (lenAt_le_ansLen_fin g ⟨x, hx⟩)
    rw [genPerm_toAction, genPerm_toAction, genSP_J,
      show x = (⟨x, hx⟩ : Fin (g.nV + 1)).val from rfl,
      show i = (⟨i, hΛ⟩ : Fin g.ansLen).val from rfl, genSP_X, liftHom_apply, liftHom_apply,
      S.spU_perm _ _ hi]
    cases S.spU ⟨x, hx⟩ ⟨i, hΛ⟩ |>.sign j <;> simp [SignedPerm.negOne]

theorem rbit_eq (x : Fin (g.nV + 1)) (i : ℕ) (hi : i < g.lenRAt x.val) (j : Fin S.m) :
    S.rbit x i j = (S.genSP (genX g x.val i)).sign j := by
  have hΛ : i < g.ansLen :=
    (lt_of_lt_of_le hi (Nat.le_add_right _ _)).trans_le (lenAt_le_ansLen_fin g x)
  rw [show i = (⟨i, hΛ⟩ : Fin g.ansLen).val from rfl, genSP_X]
  unfold ZStrat.rbit
  rw [dif_pos hΛ, ← toMatrix_spU, toMatrix_apply_self, S.spU_perm x _ hi]
  simp only [Equiv.Perm.coe_one, id, ite_true]
  cases (S.spU x ⟨i, hΛ⟩).sign j <;> norm_num [bitSign]

theorem rdv_toAction (x y : Fin (g.nV + 1)) (b : Bool) (j : Fin S.m) :
    rdv S.toAction x y (ptEquiv S.m (b, j)) = S.rsgn x j ++ S.rsgn y j := by
  simp only [ZStrat.rsgn, rdv, readVars, List.map_append, List.map_map]
  have key : ∀ z : Fin (g.nV + 1), ∀ i ∈ List.range (g.lenRAt z.val),
      decide (S.toAction.wordPerm (wX g z.val i) (ptEquiv S.m (b, j)) ≠ ptEquiv S.m (b, j)) =
        S.rbit z i j := by
    intro z i hi
    have hi' := List.mem_range.mp hi
    have hΛ : i < g.ansLen :=
      (lt_of_lt_of_le hi' (Nat.le_add_right _ _)).trans_le (lenAt_le_ansLen_fin g z)
    have hX := S.genSP_X z ⟨i, hΛ⟩
    simp only at hX
    rw [S.rbit_eq z i hi', wordPerm_wX, genPerm_toAction]
    simp only [ne_eq, liftHom_fix_iff]
    rw [hX, S.spU_perm z _ hi']
    cases (S.spU z ⟨i, hΛ⟩).sign j <;> simp
  congr 1
  · exact List.map_congr_left (key x)
  · exact List.map_congr_left (key y)

theorem consMat_eq (x y : Fin (g.nV + 1)) (c : List Bool) :
    S.consMat x y c = (wordSP S.genSP (consWord g x y c)).toMatrix :=
  (S.toMatrix_wordSP_consWord x y _ (by rw [genSP_J, SignedPerm.toMatrix_negOne])
    (fun z i hi => S.toMatrix_genSP_X z i hi) c).symm

open Classical in
/-- **At value `1`, every constraint word of a pair of positive weight has `1` on the diagonal of
its readable class.** -/
theorem consMat_apply_self_eq_one (hS : S.value = 1) (x y : Fin (g.nV + 1))
    (hμ : 0 < g.toGame.μ x y) {e : ℕ × ℕ × List Bool × List Bool} (he : e ∈ consAt g x y)
    (j : Fin S.m) (hj : S.rsgn x j ++ S.rsgn y j = e.2.2.1) :
    (wordSP S.genSP (consWord g x y e.2.2.2)).perm j = j ∧
      (wordSP S.genSP (consWord g x y e.2.2.2)).sign j = false := by
  -- the rejection probability vanishes
  have hrej : S.rej x y = 0 := by
    have hsum : ∑ x, ∑ y, g.toGame.μ x y * S.rej x y = 0 := by
      have h := S.value_eq_sum_rej
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, g.toGame.μ_sum_one] at h
      linarith
    have hnn : ∀ x y, 0 ≤ g.toGame.μ x y * S.rej x y :=
      fun x y => mul_nonneg (g.toGame.μ_nonneg x y) (S.rej_nonneg x y)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hnn x y).mp hsum x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).mp h1 y (Finset.mem_univ _)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hμ.ne'
    · exact h
  set w := consWord g x y e.2.2.2
  set M := (wordSP S.genSP w).toMatrix
  -- the violations of the word `w` have probability zero
  have hviol : ∑ a, ∑ b, (if ViolW g x y w a b then
      (S.proj x a * S.proj y b).trace.re / (S.m : ℝ) else 0) = 0 := by
    refine le_antisymm (le_of_le_of_eq ?_ hrej) (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact div_nonneg (S.re_trace_proj_mul_proj_nonneg x y a b) (Nat.cast_nonneg _)
        · rfl)
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hV : ViolW g x y w a b
    · obtain ⟨e', he', hw', hr, hs⟩ := hV
      have hA : ¬g.Accepts x y a b := fun hA => by
        obtain ⟨h1, h2, h3⟩ := mem_consAt.mp he'
        exact hs (hA.2.2.2 e' h1 h2 h3 hr)
      rw [if_pos ⟨e', he', hw', hr, hs⟩, if_neg hA, one_mul]
    · rw [if_neg hV]
      exact mul_nonneg (by split_ifs <;> norm_num)
        (div_nonneg (S.re_trace_proj_mul_proj_nonneg x y a b) (Nat.cast_nonneg _))
  have h0 := S.sum_viol_eq x y w M (fun e' he' hw' => by rw [S.consMat_eq, hw'])
  rw [hviol] at h0
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have h1 := (div_eq_zero_iff.mp h0.symm).resolve_right hm.ne'
  rw [Complex.re_sum] at h1
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin S.m)), 0 ≤ (if ReadW g x y w (S.rsgn x j ++ S.rsgn y j)
      then (1 / 2 : ℂ) * (1 - M j j) else 0).re := fun j _ => by
    split_ifs
    · exact re_one_sub_toMatrix_apply_self_nonneg _ _
    · simp
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 j (Finset.mem_univ _)
  rw [if_pos ⟨e, he, rfl, hj.symm⟩] at h2
  exact re_half_one_sub_eq_zero _ j h2

end ZStrat

/-- **Completeness of the associated test** (Theorem I:2126 (1)): a tailored game with a perfect
Z-aligned permutation strategy (commuting along edges, which is not used) has an associated test
of value `1`. -/
theorem exists_value_one_of_hasPerfectZPC (g : TailoredGameData) (h : g.HasPerfectZPC) :
    ∃ σ : FiniteAction (nGen g), (assocTest g).value σ = 1 := by
  obtain ⟨S, hS⟩ := h
  have hZ : S.toZStrat.value = 1 := hS
  refine ⟨S.toZStrat.toAction, ?_⟩
  rw [value_eq_sum]
  have hpass : ∀ x y : Fin (g.nV + 1),
      g.toGame.μ x y * S.toZStrat.toAction.passProb (words g x y) (clauses g x y) =
        g.toGame.μ x y := by
    intro x y
    rcases (g.toGame.μ_nonneg x y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hall : ∀ p, S.toZStrat.toAction.Passes (words g x y) (clauses g x y) p := by
        intro p
        obtain ⟨b, j, rfl⟩ := S.toZStrat.exists_pt p
        rw [passes_iff S.toZStrat.checks_toAction x.isLt y.isLt]
        intro e he her
        rw [S.toZStrat.rdv_toAction] at her
        obtain ⟨h1, h2⟩ := S.toZStrat.consMat_apply_self_eq_one hZ x y hpos he j her.symm
        show S.toZStrat.toAction.wordPerm _ _ = _
        rw [S.toZStrat.wordPerm_toAction, liftHom_fix_iff]
        exact ⟨h1, h2⟩
      have hN : (S.toZStrat.toAction.N : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr S.toZStrat.toAction.N_pos.ne'
      unfold FiniteAction.passProb
      rw [Finset.filter_true_of_mem (fun p _ => hall p), Finset.card_univ, Fintype.card_fin,
        div_self hN, mul_one]
  simp only [hpass]
  exact g.toGame.μ_sum_one

end MIPRE.Tailored.Sofic

end

/- MIPRE.Foundations.ValueApprox.RawInt -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Integers and Gaussian integers as pairs of naturals

Mathlib's `Primrec` has no arithmetic on `ℤ` (and no `Primcodable ℤ`), so the enumeration behind
`lem:value-lower-approx` carries its integers as pairs of naturals: `PInt := ℕ × ℕ` denotes
`a - b`, and `GInt := PInt × PInt` denotes the Gaussian integer `m + n i`. Equality and order are
the semantic ones (`PInt.Eq'`, `PInt.Lt'`, `GInt.Eq'`), decidable and primitive recursive;
`PInt.toInt` and `GInt.toC` read the values off and commute with the operations provided. Every
function here is primitive recursive, with the proof next to the definition.
-/

namespace MIPRE.ValueApprox

/-! ## Integers -/

/-- An integer `a - b`, as the pair `(a, b)` of naturals. -/
abbrev PInt := ℕ × ℕ

namespace PInt

/-- The integer denoted. -/
def toInt (x : PInt) : ℤ := (x.1 : ℤ) - x.2

def zero : PInt := (0, 0)
def ofNat (n : ℕ) : PInt := (n, 0)
def ofInt (m : ℤ) : PInt := (m.toNat, (-m).toNat)
def add (x y : PInt) : PInt := (x.1 + y.1, x.2 + y.2)
def neg (x : PInt) : PInt := (x.2, x.1)
def mul (x y : PInt) : PInt := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def sum (l : List PInt) : PInt := l.foldr add zero

/-- Semantic equality of the denoted integers. -/
def Eq' (x y : PInt) : Prop := x.1 + y.2 = y.1 + x.2

/-- Semantic strict order of the denoted integers. -/
def Lt' (x y : PInt) : Prop := x.1 + y.2 < y.1 + x.2

instance : DecidableRel Eq' := fun x y => inferInstanceAs (Decidable (x.1 + y.2 = y.1 + x.2))
instance : DecidableRel Lt' := fun x y => inferInstanceAs (Decidable (x.1 + y.2 < y.1 + x.2))

@[simp] theorem toInt_zero : zero.toInt = 0 := by simp [toInt, zero]
@[simp] theorem toInt_ofNat (n : ℕ) : (ofNat n).toInt = n := by simp [toInt, ofNat]
@[simp] theorem toInt_ofInt (m : ℤ) : (ofInt m).toInt = m := by
  simp [toInt, ofInt]
@[simp] theorem toInt_add (x y : PInt) : (add x y).toInt = x.toInt + y.toInt := by
  simp [toInt, add]; ring
@[simp] theorem toInt_neg (x : PInt) : (neg x).toInt = -x.toInt := by simp [toInt, neg]
@[simp] theorem toInt_mul (x y : PInt) : (mul x y).toInt = x.toInt * y.toInt := by
  simp [toInt, mul]; ring
@[simp] theorem toInt_sum (l : List PInt) : (sum l).toInt = (l.map toInt).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
                   rw [toInt_add, ih]

theorem eq'_iff {x y : PInt} : Eq' x y ↔ x.toInt = y.toInt := by
  simp only [Eq', toInt]; omega
theorem lt'_iff {x y : PInt} : Lt' x y ↔ x.toInt < y.toInt := by
  simp only [Lt', toInt]; omega

theorem primrec_ofNat : Primrec ofNat := Primrec.pair Primrec.id (Primrec.const 0)
theorem primrec_add : Primrec₂ add :=
  Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
theorem primrec_neg : Primrec neg := Primrec.pair Primrec.snd Primrec.fst
theorem primrec_mul : Primrec₂ mul :=
  Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
theorem primrec_sum : Primrec sum :=
  Primrec.list_foldr Primrec.id (Primrec.const zero)
    (primrec_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
theorem primrecRel_eq' : PrimrecRel Eq' :=
  Primrec.eq.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
theorem primrecRel_lt' : PrimrecRel Lt' :=
  Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

end PInt

/-! ## Gaussian integers -/

/-- A Gaussian integer `m + n i`, as a pair of `PInt`s. -/
abbrev GInt := PInt × PInt

namespace GInt

/-- The complex number denoted. -/
def toC (z : GInt) : ℂ := (z.1.toInt : ℂ) + (z.2.toInt : ℂ) * Complex.I

def zero : GInt := (PInt.zero, PInt.zero)
def ofNat (n : ℕ) : GInt := (PInt.ofNat n, PInt.zero)
def ofInt (m n : ℤ) : GInt := (PInt.ofInt m, PInt.ofInt n)
def add (x y : GInt) : GInt := (PInt.add x.1 y.1, PInt.add x.2 y.2)
def mul (x y : GInt) : GInt :=
  (PInt.add (PInt.mul x.1 y.1) (PInt.neg (PInt.mul x.2 y.2)),
    PInt.add (PInt.mul x.1 y.2) (PInt.mul x.2 y.1))
def conj (x : GInt) : GInt := (x.1, PInt.neg x.2)
def sum (l : List GInt) : GInt := l.foldr add zero

/-- Semantic equality of the denoted Gaussian integers. -/
def Eq' (x y : GInt) : Prop := PInt.Eq' x.1 y.1 ∧ PInt.Eq' x.2 y.2

instance : DecidableRel Eq' := fun x y =>
  inferInstanceAs (Decidable (PInt.Eq' x.1 y.1 ∧ PInt.Eq' x.2 y.2))

@[simp] theorem re_toC (z : GInt) : (toC z).re = z.1.toInt := by simp [toC]
@[simp] theorem im_toC (z : GInt) : (toC z).im = z.2.toInt := by simp [toC]
@[simp] theorem toC_zero : toC zero = 0 := by simp [toC, zero]
@[simp] theorem toC_ofNat (n : ℕ) : toC (ofNat n) = n := by simp [toC, ofNat]
@[simp] theorem toC_ofInt (m n : ℤ) : toC (ofInt m n) = m + n * Complex.I := by
  simp [toC, ofInt]
@[simp] theorem toC_add (x y : GInt) : toC (add x y) = toC x + toC y := by
  apply Complex.ext <;> simp [add]
@[simp] theorem toC_mul (x y : GInt) : toC (mul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [mul, Complex.mul_re, Complex.mul_im]
  ring
@[simp] theorem toC_conj (x : GInt) : toC (conj x) = star (toC x) := by
  apply Complex.ext <;> simp [conj]
@[simp] theorem toC_sum (l : List GInt) : toC (sum l) = (l.map toC).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
                   rw [toC_add, ih]

theorem eq'_iff {x y : GInt} : Eq' x y ↔ toC x = toC y := by
  rw [Eq', PInt.eq'_iff, PInt.eq'_iff, Complex.ext_iff, re_toC, re_toC, im_toC, im_toC,
    Int.cast_inj, Int.cast_inj]

theorem primrec_ofNat : Primrec ofNat := Primrec.pair PInt.primrec_ofNat (Primrec.const PInt.zero)
theorem primrec_add : Primrec₂ add :=
  Primrec.pair (PInt.primrec_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (PInt.primrec_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
theorem primrec_mul : Primrec₂ mul :=
  Primrec.pair
    (PInt.primrec_add.comp
      (PInt.primrec_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (PInt.primrec_neg.comp
        (PInt.primrec_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
    (PInt.primrec_add.comp
      (PInt.primrec_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (PInt.primrec_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
theorem primrec_conj : Primrec conj := Primrec.pair Primrec.fst (PInt.primrec_neg.comp Primrec.snd)
theorem primrec_sum : Primrec sum :=
  Primrec.list_foldr Primrec.id (Primrec.const zero)
    (primrec_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
theorem primrecRel_eq' : PrimrecRel Eq' :=
  PrimrecPred.and (PInt.primrecRel_eq'.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (PInt.primrecRel_eq'.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

end GInt

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Approximating the quantum value from below

Groundwork for `lem:value-lower-approx`, the `MIP* ⊆ RE` direction: a machine that,
given a game `G` and a rational `t`, halts if and only if `val*(G) > t`. It enumerates
candidate strategies with Gaussian-rational entries, computes their values exactly, and
halts on a certificate; `val*` is by definition a supremum over finite-dimensional
tensor-product strategies (`MIPRE.quantumValue`), so no infinite-dimensional truncation
and no semidefinite programming enter.

The decomposition followed here is the one validated in the adversarial campaign
recorded in `vidick/mipre-proof` (ledger nodes `1.1.7.2.1` to `1.1.7.2.6`); see
`planning/ledger-informed-plan.md`. This file carries the part of node `1.1.7.2.1`
that makes the candidate set decidable: an operator-norm constraint on a Hermitian
matrix is equivalent to two positive-semidefiniteness tests, and positive
semidefiniteness of a Gaussian-rational Hermitian matrix is decidable.

Everything is stated through the quadratic form `⟨x| M |x⟩` rather than a matrix norm.
That is faithful — for Hermitian `M` the operator norm *is* the supremum of
`|⟨x| M |x⟩|` over unit `x` — and it keeps the statements independent of which of
Mathlib's several matrix-norm instances is in scope.
-/

namespace MIPRE.ValueApprox

open Matrix
open scoped ComplexOrder Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
/-- Shifting by a real multiple of the identity keeps a matrix Hermitian. -/
theorem isHermitian_realSmul_one_add {M : Matrix d d ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • (1 : Matrix d d ℂ) + M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM]
  simp

omit [Fintype d] in
/-- Likewise for the reflected shift. -/
theorem isHermitian_realSmul_one_sub {M : Matrix d d ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • (1 : Matrix d d ℂ) - M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM]
  simp

/-- The quadratic form of a shifted matrix splits. -/
theorem dotProduct_realSmul_one_add (c : ℂ) (M : Matrix d d ℂ) (x : d → ℂ) :
    star x ⬝ᵥ ((c • (1 : Matrix d d ℂ) + M) *ᵥ x)
      = c * (star x ⬝ᵥ x) + star x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The quadratic form of the reflected shift splits. -/
theorem dotProduct_realSmul_one_sub (c : ℂ) (M : Matrix d d ℂ) (x : d → ℂ) :
    star x ⬝ᵥ ((c • (1 : Matrix d d ℂ) - M) *ᵥ x)
      = c * (star x ⬝ᵥ x) - star x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- **Ledger node `1.1.7.2.1`, the norm constraint.** For a Hermitian `M` and a real
`c`, the two positive-semidefiniteness tests on `c·1 + M` and `c·1 - M` hold exactly
when the quadratic form of `M` is sandwiched by `±c⟨x|x⟩` — which for a Hermitian
matrix says `‖M‖ ≤ c`. This is what the enumeration of node `1.1.7.2.2` needs: its
constraint `‖∑ a A^x_a - 1‖ ≤ |A|η` is two psd tests, and psd of a Gaussian-rational
Hermitian matrix is decidable, so membership in the candidate set is decidable. -/
theorem posSemidef_realSmul_one_add_and_sub_iff {M : Matrix d d ℂ} (hM : M.IsHermitian)
    (c : ℝ) :
    (((c : ℂ) • (1 : Matrix d d ℂ) + M).PosSemidef ∧
        ((c : ℂ) • (1 : Matrix d d ℂ) - M).PosSemidef)
      ↔ ∀ x : d → ℂ, -((c : ℂ) * (star x ⬝ᵥ x)) ≤ star x ⬝ᵥ (M *ᵥ x) ∧
          star x ⬝ᵥ (M *ᵥ x) ≤ (c : ℂ) * (star x ⬝ᵥ x) := by
  constructor
  · intro ⟨hadd, hsub⟩ x
    have h1 := hadd.dotProduct_mulVec_nonneg x
    have h2 := hsub.dotProduct_mulVec_nonneg x
    rw [dotProduct_realSmul_one_add] at h1
    rw [dotProduct_realSmul_one_sub] at h2
    refine ⟨sub_nonneg.mp ?_, sub_nonneg.mp h2⟩
    rw [sub_neg_eq_add, add_comm]
    exact h1
  · intro h
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_realSmul_one_add hM c) fun x => ?_,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_realSmul_one_sub hM c) fun x => ?_⟩
    · rw [dotProduct_realSmul_one_add, add_comm, ← sub_neg_eq_add]
      exact sub_nonneg.mpr (h x).1
    · rw [dotProduct_realSmul_one_sub]
      exact sub_nonneg.mpr (h x).2

/-! ### Perturbing a candidate

Nodes `1.1.7.2.3` (stability) and `1.1.7.2.4` (density) both compare the value of an
approximate candidate with the value of an exact strategy nearby, and both do it by the
same algebra: split the difference of two Born expectations into a part where only the
operators moved and a part where only the state moved. The identities below are that
split, exactly and with no estimates in them; the analytic bounds of those two nodes are
obtained by bounding each term separately. -/

/-- A difference of Kronecker products splits over the two factors. This is what lets the
two players' operators be perturbed one at a time. -/
theorem kronecker_sub_kronecker {dA dB : Type*} (A A' : Matrix dA dA ℂ) (B B' : Matrix dB dB ℂ) :
    A ⊗ₖ B - A' ⊗ₖ B' = (A - A') ⊗ₖ B + A' ⊗ₖ (B - B') := by
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

omit [DecidableEq d] in
/-- **The perturbation split.** The difference of the Born expectations of `(M, ψ)` and
`(N, φ)` is an operator term, in which only `M - N` appears, plus two state terms, in which
only `ψ - φ` appears. Exact: no norms and no estimates. -/
theorem dotProduct_mulVec_perturb (M N : Matrix d d ℂ) (ψ φ : d → ℂ) :
    star ψ ⬝ᵥ (M *ᵥ ψ) - star φ ⬝ᵥ (N *ᵥ φ)
      = star ψ ⬝ᵥ ((M - N) *ᵥ ψ) + star (ψ - φ) ⬝ᵥ (N *ᵥ ψ)
        + star φ ⬝ᵥ (N *ᵥ (ψ - φ)) := by
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, star_sub]
  ring

/-- The split a candidate strategy actually needs: a bipartite Born expectation with both
players' operators and the state perturbed at once decomposes into four terms, each moving
exactly one of `A`, `B` and `ψ`. Combining `kronecker_sub_kronecker` with
`dotProduct_mulVec_perturb`. -/
theorem dotProduct_kronecker_perturb {dA dB : Type*} [Fintype dA] [Fintype dB]
    (A A' : Matrix dA dA ℂ) (B B' : Matrix dB dB ℂ) (ψ φ : dA × dB → ℂ) :
    star ψ ⬝ᵥ ((A ⊗ₖ B) *ᵥ ψ) - star φ ⬝ᵥ ((A' ⊗ₖ B') *ᵥ φ)
      = star ψ ⬝ᵥ (((A - A') ⊗ₖ B) *ᵥ ψ) + star ψ ⬝ᵥ ((A' ⊗ₖ (B - B')) *ᵥ ψ)
        + star (ψ - φ) ⬝ᵥ ((A' ⊗ₖ B') *ᵥ ψ)
        + star φ ⬝ᵥ ((A' ⊗ₖ B') *ᵥ (ψ - φ)) := by
  rw [dotProduct_mulVec_perturb (A ⊗ₖ B) (A' ⊗ₖ B') ψ φ, kronecker_sub_kronecker,
    Matrix.add_mulVec, dotProduct_add]

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.Cayley -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The Cayley transform

`cayley S = (1 - S) * (1 + S)⁻¹` maps skew-Hermitian matrices to unitaries, and every
unitary `U` for which `1 + U` is invertible is `cayley S` for the skew-Hermitian
`S = (1 - U) * (1 + U)⁻¹`; multiplying `U` by a suitable unit scalar `z` always makes
`1 + z • U` invertible, and `(z • U) P (z • U)ᴴ = U P Uᴴ`, so up to a phase every unitary is a
Cayley transform. This is the parametrization of unitaries by which the enumeration of
`lem:value-lower-approx` reaches exact unitaries with Gaussian-rational entries: the Cayley
transform of a skew-Hermitian matrix with Gaussian-rational entries has Gaussian-rational
entries, and the transform is `2`-Lipschitz (`MIPRE.Foundations.ValueApprox.Norms`), so
rounding `S` entrywise approximates `U`.

The one analytic input is `IsSkewHermitian.mulVec_one_add_eq_zero`: for skew-Hermitian
`S`, `⟨v, S v⟩` is purely imaginary, so `(1 + S) v = 0` forces `v = 0`.
-/

namespace MIPRE.ValueApprox

open Matrix Polynomial
open scoped ComplexOrder

variable {n : Type*}

/-- Skew-Hermitian matrices: `Sᴴ = -S`. -/
def IsSkewHermitian (S : Matrix n n ℂ) : Prop := Sᴴ = -S

namespace IsSkewHermitian

variable {S : Matrix n n ℂ}

theorem neg (hS : IsSkewHermitian S) : IsSkewHermitian (-S) := by
  unfold IsSkewHermitian at *
  rw [conjTranspose_neg, hS]

theorem zero : IsSkewHermitian (0 : Matrix n n ℂ) := by
  simp [IsSkewHermitian]

variable [Fintype n]

/-- The quadratic form of a skew-Hermitian matrix is purely imaginary. -/
theorem re_dotProduct_mulVec (hS : IsSkewHermitian S) (v : n → ℂ) :
    (star v ⬝ᵥ (S *ᵥ v)).re = 0 := by
  have h : star (star v ⬝ᵥ (S *ᵥ v)) = -(star v ⬝ᵥ (S *ᵥ v)) := by
    conv_lhs => rw [← star_star (S *ᵥ v)]
    rw [star_dotProduct_star, star_star, star_mulVec, hS, Matrix.vecMul_neg, neg_dotProduct,
      ← dotProduct_mulVec]
  have := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith

variable [DecidableEq n]

/-- `(1 + S) v = 0` forces `v = 0`, since `‖(1 + S) v‖² = ‖v‖² + ‖S v‖²`. -/
theorem mulVec_one_add_eq_zero (hS : IsSkewHermitian S) {v : n → ℂ} (h : (1 + S) *ᵥ v = 0) :
    v = 0 := by
  have hSv : S *ᵥ v = -v := by
    rw [Matrix.add_mulVec, one_mulVec] at h
    exact eq_neg_of_add_eq_zero_right h
  have hre := hS.re_dotProduct_mulVec v
  rw [hSv, dotProduct_neg, Complex.neg_re, neg_eq_zero] at hre
  have hnn : 0 ≤ star v ⬝ᵥ v := dotProduct_star_self_nonneg v
  have him : (star v ⬝ᵥ v).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
  have hz : star v ⬝ᵥ v = 0 := Complex.ext hre him
  exact dotProduct_star_self_eq_zero.mp hz

theorem isUnit_one_add (hS : IsSkewHermitian S) : IsUnit (1 + S) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have : (1 + S) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hS.mulVec_one_add_eq_zero this)

theorem isUnit_one_sub (hS : IsSkewHermitian S) : IsUnit (1 - S) := by
  have := hS.neg.isUnit_one_add
  rwa [← sub_eq_add_neg] at this

end IsSkewHermitian

variable [Fintype n] [DecidableEq n]

/-- The Cayley transform `(1 - S) * (1 + S)⁻¹`. -/
noncomputable def cayley (S : Matrix n n ℂ) : Matrix n n ℂ := (1 - S) * (1 + S)⁻¹

/-- `cayley S = 2 (1 + S)⁻¹ - 1` whenever `1 + S` is invertible. -/
theorem cayley_eq {S : Matrix n n ℂ} (h : IsUnit (1 + S)) :
    cayley S = (2 : ℂ) • (1 + S)⁻¹ - 1 := by
  have hdet : IsUnit (1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have h2 : (1 - S) = (2 : ℂ) • (1 : Matrix n n ℂ) - (1 + S) := by
    rw [two_smul]; abel
  unfold cayley
  rw [h2, sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]

/-- The Cayley transform of a skew-Hermitian matrix is unitary. -/
theorem cayley_mem_unitaryGroup {S : Matrix n n ℂ} (hS : IsSkewHermitian S) :
    cayley S ∈ Matrix.unitaryGroup n ℂ := by
  have hdet : IsUnit (1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_one_add
  have hdet' : IsUnit (1 - S).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_one_sub
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star (cayley S) = (1 - S)⁻¹ * (1 + S) := by
    unfold cayley
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add,
      conjTranspose_sub, conjTranspose_one, hS, sub_neg_eq_add, ← sub_eq_add_neg]
  have hcomm : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by
    simp only [mul_sub, sub_mul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hstar]
  unfold cayley
  calc (1 - S)⁻¹ * (1 + S) * ((1 - S) * (1 + S)⁻¹)
      = (1 - S)⁻¹ * ((1 + S) * (1 - S)) * (1 + S)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 - S)⁻¹ * (1 - S) * ((1 + S) * (1 + S)⁻¹) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet', Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Every unitary `U` with `1 + U` invertible is the Cayley transform of the skew-Hermitian
matrix `(1 - U) * (1 + U)⁻¹`. -/
theorem exists_isSkewHermitian_cayley_eq {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (h1 : IsUnit (1 + U)) : ∃ S, IsSkewHermitian S ∧ cayley S = U := by
  have hdet : IsUnit (1 + U).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hUU' : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  refine ⟨(2 : ℂ) • (1 + U)⁻¹ - 1, ?_, ?_⟩
  · -- skew-Hermitian: `(1 + U)⁻¹ᴴ = (1 + Uᴴ)⁻¹ = (1 + U)⁻¹ * U`, so
    -- `Sᴴ = 2 (1 + U)⁻¹ U - 1 = -(2 (1 + U)⁻¹ - 1)` because `2 (1+U)⁻¹ (1 + U) = 2`.
    unfold IsSkewHermitian
    have hinv : (1 + U)⁻¹ᴴ = (1 + U)⁻¹ * U := by
      rw [conjTranspose_nonsing_inv]
      apply Matrix.inv_eq_left_inv
      rw [conjTranspose_add, conjTranspose_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,
        ← star_eq_conjTranspose, hUU', add_comm U 1, Matrix.nonsing_inv_mul _ hdet]
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hinv, Complex.star_def,
      map_ofNat]
    have h2 : (2 : ℂ) • ((1 + U)⁻¹ * U) = (2 : ℂ) • 1 - (2 : ℂ) • (1 + U)⁻¹ := by
      have : (1 + U)⁻¹ * U = 1 - (1 + U)⁻¹ := by
        have h3 : (1 + U)⁻¹ * (1 + U) = 1 := Matrix.nonsing_inv_mul _ hdet
        rw [Matrix.mul_add, Matrix.mul_one] at h3
        exact eq_sub_of_add_eq' h3
      rw [this, smul_sub]
    rw [h2, two_smul ℂ (1 : Matrix n n ℂ)]
    abel
  · -- `1 + S = 2 (1 + U)⁻¹` and `1 - S = 2 (1 + U)⁻¹ U`, so `cayley S = (1 + U)⁻¹ U (1 + U) = U`.
    have hmulU : (1 + U)⁻¹ * U = 1 - (1 + U)⁻¹ := by
      have h3 : (1 + U)⁻¹ * (1 + U) = 1 := Matrix.nonsing_inv_mul _ hdet
      rw [Matrix.mul_add, Matrix.mul_one] at h3
      exact eq_sub_of_add_eq' h3
    have h1S : (1 : Matrix n n ℂ) + ((2 : ℂ) • (1 + U)⁻¹ - 1) = (2 : ℂ) • (1 + U)⁻¹ := by abel
    have h2S : (1 : Matrix n n ℂ) - ((2 : ℂ) • (1 + U)⁻¹ - 1) = (2 : ℂ) • ((1 + U)⁻¹ * U) := by
      rw [hmulU, smul_sub, two_smul, two_smul]
      abel
    have hinv2 : ((2 : ℂ) • (1 + U)⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + U) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hdet]
      simp
    have hcomm : U * (1 + U) = (1 + U) * U := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    unfold cayley
    rw [h1S, h2S, hinv2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hcomm,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    simp

/-! ## Phases

`cayley` reaches only the unitaries `U` with `1 + U` invertible. Multiplying `U` by a unit
scalar `z` does not change the conjugation `P ↦ U P Uᴴ`, and some unit `z` always makes
`1 + z • U` invertible: `z ↦ det (1 + z • U)` is a polynomial with constant term `1`. -/

/-- `z • U` is unitary when `U` is and `‖z‖ = 1`. -/
theorem smul_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) : z • U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

omit [DecidableEq n] in
/-- Conjugating by `z • U` for a unit scalar `z` is conjugating by `U`. -/
theorem smul_mul_mul_conjTranspose_smul (U P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (z • U) * P * (z • U)ᴴ = U * P * Uᴴ := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- The unit circle is infinite: `m ↦ (1 + m i) / (1 - m i)` is injective on `ℕ`. -/
theorem infinite_setOf_norm_eq_one : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have hden : ∀ m : ℕ, (1 : ℂ) - (m : ℂ) * Complex.I ≠ 0 := fun m h => by
    have := congrArg Complex.re h
    simp at this
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => (1 + (m : ℂ) * Complex.I) / (1 - (m : ℂ) * Complex.I)) ?_ ?_
  · intro m m' h
    simp only at h
    rw [div_eq_div_iff (hden m) (hden m')] at h
    have him := congrArg Complex.im h
    simp at him
    have : (m : ℝ) = m' := by linarith
    exact_mod_cast this
  · intro m
    simp only [Set.mem_ofPred_eq, norm_div]
    have h1 : ‖(1 : ℂ) - (m : ℂ) * Complex.I‖ = ‖(1 : ℂ) + (m : ℂ) * Complex.I‖ := by
      rw [← Complex.norm_conj (1 + (m : ℂ) * Complex.I)]
      congr 1
      simp [Complex.conj_I, sub_eq_add_neg]
    rw [h1, div_self (norm_ne_zero_iff.mpr fun h => ?_)]
    have := congrArg Complex.re h
    simp at this

/-- Some unit scalar multiple `z • U` of any matrix has `1 + z • U` invertible:
`det (1 + z • U)` is a polynomial in `z` with constant term `1`, so it has finitely many roots,
while the unit circle is infinite. -/
theorem exists_norm_eq_one_isUnit_one_add_smul (U : Matrix n n ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ IsUnit (1 + z • U) := by
  set q : Polynomial ℂ := ((1 : Matrix n n (Polynomial ℂ)) + (X : Polynomial ℂ) • U.map C).det
    with hq
  have heval : ∀ z : ℂ, q.eval z = (1 + z • U).det := by
    intro z
    rw [hq, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hq0 : q ≠ 0 := by
    intro h
    have h0 := heval 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at h0
    exact zero_ne_one h0
  obtain ⟨z, hz, hroot⟩ :=
    infinite_setOf_norm_eq_one.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hq0)
  refine ⟨z, hz, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← heval]
  exact hroot

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.Projective -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Projective measurements on `ℂ^n` are coordinate patterns in a unitary frame

The measurement operators `{M a}` of one question of a projective measurement on `ℂ^n`
(`MIPRE.ProjectiveMeasurement` on `Matrix n n ℂ`) are commuting orthogonal projections
summing to the identity. This file proves the structure theorem behind the enumeration of
`lem:value-lower-approx`: there are a unitary `U` and an outcome pattern `r : n → A` with

  `M a = U * diagonal (fun i => if r i = a then 1 else 0) * Uᴴ`

for every outcome `a` (`IsPVM.exists_unitary_pattern`). So a projective measurement is
exactly "a unitary and a pattern", and enumerating unitaries with Gaussian-rational entries
together with patterns enumerates *exact* projective measurements — the route to
approximating the quantum value from below without approximate POVMs, matrix square roots
or Naimark dilation.

The proof diagonalizes the single Hermitian matrix `H = ∑ a, w a • M a` for distinct real
weights `w`: an eigenvector `u` of `H` with eigenvalue `λ` satisfies
`(w a - λ) • M a u = 0`, so `M a u = 0` unless `λ = w a`, and `∑ a, M a u = u ≠ 0` forces
`λ = w a` for exactly one `a`, which is the pattern at `u`.
-/

namespace MIPRE.ValueApprox

open Matrix
open scoped ComplexOrder

/-- `⟨v, Nᴴ N v⟩ = ⟨N v, N v⟩`. -/
theorem dotProduct_conjTranspose_mul_self {n : Type*} [Fintype n] (N : Matrix n n ℂ)
    (v : n → ℂ) : star v ⬝ᵥ ((Nᴴ * N) *ᵥ v) = star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [Fintype A]

/-- The measurement operators of one question of a projective measurement on `ℂ^n`:
self-adjoint idempotents summing to the identity. -/
structure IsPVM (M : A → Matrix n n ℂ) : Prop where
  /-- Each operator is self-adjoint. -/
  conjTranspose_eq : ∀ a, (M a)ᴴ = M a
  /-- Each operator is idempotent. -/
  mul_self : ∀ a, M a * M a = M a
  /-- The operators sum to the identity. -/
  sum_eq_one : ∑ a, M a = 1

/-- The operators of a `ProjectiveMeasurement` on a matrix algebra, at a question `x`. -/
theorem _root_.MIPRE.ProjectiveMeasurement.isPVM {X : Type*}
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) : IsPVM (P.M x) :=
  ⟨fun a => P.selfAdjoint x a, fun a => P.projective x a, P.normalized x⟩

variable [DecidableEq A]

namespace IsPVM

variable {M : A → Matrix n n ℂ}

omit [DecidableEq A] in
/-- Conjugating by a unitary preserves the structure. -/
theorem conj (hM : IsPVM M) (U : Matrix.unitaryGroup n ℂ) :
    IsPVM fun a => (U : Matrix n n ℂ) * M a * star (U : Matrix n n ℂ) where
  conjTranspose_eq a := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, star_eq_conjTranspose,
      hM.conjTranspose_eq, Matrix.mul_assoc]
  mul_self a := by
    have h := Matrix.UnitaryGroup.star_mul_self U
    calc (U : Matrix n n ℂ) * M a * star (U : Matrix n n ℂ) *
          ((U : Matrix n n ℂ) * M a * star (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ) * M a * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * M a *
            star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * M a * star (U : Matrix n n ℂ) := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc _ (M a) (M a), hM.mul_self]
  sum_eq_one := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hM.sum_eq_one, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp U.2

/-- Distinct outcomes are orthogonal: `M b * M a = 0` for `a ≠ b`. -/
theorem mul_eq_zero (hM : IsPVM M) {a b : A} (hab : a ≠ b) : M b * M a = 0 := by
  -- `M a = ∑ c, M a * M c * M a`, so the terms with `c ≠ a` sum to zero; each is
  -- `(M c * M a)ᴴ * (M c * M a)`, positive semidefinite, hence each vanishes.
  have hsum : ∑ c ∈ Finset.univ.erase a, M a * M c * M a = 0 := by
    have h1 : ∑ c, M a * M c * M a = M a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hM.sum_eq_one, Matrix.mul_one, hM.mul_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Matrix.mul_assoc, hM.mul_self,
      hM.mul_self] at h1
    exact add_left_cancel (h1.trans (add_zero (M a)).symm)
  have hterm : ∀ c, M a * M c * M a = (M c * M a)ᴴ * (M c * M a) := fun c => by
    rw [conjTranspose_mul, hM.conjTranspose_eq, hM.conjTranspose_eq]
    calc M a * M c * M a = M a * (M c * M c) * M a := by rw [hM.mul_self]
      _ = M a * M c * (M c * M a) := by simp only [Matrix.mul_assoc]
  -- Apply the quadratic form at an arbitrary vector `v`.
  have hv : ∀ v : n → ℂ, (M b * M a) *ᵥ v = 0 := by
    intro v
    have h0 : ∑ c ∈ Finset.univ.erase a,
        star ((M c * M a) *ᵥ v) ⬝ᵥ ((M c * M a) *ᵥ v) = 0 := by
      have := congrArg (fun N : Matrix n n ℂ => star v ⬝ᵥ (N *ᵥ v)) hsum
      simp only [Matrix.sum_mulVec, dotProduct_sum, zero_mulVec, dotProduct_zero, hterm,
        dotProduct_conjTranspose_mul_self] at this
      exact this
    have hnonneg : ∀ c ∈ Finset.univ.erase a,
        0 ≤ star ((M c * M a) *ᵥ v) ⬝ᵥ ((M c * M a) *ᵥ v) := fun c _ =>
      dotProduct_star_self_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 b
      (Finset.mem_erase.mpr ⟨fun h => hab h.symm, Finset.mem_univ b⟩)
    exact (dotProduct_star_self_eq_zero).mp hzero
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rwa [mulVec_single_one] at this

end IsPVM

/-- The coordinate pattern projections of `r : n → A`: `patternProj r a` projects onto the
coordinates `i` with `r i = a`. -/
def patternProj (r : n → A) (a : A) : Matrix n n ℂ :=
  diagonal fun i => if r i = a then 1 else 0

theorem isPVM_patternProj (r : n → A) : IsPVM (patternProj r) where
  conjTranspose_eq a := by
    unfold patternProj
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : r i = a <;> simp [h]
  mul_self a := by
    unfold patternProj
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : r i = a <;> simp [h]
  sum_eq_one := by
    ext i j
    simp only [Matrix.sum_apply, patternProj, diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

namespace IsPVM

variable {M : A → Matrix n n ℂ}

/-- **Structure theorem.** A projective measurement on `ℂ^n` is a coordinate pattern in a
unitary frame: `M a = U * patternProj r a * Uᴴ` for a unitary `U` and a pattern `r`. -/
theorem exists_unitary_pattern (hM : IsPVM M) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (r : n → A),
      ∀ a, M a = (U : Matrix n n ℂ) * patternProj r a * star (U : Matrix n n ℂ) := by
  classical
  -- distinct real weights, and the Hermitian matrix `H = ∑ a, w a • M a`
  obtain ⟨w, hw⟩ : ∃ w : A → ℝ, Function.Injective w :=
    ⟨fun a => ((Fintype.equivFin A a : ℕ) : ℝ), fun a b h =>
      (Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective h))⟩
  set H : Matrix n n ℂ := ∑ a, ((w a : ℝ) : ℂ) • M a with hH_def
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH_def, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, hM.conjTranspose_eq]
    simp
  -- `M a * H = w a • M a`
  have hMH : ∀ a, M a * H = ((w a : ℝ) : ℂ) • M a := fun a => by
    rw [hH_def, Finset.mul_sum]
    rw [Finset.sum_eq_single a]
    · rw [mul_smul_comm, hM.mul_self]
    · intro b _ hba
      rw [mul_smul_comm, hM.mul_eq_zero hba, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  set U := hH.eigenvectorUnitary with hU_def
  set u : n → n → ℂ := fun j => ⇑(hH.eigenvectorBasis j) with hu_def
  set lam : n → ℝ := hH.eigenvalues with hlam_def
  have hHu : ∀ j, H *ᵥ u j = ((lam j : ℝ) : ℂ) • u j := fun j => by
    show H *ᵥ ⇑(hH.eigenvectorBasis j) = ((hH.eigenvalues j : ℝ) : ℂ) • ⇑(hH.eigenvectorBasis j)
    rw [hH.mulVec_eigenvectorBasis j]
    funext i
    simp [Complex.real_smul]
  -- `(w a - lam j) • M a u_j = 0`
  have hkey : ∀ a j, lam j ≠ w a → M a *ᵥ u j = 0 := fun a j hne => by
    have h1 : M a *ᵥ (H *ᵥ u j) = ((w a : ℝ) : ℂ) • (M a *ᵥ u j) := by
      rw [mulVec_mulVec, hMH, Matrix.smul_mulVec]
    have h2 : M a *ᵥ (H *ᵥ u j) = ((lam j : ℝ) : ℂ) • (M a *ᵥ u j) := by
      rw [hHu, mulVec_smul]
    have h3 : (((w a : ℝ) : ℂ) - ((lam j : ℝ) : ℂ)) • (M a *ᵥ u j) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd (by exact_mod_cast (sub_eq_zero.mp h).symm) hne
    · exact h
  -- the eigenvectors are nonzero
  have hu_ne : ∀ j, u j ≠ 0 := fun j h => by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 j
    have : hH.eigenvectorBasis j = 0 := by
      apply WithLp.ofLp_injective
      simpa [hu_def] using h
    rw [this, norm_zero] at hnorm
    exact zero_ne_one hnorm
  -- every eigenvalue is some `w a`, uniquely
  have hexists : ∀ j, ∃ a, lam j = w a := fun j => by
    by_contra hcon
    simp only [not_exists] at hcon
    apply hu_ne j
    have hsum : ∑ a, M a *ᵥ u j = u j := by
      rw [← Matrix.sum_mulVec, hM.sum_eq_one, one_mulVec]
    rw [← hsum]
    exact Finset.sum_eq_zero fun a _ => hkey a j (hcon a)
  choose r hr using hexists
  refine ⟨U, r, fun a => ?_⟩
  -- `M a *ᵥ u j = if r j = a then u j else 0`
  have hMu : ∀ j, M a *ᵥ u j = if r j = a then u j else 0 := fun j => by
    split_ifs with hja
    · have hsum : ∑ b, M b *ᵥ u j = u j := by
        rw [← Matrix.sum_mulVec, hM.sum_eq_one, one_mulVec]
      rw [Finset.sum_eq_single a] at hsum
      · exact hsum
      · intro b _ hba
        apply hkey b j
        rw [hr j, hja]
        exact fun h => hba (hw h).symm
      · intro h
        exact absurd (Finset.mem_univ a) h
    · exact hkey a j (by rw [hr j]; exact fun h => hja (hw h))
  -- assemble: `M a * U = U * patternProj r a`, then multiply by `Uᴴ`
  have hMU : M a * (U : Matrix n n ℂ) = (U : Matrix n n ℂ) * patternProj r a := by
    ext i j
    have hcol : (fun k => (U : Matrix n n ℂ) k j) = u j := by
      funext k
      simp [hU_def, hu_def, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [Matrix.mul_apply, patternProj, mul_diagonal]
    have : ∑ k, M a i k * (U : Matrix n n ℂ) k j = (M a *ᵥ u j) i := by
      rw [← hcol]
      rfl
    rw [this, hMu j]
    split_ifs <;> simp [hcol.symm]
  calc M a = M a * (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) := by
        rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one]
    _ = (U : Matrix n n ℂ) * patternProj r a * star (U : Matrix n n ℂ) := by rw [hMU]

end IsPVM

end MIPRE.ValueApprox

end


