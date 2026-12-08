-- Prove2me | Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson
-- name    : QMAQCMASpecForr_Boson
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:16.167082+00:00
-- url     : https://prove2.me/theorems/af0bbfca-dc27-59bc-a443-f23ec8ad32a7
-- title:
--   Bosonic Fock space on $2^n$ modes: ladder, number and hopping operators, $|\mathrm{tt}_S\rangle$, $|\mathrm{init}_S\rangle$, condensate projectors and $\Pi_{\mathrm{succ}}$
-- statement:
--   - The $k$-boson space is $\mathbb C^{\mathrm{Fock}(n,k)}$, $\mathrm{Fock}(n,k)=\{u:\{0,1\}^n\to\mathbb N,\ \sum_x u_x=k\}$, with coordinates the **momentum** Fock basis. $\tilde a^\dagger_y|u\rangle=\sqrt{u_y+1}\,|u+1_y\rangle$, $\tilde a_y=(\tilde a^\dagger_y)^\dagger$ (eq. (45) in the momentum basis); position operators $\hat a_x=2^{-n/2}\sum_y(-1)^{x\cdot y}\tilde a_y$, $\hat a^\dagger_x$ likewise (inverse of (48)).
--   - $|\mathrm{tt}_S\rangle=(\prod_x\ell_x!)^{-1/2}\hat a^\dagger_{s_1}\cdots\hat a^\dagger_{s_\ell}|\mathrm{vac}\rangle$ (eq. (46)); $\sum_S f(S)|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$ over multisets of size $\ell$ (`diagPos`); $|\mathrm{init}_S\rangle=(\ell!)^{-1/2}(\tilde a^\dagger_0)^\ell|\mathrm{vac}\rangle$ (85).
--   - $\hat n_z=\hat a^\dagger_z\hat a_z$; $\tilde G_y=\ell^{-1/2}\sum_x\tilde a^\dagger_{x\oplus y}\tilde a_x$; $\tilde H_y=\ell^{-1}\sum_{x,x'}\tilde a^\dagger_{x\oplus y}\tilde a^\dagger_{x'\oplus y}\tilde a_x\tilde a_{x'}$ (eq. (100)).
--   - Definition 10.1: $u$ is an $(r,o)$-quasi-even condensate if $u_0\ge\ell-r$ and at most $o$ of the $u_x$, $x\ne0$, are odd; $\mathrm{Con}_r$, $\mathrm{QE}_o$, $\mathrm{QE}_{=o}$, $\mathrm{QE}_{\ge o}$, $\mathrm{QEC}_{(r,o)}=\mathrm{Con}_r\mathrm{QE}_o$, $\mathrm{QEC}_{(R,=o)}=\mathrm{Con}_R\mathrm{QE}_{=o}$ are the momentum-diagonal projectors ($r,o$ real); $|u-w|=\sum_x|u_x-w_x|$.
--   - $\Pi_{\mathrm{succ}}=\sum_{z_1,\dots,z_v\text{ distinct}}|z\rangle\langle z|\otimes\sum_{S\ni z_1,\dots,z_v}|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$ (eq. (56)).
--
--   **Formalization Note** Ladder operators are matrices between sector types; number-conserving products pass through the sectors $\ell-1$, $\ell-2$ (truncated subtraction gives the zero operator when there are too few bosons). A multiset sum is a sum over $\ell$-tuples weighted by $\prod_x\ell_x!/\ell!$ (a multiset has $\ell!/\prod_x\ell_x!$ orderings).
-- source:
--   arXiv:2511.09551v2, Section 8, pp. 38-41; Definition 10.1 and eq. (56), p. 43; eqs. (85), (100), pp. 52, 55

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

/-!
Bosons on `2^n` modes (Section 8, pp. 38–41) and the operators of Sections 10–11 of Bostanci,
Haferkamp, Nirkhe, Zhandry, *Separating QMA from QCMA with a classical oracle*
(arXiv:2511.09551v2).

**Encoding.** The `k`-boson space `ℋ^{(k)}_boson` is `ℂ^{Fock n k}`, where `Fock n k` is the set
of occupation tuples `u = (u_x)_{x ∈ {0,1}^n}` with `∑_x u_x = k`, and the coordinate basis is the
**momentum** Fock basis. The momentum ladder operators act on it as in eq. (45) (Section 8.3: the
momentum Fock basis "is the exact analog of the position Fock basis"); they are matrices between
the sectors `k` and `k + 1` (between any two sector types; the entries vanish unless the target
sector has one more boson). Position ladder operators are obtained by inverting eq. (48):
`â_x = 2^{-n/2} ∑_y (−1)^{x·y} ã_y`, and position Fock states by eq. (46). Operators that conserve
the number of bosons are composed through the intermediate sectors `ℓ − 1` and `ℓ − 2`
(truncated subtraction gives the zero operator when there are too few bosons, as it should).
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- Occupation tuples of `k` bosons on the `2^n` modes `{0,1}^n`. -/
def Fock (n k : ℕ) : Type := {u : Cube n → Fin (k + 1) // ∑ x, ((u x : ℕ)) = k}

noncomputable instance (n k : ℕ) : Fintype (Fock n k) := by unfold Fock; infer_instance
noncomputable instance (n k : ℕ) : DecidableEq (Fock n k) := by unfold Fock; infer_instance

/-- The occupation number `u_x` of mode `x`. -/
def occ {n k : ℕ} (u : Fock n k) (x : Cube n) : ℕ := (u.1 x : ℕ)

/-- The momentum creation operator `ã†_y` from sector `k` to sector `k'`:
`ã†_y |…, u_y, …⟩ = √(u_y + 1) |…, u_y + 1, …⟩` (eq. (45b) in the momentum Fock basis). -/
noncomputable def adagM {n k k' : ℕ} (y : Cube n) : Matrix (Fock n k') (Fock n k) ℂ :=
  fun u w => if ∀ x, occ u x = occ w x + (if x = y then 1 else 0)
    then (Real.sqrt ((occ w y : ℝ) + 1) : ℂ) else 0

/-- The momentum annihilation operator `ã_y` from sector `k'` to sector `k`, the adjoint of
`ã†_y`: `ã_y |…, u_y, …⟩ = √(u_y) |…, u_y − 1, …⟩` (eq. (45a)). -/
noncomputable def aM {n k k' : ℕ} (y : Cube n) : Matrix (Fock n k) (Fock n k') ℂ :=
  (adagM (k := k) (k' := k') y)ᴴ

/-- The position creation operator `â†_x = 2^{-n/2} ∑_y (−1)^{x·y} ã†_y` (inverse of eq. (48b)). -/
noncomputable def adagP {n k k' : ℕ} (x : Cube n) : Matrix (Fock n k') (Fock n k) ℂ :=
  ((Real.sqrt (2 ^ n))⁻¹ : ℂ) • ∑ y, sgnC x y • adagM (k := k) (k' := k') y

/-- The position annihilation operator `â_x = 2^{-n/2} ∑_y (−1)^{x·y} ã_y` (inverse of
eq. (48a)). -/
noncomputable def aP {n k k' : ℕ} (x : Cube n) : Matrix (Fock n k) (Fock n k') ℂ :=
  ((Real.sqrt (2 ^ n))⁻¹ : ℂ) • ∑ y, sgnC x y • aM (k := k) (k' := k') y

/-- The vacuum `|vac⟩`, the unique state of `0` bosons. -/
def vac (n : ℕ) : Fock n 0 → ℂ := fun _ => 1

/-- `â†_{s₁} ⋯ â†_{s_ℓ} |vac⟩` (position creation operators, eq. (46)). -/
noncomputable def createPos {n : ℕ} : (ℓ : ℕ) → (Fin ℓ → Cube n) → (Fock n ℓ → ℂ)
  | 0, _ => vac n
  | ℓ + 1, s => adagP (k := ℓ) (k' := ℓ + 1) (s 0) *ᵥ createPos ℓ (fun i => s i.succ)

/-- `ã†_{t₁} ⋯ ã†_{t_ℓ} |vac⟩` (momentum creation operators). -/
noncomputable def createMom {n : ℕ} : (ℓ : ℕ) → (Fin ℓ → Cube n) → (Fock n ℓ → ℂ)
  | 0, _ => vac n
  | ℓ + 1, t => adagM (k := ℓ) (k' := ℓ + 1) (t 0) *ᵥ createMom ℓ (fun i => t i.succ)

/-- The multiplicity `ℓ_x` of `x` in the multiset `S = {s₁, …, s_ℓ}`. -/
def cnt {n ℓ : ℕ} (s : Fin ℓ → Cube n) (x : Cube n) : ℕ :=
  (Finset.univ.filter fun i => s i = x).card

/-- `|tt_S⟩`, the position Fock state with bosons at the elements of `S` (Section 8.6, p. 41):
`(∏_x ℓ_x!)^{-1/2} â†_{s₁} ⋯ â†_{s_ℓ} |vac⟩` (eq. (46)). -/
noncomputable def ttVec {n ℓ : ℕ} (s : Fin ℓ → Cube n) : Fock n ℓ → ℂ :=
  ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ : ℂ) • createPos ℓ s

/-- The weight `∏_x ℓ_x! / ℓ!` of a tuple: a multiset `S` with multiplicities `ℓ_x` has exactly
`ℓ!/∏_x ℓ_x!` orderings, so `∑_s msumWeight s · F(s) = ∑_S F(S)` (the sum over multisets of size
`ℓ`) for every `F` that depends only on the multiset. -/
noncomputable def msumWeight {n ℓ : ℕ} (s : Fin ℓ → Cube n) : ℝ :=
  (∏ x, ((cnt s x).factorial : ℝ)) / (ℓ.factorial : ℝ)

/-- `∑_S f(S) |tt_S⟩⟨tt_S|`, summed over all multisets `S` of size `ℓ` (eqs. (56), (86), (91),
Fact 11.5); `f` is a function of the multiset given by any ordering `s`. -/
noncomputable def diagPos {n ℓ : ℕ} (f : (Fin ℓ → Cube n) → ℂ) :
    Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  ∑ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * f s) • vecMulVec (ttVec s) (star (ttVec s))

/-- `|init_S⟩ = (ℓ!)^{-1/2} (ã†_0)^ℓ |vac⟩`, `ℓ` bosons in the `0`-momentum mode (eq. (85)). -/
noncomputable def initS (n ℓ : ℕ) : Fock n ℓ → ℂ :=
  ((Real.sqrt (ℓ.factorial : ℝ))⁻¹ : ℂ) • createMom ℓ (fun _ => zeroC n)

/-- The position number operator `n̂_z = â†_z â_z` on `ℓ` bosons (Section 8.4). -/
noncomputable def nP {n ℓ : ℕ} (z : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  adagP (k := ℓ - 1) (k' := ℓ) z * aP (k := ℓ - 1) (k' := ℓ) z

/-- The ordered product `n̂_{z₁} ⋯ n̂_{z_v}`. -/
noncomputable def nPprod {n ℓ v : ℕ} (z : Fin v → Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  ((List.finRange v).map fun i => nP (ℓ := ℓ) (z i)).prod

/-- The single `y`-momentum hopping operator `G̃_y = ℓ^{-1/2} ∑_x ã†_{x⊕y} ã_x` on `ℓ` bosons
(eq. (100a)). -/
noncomputable def Gt {n ℓ : ℕ} (y : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) •
    ∑ x, adagM (k := ℓ - 1) (k' := ℓ) (xorC x y) * aM (k := ℓ - 1) (k' := ℓ) x

/-- The double `y`-momentum hopping operator
`H̃_y = ℓ^{-1} ∑_{x,x'} ã†_{x⊕y} ã†_{x'⊕y} ã_x ã_{x'}` on `ℓ` bosons (eq. (100b)). -/
noncomputable def Ht {n ℓ : ℕ} (y : Cube n) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  ((ℓ : ℂ)⁻¹) • ∑ x, ∑ x',
    adagM (k := ℓ - 1) (k' := ℓ) (xorC x y) * adagM (k := ℓ - 2) (k' := ℓ - 1) (xorC x' y) *
      aM (k := ℓ - 2) (k' := ℓ - 1) x * aM (k := ℓ - 1) (k' := ℓ) x'

/-- The number of modes `x ≠ 0^n` with an odd occupation `u_x`. -/
def numOdd {n ℓ : ℕ} (u : Fock n ℓ) : ℕ :=
  (Finset.univ.filter fun x => x ≠ zeroC n ∧ Odd (occ u x)).card

/-- `u` is an `(r, o)`-quasi-even condensate tuple (Definition 10.1, p. 43): `u₀ ≥ ℓ − r` and at
most `o` of the `u_x`, `x ≠ 0`, are odd (`r`, `o` real: "at most `o`" compares a count with `o`). -/
def IsQEC {n ℓ : ℕ} (r o : ℝ) (u : Fock n ℓ) : Prop :=
  (ℓ : ℝ) - r ≤ (occ u (zeroC n) : ℝ) ∧ (numOdd u : ℝ) ≤ o

/-- `Con_r`: the projector onto `r`-condensates (`u₀ ≥ ℓ − r`), diagonal in the momentum Fock
basis (Definition 10.1). -/
noncomputable def Con {n ℓ : ℕ} (r : ℝ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Matrix.diagonal fun u => if (ℓ : ℝ) - r ≤ (occ u (zeroC n) : ℝ) then 1 else 0

/-- `QE_o`: the projector onto `o`-quasi-even states (at most `o` odd `u_x`, `x ≠ 0`). -/
noncomputable def QE {n ℓ : ℕ} (o : ℝ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Matrix.diagonal fun u => if (numOdd u : ℝ) ≤ o then 1 else 0

/-- `QE_{=o}`: exactly `o` odd `u_x`, `x ≠ 0`. -/
noncomputable def QEeq {n ℓ : ℕ} (o : ℕ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Matrix.diagonal fun u => if numOdd u = o then 1 else 0

/-- `QE_{≥o}`: at least `o` odd `u_x`, `x ≠ 0`. -/
noncomputable def QEge {n ℓ : ℕ} (o : ℕ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Matrix.diagonal fun u => if o ≤ numOdd u then 1 else 0

/-- `QEC_(r,o) = Con_r · QE_o` (eq. (57)). -/
noncomputable def QEC {n ℓ : ℕ} (r o : ℝ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Con r * QE o

/-- `QEC_(R,=o) = Con_R · QE_{=o}` (p. 74). -/
noncomputable def QECeq {n ℓ : ℕ} (R : ℝ) (o : ℕ) : Matrix (Fock n ℓ) (Fock n ℓ) ℂ :=
  Con R * QEeq o

/-- The `ℓ¹` distance `|u − w| = ∑_x |u_x − w_x|` of two occupation tuples (Claims 10.4, 10.5). -/
def l1dist {n ℓ : ℕ} (u w : Fock n ℓ) : ℕ :=
  ∑ x, Int.natAbs ((occ u x : ℤ) - (occ w x : ℤ))

/-- The matrix entry `⟨u|M|w⟩` in the momentum Fock basis. -/
def entry {n ℓ : ℕ} (M : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (u w : Fock n ℓ) : ℂ := M u w

/-- An operator `B` on the `S` register, acting as `id ⊗ B` on `X ⊗ S`. -/
noncomputable def onS {X : Type} [DecidableEq X] {n ℓ : ℕ} (B : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) :
    Matrix (X × Fock n ℓ) (X × Fock n ℓ) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix X X ℂ) B

/-- The success operator (eq. (56), p. 43) on the guess registers `({0,1}^n)^v` and `S`:
`Π_succ = ∑_{z₁,…,z_v distinct} |z₁…z_v⟩⟨z₁…z_v| ⊗ ∑_{S ∋ z₁,…,z_v} |tt_S⟩⟨tt_S|`. -/
noncomputable def PiSucc (n ℓ v : ℕ) :
    Matrix ((Fin v → Cube n) × Fock n ℓ) ((Fin v → Cube n) × Fock n ℓ) ℂ :=
  fun p p' => if p.1 = p'.1 ∧ Function.Injective p.1 then
    diagPos (fun s => if ∀ i, p.1 i ∈ elems s then (1 : ℂ) else 0) p.2 p'.2 else 0

end QMAQCMASpecForr


