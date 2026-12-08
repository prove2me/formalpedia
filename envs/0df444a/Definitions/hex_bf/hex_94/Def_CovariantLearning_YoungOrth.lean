-- Prove2me | Definitions.hex_bf.hex_94.Def_CovariantLearning_YoungOrth
-- name    : CovariantLearning_YoungOrth
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:05.859487+00:00
-- url     : https://prove2.me/theorems/bf949bae-5638-506d-b580-1fef527a73ae
-- title:
--   Young's orthogonal form, stable sorting p_λ, λ↑(n), P_n, the induced matrices γ_α of Eq. (75), adapted generalized Schur transforms, registers of Eq. (338)
-- statement:
--   # Young's orthogonal form, stable sorting, and the induced matrices γ_α of the generalized Schur transform
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8: Young–Yamanouchi bases, Young orthogonal matrices), Sec. 3.2 (pp. 12-14, Eqs. (49)-(52), (55), (58)-(63), (72), (75)), Appendix A (p. 59, Eq. (338); Fig. 6, p. 60: output registers).
--
--   Standard Young tableaux are stored as Yamanouchi words; Young's orthogonal form is the classical one (s_j v_T = r⁻¹ v_T + √(1 − r⁻²) v_{s_j T}, axial distance r = c(j+1) − c(j), content = column − row), so that the one-row diagram is the trivial representation as in Eq. (16). The total order on labels is an injective ord : Λ → ℕ; p_λ = (Tuple.sort (ord ∘ λ))⁻¹ (Eq. (49)); λ↑(n), P_n, the block components η_λ, U_n, P_{R_n}(η), g_α(η) and γ_α(g, σ) are defined exactly as in Eqs. (50)-(52), (59)-(63), (72), (75). A generalized Schur transform adapted to fixed γ_α is a unitary with U_Sch R(w) U_Sch† = ⊕_α γ_α(w) ⊗ 1_{U_α}. The output registers |α⟩, ℂ[P_n], R_n, S_α, U_α of Eq. (338) get a fixed binary layout.
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8), Sec. 3.2 (pp. 12-14, Eqs. (49)-(63), (72)-(76)), Appendix A (p. 59, Eq. (338); Fig. 6, p. 60)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Young's orthogonal form, stable sorting, and the induced matrices `γ_α` of the generalized
Schur transform

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8: Young–Yamanouchi bases,
Young orthogonal matrices), Sec. 3.2 (pp. 12-14, Eqs. (49)-(52), (55), (58)-(63), (72), (75)),
Appendix A (p. 59, Eq. (338); Fig. 6, p. 60: output registers).

Conventions.
* A standard Young tableau of shape `μ` (row lengths `μ : Fin r → ℕ`) with `m` boxes is stored as
  its **Yamanouchi word** `w : Fin m → Fin r` (`w s` = row of entry `s`, `0`-indexed): every prefix
  has weakly decreasing row counts and row `i` holds `μ i` entries.
* Young's orthogonal form (the classical textbook convention, read as the convention of p. 8): the
  adjacent transposition `s_j = (j, j+1)` acts by `s_j v_T = r⁻¹ v_T + √(1 - r⁻²) v_{s_j T}` with
  axial distance `r = c(j+1) - c(j)`, content `c = column - row`. The one-row diagram is the trivial
  representation (matching the labelling (16), where `λ = (n)` is the symmetric subspace).
  `youngOrth` is the unique homomorphism `S_m → GL(ℂ^{SYT(μ)})` with these generators.
* The total order on labels is given by an injective `ord : Λ → ℕ` (`l ≺ l'` iff `ord l < ord l'`).
  The stable sorting permutation `p_λ` (Eq. (49)) is `(Tuple.sort (ord ∘ λ))⁻¹`; Mathlib's
  `Tuple.eq_sort_iff` characterizes `Tuple.sort f` exactly by (49) for `p⁻¹`.
* The action of `p ∈ S_n` on words and tuples is `(p · λ)_i = λ_{p⁻¹(i)}`.
* Irrep bases of `G` are given by `irr l : G → Matrix (Rt l) (Rt l) ℂ` over an arbitrary finite
  index type `Rt l` (`Fin (dim l)` for abstract decomposition data, standard tableaux for `S_k`).
-/

namespace CovariantLearning

attribute [local instance] Classical.propDecidable

section Young

/-- Number of entries `t < s` of the word `w` lying in row `i`. -/
def rowCount {r m : ℕ} (w : Fin m → Fin r) (s : ℕ) (i : Fin r) : ℕ :=
  (Finset.univ.filter fun t : Fin m => (t : ℕ) < s ∧ w t = i).card

/-- `w` is the Yamanouchi word of a standard Young tableau of shape `μ`. -/
def IsYamanouchi {r m : ℕ} (μ : Fin r → ℕ) (w : Fin m → Fin r) : Prop :=
  (∀ s : ℕ, s ≤ m → ∀ i j : Fin r, i ≤ j → rowCount w s j ≤ rowCount w s i) ∧
    ∀ i, rowCount w m i = μ i

/-- Standard Young tableaux of shape `μ` with `m` boxes (as Yamanouchi words); the index set of
the Young–Yamanouchi basis of `S_μ` (p. 8). Empty unless `μ` is a partition of `m`. -/
def SYT {r : ℕ} (μ : Fin r → ℕ) (m : ℕ) : Type := {w : Fin m → Fin r // IsYamanouchi μ w}

instance {r : ℕ} (μ : Fin r → ℕ) (m : ℕ) : DecidableEq (SYT μ m) := by
  unfold SYT; infer_instance

instance {r : ℕ} (μ : Fin r → ℕ) (m : ℕ) : Fintype (SYT μ m) := by
  unfold SYT; exact Fintype.ofFinite _

/-- Content `c(s) = column - row` of entry `s` (`0`-indexed row and column). -/
def content {r m : ℕ} (w : Fin m → Fin r) (s : Fin m) : ℤ :=
  (rowCount w s (w s) : ℤ) - ((w s : ℕ) : ℤ)

/-- Axial distance `r = c(j+1) - c(j)` of the entries `j, j+1`. -/
def axialDist {r m : ℕ} (w : Fin m → Fin r) (j : ℕ) (hj : j + 1 < m) : ℤ :=
  content w ⟨j + 1, hj⟩ - content w ⟨j, by omega⟩

/-- Young's orthogonal form of the adjacent transposition `s_j = (j, j+1)`:
`s_j v_T = r⁻¹ v_T + √(1 - r⁻²) v_{s_j T}` (`s_j T` = the word with entries `j, j+1` exchanged;
its coefficient is `0` when `|r| = 1`, which is exactly when `s_j T` is not standard). -/
def youngGen {r m : ℕ} (μ : Fin r → ℕ) (j : ℕ) (hj : j + 1 < m) :
    Matrix (SYT μ m) (SYT μ m) ℂ :=
  Matrix.of fun T' T =>
    let a : ℝ := (axialDist T.1 j hj : ℝ)
    if T' = T then ((1 / a : ℝ) : ℂ)
    else if T'.1 = T.1 ∘ Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩ then
      ((Real.sqrt (1 - 1 / a ^ 2) : ℝ) : ℂ)
    else 0

/-- The Young orthogonal matrices `g_μ(σ)` of `S_m` on the Young–Yamanouchi basis (p. 8): the
unique monoid homomorphism with `g_μ((j, j+1)) = youngGen μ j`. (Junk value `0` if no such
homomorphism existed; by the classical theorem on Young's orthogonal form it exists whenever `μ` is a
partition of `m`, and it is unique since adjacent transpositions generate `S_m`.) -/
def youngOrth {r : ℕ} (μ : Fin r → ℕ) (m : ℕ) :
    Equiv.Perm (Fin m) → Matrix (SYT μ m) (SYT μ m) ℂ :=
  if h : ∃ ρ : Equiv.Perm (Fin m) →* Matrix (SYT μ m) (SYT μ m) ℂ,
      ∀ (j : ℕ) (hj : j + 1 < m),
        ρ (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩) = youngGen μ j hj
  then ⇑(Classical.choose h) else fun _ => 0

end Young

section Sorting

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

instance instFintypeMultiPart (m : Λ → ℕ) (n : ℕ) : Fintype (MultiPart m n) :=
  Fintype.ofFinite _

/-- The stable sorting permutation `p_λ` of a word `λ` (Eq. (49)) for the order `ord`: it sends each
original position to its position after stably sorting in increasing order. -/
def stableSortPerm (ord : Λ → ℕ) {n : ℕ} (w : Fin n → Λ) : Equiv.Perm (Fin n) :=
  (Tuple.sort (ord ∘ w))⁻¹

/-- `n_λ = |α^λ|`, the occupation vector determined by a multipartition `α`. -/
def occ {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (l : Λ) : ℕ := ∑ i, (α.1 l i : ℕ)

/-- Row lengths of `α^λ` as natural numbers. -/
def rowsOf' {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (l : Λ) : Fin (m l) → ℕ :=
  fun i => (α.1 l i : ℕ)

/-- `Σ_{l' ≺ l} n_{l'}`, the start of the `l`-block of `λ↑(n)`. -/
def cumLt (ord : Λ → ℕ) (nv : Λ → ℕ) (l : Λ) : ℕ :=
  ∑ l', if ord l' < ord l then nv l' else 0

/-- `Σ_{l' ⪯ l} n_{l'}`, the end of the `l`-block of `λ↑(n)`. -/
def cumLe (ord : Λ → ℕ) (nv : Λ → ℕ) (l : Λ) : ℕ :=
  ∑ l', if ord l' ≤ ord l then nv l' else 0

omit [DecidableEq Λ] in
theorem nonempty_of_multiPart {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (i : Fin n) :
    Nonempty Λ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h2 := α.2.2
  have h3 := Fintype.sum_empty (fun l : Λ => ∑ j, ((α.1 l j : Fin (n + 1)) : ℕ))
  have h4 := i.2
  omega

/-- The canonical sorted tuple `λ↑(n)` (Eq. (50)) of the occupation vector of `α`: its `i`-th
entry is the label `l` with `Σ_{l' ≺ l} n_{l'} ≤ i < Σ_{l' ⪯ l} n_{l'}` (unique for injective
`ord`, and it exists since `Σ_l n_l = n`). -/
def sortedUp (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (i : Fin n) : Λ :=
  haveI := nonempty_of_multiPart α i
  if h : ∃ l, cumLt ord (occ α) l ≤ (i : ℕ) ∧ (i : ℕ) < cumLe ord (occ α) l then
    Classical.choose h
  else Classical.choice inferInstance

/-- `P_n` (Eq. (52)): permutations preserving the order within each equal-label block of
`λ↑(n)`, `λ↑_i = λ↑_j ⇒ p⁻¹(i) < p⁻¹(j)` for `i < j`. -/
def Pn (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) : Type :=
  {p : Equiv.Perm (Fin n) //
    ∀ i j : Fin n, i < j → sortedUp ord α i = sortedUp ord α j → p⁻¹ i < p⁻¹ j}

instance (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) : DecidableEq (Pn ord α) := by
  unfold Pn; infer_instance

instance (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) : Fintype (Pn ord α) := by
  unfold Pn; exact Fintype.ofFinite _

/-- The block component `η_λ ∈ S_{n_λ}` of `η ∈ H_n` (Eqs. (59)-(60)): `η` maps position
`Σ_{l'≺λ} n_{l'} + a` of the `λ`-block to `Σ_{l'≺λ} n_{l'} + η_λ(a)`. (Junk value `1` if `η` does
not preserve the block; this never happens for the `η = qσp⁻¹ ∈ H_n` of Eq. (72).) -/
def blockPerm (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (η : Equiv.Perm (Fin n))
    (l : Λ) : Equiv.Perm (Fin (occ α l)) :=
  if h : ∃ τ : Equiv.Perm (Fin (occ α l)), ∀ (a : Fin (occ α l)) (i : Fin n),
      (i : ℕ) = cumLt ord (occ α) l + a → (η i : ℕ) = cumLt ord (occ α) l + τ a
  then Classical.choose h else 1

end Sorting

section Induced

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable (Rt : Λ → Type*) [∀ l, Fintype (Rt l)] [∀ l, DecidableEq (Rt l)]

/-- The basis index of `R_n = ⊗_i R_{λ↑_i(n)}` (Eqs. (53), (61)). -/
abbrev RnIdx (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) :=
  ∀ i : Fin n, Rt (sortedUp ord α i)

/-- The basis index of `S_α = ⊗_λ S_{α^λ}` (Eq. (55)): one standard tableau of shape `α^λ` per
label. -/
abbrev SIdx {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) := ∀ l : Λ, SYT (rowsOf' α l) (occ α l)

/-- The basis index of `G_α = ℂ[P_n] ⊗ R_n ⊗ S_α` (Eq. (55)). -/
abbrev GIdx (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) :=
  Pn ord α × (RnIdx Rt ord α × SIdx α)

variable {Rt}

/-- `U_n(h) = ⊗_i U_{λ↑_i(n)}(h_i)` on `R_n` (Eq. (62)). -/
def UnMat {G : Type*} (irr : ∀ l, G → Matrix (Rt l) (Rt l) ℂ) (ord : Λ → ℕ) {m : Λ → ℕ}
    {n : ℕ} (α : MultiPart m n) (h : Fin n → G) :
    Matrix (RnIdx Rt ord α) (RnIdx Rt ord α) ℂ :=
  Matrix.of fun y x => ∏ i, irr (sortedUp ord α i) (h i) (y i) (x i)

/-- `P_{R_n}(η) ⊗_i |v_i⟩ = ⊗_i |v_{η⁻¹(i)}⟩` (Eq. (63)). -/
def PRnMat (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (η : Equiv.Perm (Fin n)) :
    Matrix (RnIdx Rt ord α) (RnIdx Rt ord α) ℂ :=
  Matrix.of fun y x =>
    if ∀ i, sortedUp ord α i = sortedUp ord α (η.symm i) ∧ HEq (y i) (x (η.symm i)) then 1
    else 0

/-- `g_α(η) = ⊗_λ g_{α^λ}(η_λ)` on `S_α` (Eq. (62)), with Young's orthogonal form. -/
def gAlpha (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (η : Equiv.Perm (Fin n)) :
    Matrix (SIdx α) (SIdx α) ℂ :=
  Matrix.of fun s' s => ∏ l, youngOrth (rowsOf' α l) (occ α l) (blockPerm ord α η l) (s' l) (s l)

/-- The fixed induced matrices `γ_α(g, σ)` on `G_α` (Eq. (75)):
`γ_α(g,σ)(|p⟩ ⊗ |v⟩) = |q⟩ ⊗ ((U_n(q·g) P_{R_n}(η)) ⊗ g_α(η))|v⟩` with
`q = p_{σ·(p⁻¹·λ↑(n))}` and `η = qσp⁻¹` (Eq. (72)), `(q·g)_i = g_{q⁻¹(i)}`. -/
def gammaInd {G : Type*} (irr : ∀ l, G → Matrix (Rt l) (Rt l) ℂ) (ord : Λ → ℕ) {m : Λ → ℕ}
    {n : ℕ} (α : MultiPart m n) (w : Wr G n) : Matrix (GIdx Rt ord α) (GIdx Rt ord α) ℂ :=
  Matrix.of fun a b =>
    let p : Equiv.Perm (Fin n) := b.1.1
    let σ := w.2
    let word : Fin n → Λ := fun i => sortedUp ord α (p (σ.symm i))
    let q := stableSortPerm ord word
    let η := q * σ * p⁻¹
    if a.1.1 = q then
      (UnMat irr ord α (fun i => w.1 (q.symm i)) * PRnMat ord α η :
          Matrix (RnIdx Rt ord α) (RnIdx Rt ord α) ℂ) a.2.1 b.2.1 *
        gAlpha ord α η a.2.2 b.2.2
    else 0

/-- A generalized Schur transform adapted to fixed matrices `γ_a` on dependent index types
(Eqs. (56)-(57)): a unitary `U_Sch : ℂ^K → ⊕_a ℂ^{G_a} ⊗ ℂ^{u_a}` with
`U_Sch R(w) U_Sch† = ⊕_a γ_a(w) ⊗ 1_{u_a}`. The only freedom left for fixed irreducible
pairwise inequivalent `γ_a` is a unitary on each multiplicity space `ℂ^{u_a}`. -/
def IsAdaptedSchurDep {W K : Type*} [Fintype K] [DecidableEq K] {A : Type*} [Fintype A]
    [DecidableEq A] {Gi : A → Type*} [∀ a, Fintype (Gi a)] [∀ a, DecidableEq (Gi a)]
    (R : W → Matrix K K ℂ) (γ : ∀ a, W → Matrix (Gi a) (Gi a) ℂ) (u : A → ℕ)
    (Usch : Matrix (Σ a, Gi a × Fin (u a)) K ℂ) : Prop :=
  IsUnitaryMap Usch ∧ ∀ w, Usch * R w * Uschᴴ =
    Matrix.blockDiagonal' fun a => γ a w ⊗ₖ (1 : Matrix (Fin (u a)) (Fin (u a)) ℂ)

end Induced

section Registers

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The labels listed in increasing `ord` order. -/
def labelList (ord : Λ → ℕ) : List Λ :=
  (Finset.univ.toList).mergeSort (fun a b => decide (ord a ≤ ord b))

/-- `x` in `b` binary digits (least significant first), as a list of bits. -/
def natBits (b x : ℕ) : List (Fin 2) := bitsList (binDigits b x)

/-- Register `|α⟩` (Eq. (338)): for each label in `ord` order, the `m_λ` row lengths of `α^λ`,
each in `⌈log₂(n+1)⌉` bits. -/
def encAlpha (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) : List (Fin 2) :=
  ((labelList ord).map fun l =>
    (List.ofFn fun i : Fin (m l) => natBits (Nat.clog 2 (n + 1)) (α.1 l i)).flatten).flatten

/-- Register `ℂ[P_n]`: `p` as the list `p(0), …, p(n-1)`, each in `⌈log₂ n⌉` bits. -/
def encPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : List (Fin 2) :=
  (List.ofFn fun i : Fin n => natBits (Nat.clog 2 n) (p i)).flatten

/-- A standard tableau as its Yamanouchi word, `⌈log₂ r⌉` bits per letter, right-padded with
zeros to `len` bits. -/
def encSYT {r m : ℕ} {μ : Fin r → ℕ} (len : ℕ) (T : SYT μ m) : List (Fin 2) :=
  ((List.ofFn fun t : Fin m => natBits (Nat.clog 2 r) (T.1 t)).flatten).rightpad len 0

/-- Register `S_α`: for each label in `ord` order, the tableau of `α^λ`, padded to the fixed width
`n ⌈log₂ m_λ⌉`. -/
def encSIdx (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (α : MultiPart m n) (s : SIdx α) :
    List (Fin 2) :=
  ((labelList ord).map fun l => encSYT (n * Nat.clog 2 (m l)) (s l)).flatten

/-- The output configuration of the generalized Schur transform on `N` wires (Eq. (338), Fig. 6):
registers `|α⟩`, `ℂ[P_n]`, `R_n` (site by site with `encR`), `S_α`, `U_α` (with `encU`), then zeros. -/
def schurOutCfg {Rt : Λ → Type*} [∀ l, Fintype (Rt l)] [∀ l, DecidableEq (Rt l)] (N : ℕ)
    (ord : Λ → ℕ) {m : Λ → ℕ} {n : ℕ} (encR : ∀ l, Rt l → List (Fin 2)) {u : MultiPart m n → ℕ}
    {bU : ℕ} (encU : ∀ α, Fin (u α) → (Fin bU → Fin 2))
    (x : Σ α : MultiPart m n, GIdx Rt ord α × Fin (u α)) : Fin N → Fin 2 :=
  blocksCfg N [encAlpha ord x.1, encPerm x.2.1.1.1,
    (List.ofFn fun i : Fin n => encR _ (x.2.1.2.1 i)).flatten, encSIdx ord x.1 x.2.1.2.2,
    bitsList (encU x.1 x.2.2)]

end Registers

end CovariantLearning


