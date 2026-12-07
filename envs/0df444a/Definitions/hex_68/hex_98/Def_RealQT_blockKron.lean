-- Prove2me | Definitions.hex_68.hex_98.Def_RealQT_blockKron
-- name    : RealQT_blockKron
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:25.037751+00:00
-- url     : https://prove2.me/theorems/6898b10f-6f56-5143-ad07-05bb8b0fb32c
-- title:
--   Kronecker products over parties and over the blocks of a partition
-- statement:
--   Let $n$ subsystems carry Hilbert spaces $\mathbb C^{d_1},\dots,\mathbb C^{d_n}$ (or real ones), and let a partition of $\{1,\dots,n\}$ into blocks $P_1,\dots,P_p$ be given by a labelling $b$ (block $s$ is $\{i: b(i)=s\}$). This item provides
--
--   1. the Kronecker product over the subsystems $M_1\otimes_K\cdots\otimes_K M_n$;
--   2. the Kronecker product over the blocks $\bigotimes_{K,s}M_s$ of matrices $M_s$ acting on the block spaces $\bigotimes_{i\in P_s}\mathbb C^{d_i}$, with the reordering of subsystems (the permutation $\Pi$ of the source) built into the indexing;
--   3. the tensor product over the blocks $\bigotimes_{K,s}\mathcal E_s$ of maps $\mathcal E_s$ between operator spaces of the blocks (possibly changing the subsystem dimensions), defined as the linear extension of $\bigotimes_s X_s\mapsto\bigotimes_s\mathcal E_s(X_s)$ through matrix units.
--
--   These encode locality: measurements of separated laboratories are Kronecker products of local operators (p. 10–11), and the channels and measurements of the adaptive protocol factorise over the blocks of the locality partitions (eqs. (72), (75), (87), (89)).
--
--   **Formalization Note** Entrywise $(\bigotimes_i M_i)_{x,y}=\prod_i (M_i)_{x_i,y_i}$. The labelling need not be onto (an unused label is a trivial block); results that need nonempty blocks assume it explicitly.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, locality assumption p. 10–11; Definition 2 (eqs. (6)–(7)), p. 11; S.I. C.1 eqs. (72), (75), p. 49, (87), (89), p. 51 (PDF pp. 10–11, 49, 51)

import Mathlib

namespace RealQT

/-!
# Kronecker products over parties and over the blocks of a partition

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1: locality (p. 10–11: commuting measurements of separated labs are
Kronecker products of local operators), Definition 2 (eqs. (6)–(7), p. 11), and the block-factorised
channels and measurements of S.I. C.1 (eqs. (72), (75), p. 49, and (86)–(89), p. 51).

The `n` subsystems are `Fin n`, subsystem `i` with Hilbert space indexed by `κ i`; the joint space
`⊗ᵢ H_i` is indexed by `∀ i, κ i`. A partition of the subsystems into `p` blocks is given by a
labelling `b : Fin n → Fin p` (block `s` is `{i | b i = s}`); its block spaces are
`BlockSpace κ b s = ∀ i ∈ block s, κ i`.

* `piKron M = M₁ ⊗_K ⋯ ⊗_K Mₙ`, one factor per subsystem.
* `blockKron b M = ⊗_K over the blocks s of M_s`, each `M_s` acting on block `s`; the reordering of
  the subsystems (the source's permutation `Π_µ`) is explicit in the indexing.
* `blockMap b E = ⊗_K over the blocks s of E_s` for maps `E_s` between operator spaces of the blocks
  (possibly changing the subsystem spaces from `κ` to `κ'`): the linear extension of
  `⊗_s X_s ↦ ⊗_s E_s(X_s)`, written through matrix units.

**Formalization Note.** Entrywise, `(⊗ᵢ Mᵢ)_{x,y} = ∏ᵢ (Mᵢ)_{xᵢ,yᵢ}`, which is the Kronecker
product. `blockMap b E` is the tensor product of the `E_s` when they are linear (all channels and
subchannels used in the mission are).
-/

variable {n p : ℕ}

/-- The space of block `s` of the partition `b`: `∀ i ∈ {i | b i = s}, κ i`. -/
abbrev BlockSpace (κ : Fin n → Type*) (b : Fin n → Fin p) (s : Fin p) : Type _ :=
  ∀ i : {i : Fin n // b i = s}, κ i.1

/-- Kronecker product over the parties, `M₁ ⊗_K ⋯ ⊗_K Mₙ`. -/
def piKron {R : Type*} [CommMonoid R] {κ : Fin n → Type*} (M : ∀ i, Matrix (κ i) (κ i) R) :
    Matrix (∀ i, κ i) (∀ i, κ i) R :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- Kronecker product over the blocks of the partition `b`, `⊗_{s} M_s`. -/
def blockKron {R : Type*} [CommMonoid R] {κ : Fin n → Type*} (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) : Matrix (∀ i, κ i) (∀ i, κ i) R :=
  Matrix.of fun x y => ∏ s, M s (fun i => x i.1) (fun i => y i.1)

/-- Tensor product over the blocks of `b` of maps `E_s : L(H_s) → L(K_s)`, extended linearly from
matrix units: `(⊗_s E_s)(X) = ∑_{x,y} X_{x,y} ⊗_s E_s(e_{x_s, y_s})`. -/
def blockMap {R : Type*} [CommRing R] {κ κ' : Fin n → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p)
    (E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R →
      Matrix (BlockSpace κ' b s) (BlockSpace κ' b s) R)
    (X : Matrix (∀ i, κ i) (∀ i, κ i) R) : Matrix (∀ i, κ' i) (∀ i, κ' i) R :=
  ∑ x, ∑ y, X x y • blockKron b
    (fun s => E s (Matrix.single (fun i => x i.1) (fun i => y i.1) (1 : R)))

end RealQT


