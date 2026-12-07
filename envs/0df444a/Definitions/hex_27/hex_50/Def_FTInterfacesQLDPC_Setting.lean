-- Prove2me | Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting
-- name    : FTInterfacesQLDPC_Setting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:41.058526+00:00
-- url     : https://prove2.me/theorems/27509ff9-96cb-52a1-97c4-178f12ec3104
-- title:
--   Fault-tolerant error correction (Definition 23) and the standing assumptions of Section 4
-- statement:
--   The hypotheses under which the interfaces are built.
--
--   **Fault-tolerant error correction (Definition 23).** For every level $r$ there is a circuit $\Phi_{EC_r}$ with $n_r$-qubit input and output, of depth at most a constant $D$, working on at most $n_r+a\,m_r$ qubits, and there are constants $\delta_{\rm th},\beta_1,\beta_2,\kappa,c,c'>0$ (uniform in $r$) such that: for every number $h$ of blocks, every reference $R$, all gauge states and every channel $\mathcal N$ with $|\mathcal N|_{\rm red}\le\beta_1n_r+\beta_2n_r$ on each block, every $\delta<\delta_{\rm th}$ and every choice of the fault channels,
--   $$(\tilde{\mathcal T}^{\otimes h}_{\Phi_{EC_r}}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])=(1-\tau)\,\mathcal N'\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])+\tau\,\mathcal Z\circ\mathcal N\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R]),$$
--   with $|\mathcal N'|_{\rm red}\le\beta_2n_r+\kappa n_r\delta$ on each block, $0\le\tau\le h(c\delta)^{c'n_r}$ and $\mathcal Z$ a channel (eq. (52)).
--
--   **Standing assumptions of Section 4.** The code family satisfies eqs. (44)–(46) (with the QLDPC property and the trivial $C_1$), has an efficient classical decoder correcting reduced weight $\tfrac\beta2n_r-1$, and has fault-tolerant error correction according to Definition 23. Every statement of Sections 4 and 5 is made under these assumptions.
--
--   **Register bookkeeping.** When a block of $C_r$ is mapped to $2^{r-r'}$ blocks of $C_{r'}$, its $m_r=2^{r-r'}m_{r'}$ logical qubits are divided into consecutive groups of $m_{r'}$, the $i$-th group going to the $i$-th block (p. 25).
--
--   **Encodings at several levels.** For blocks $b$ of codes $C_{\ell(b)}$ with gauge states $\eta_b$, the encoding $\bigotimes_b\mathcal E_{\ell(b),\eta_b}$ (used in footnote 11 of Lemma 31).
--
--   **Formalization Note** The $O(1)$ depth and $O(m_r)$ ancillas of Definition 23 are explicit constants $D$ and $a$. The gauge state of each block is arbitrary (eq. (49)) and is chosen block by block.
-- source:
--   arXiv:2602.16948v2, Section 3.2, p. 21 (Definition 23, eq. (52)), p. 22 (eq. (53)); Section 4 preamble, p. 22; p. 25 (division B'_i)

import Mathlib
import Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels
import Definitions.hex_52.hex_82.Def_FTInterfacesQLDPC_Codes
import Definitions.hex_e3.hex_74.Def_FTInterfacesQLDPC_Circuits

/-!
# Fault-tolerant error correction (Definition 23) and the standing assumptions of Section 4

Christandl, Fawzi, Goswami, *Fault-tolerant interfaces for quantum LDPC codes*,
arXiv:2602.16948v2, Section 3.2 (p. 21, Definition 23, eq. (52); p. 22, eq. (53)) and the
preamble of Section 4 (p. 22): the code family satisfies eqs. (44)–(46), it has an efficient
classical decoder, and it has fault-tolerant error correction according to Definition 23.

Conventions.
* `h` blocks of `C_r` are the qubits `Fin h × Fin n_r`; their logical qubits are
  `Fin h × Fin m_r`. The encoding `E_r^{⊗h}` uses a gauge state `η i` for block `i`
  (eq. (49): the gauge state is arbitrary and suppressed in the paper's notation).
* `O(1)` and `O(m_r)` in Definition 23 are explicit constants `D` (depth) and `a` (ancillas),
  uniform in `r`; all constants of Definition 23 are uniform in `r`.
-/

namespace FTInterfacesQLDPC

open Matrix

/-- A family of gauge states `η i` (one per block) for the code `C`. -/
def GaugeStates {n : ℕ} (C : SubsystemCSS n) (S : Type) : Type :=
  S → Matrix (Qb (Fin C.g)) (Qb (Fin C.g)) ℂ

/-- Every gauge state of the family is a density operator. -/
def GaugeStates.Valid {n : ℕ} {C : SubsystemCSS n} {S : Type} (η : GaugeStates C S) : Prop :=
  ∀ s, IsDensity (η s)

/-- Data of fault-tolerant error correction for the family `F` (Definition 23): an
error-correction circuit `ec r` with `n_r`-qubit input and output for every `r`, and the
constants of the definition. -/
structure FTECData (F : CodeFamily) where
  /-- the error-correction circuit `Φ_{EC_r}` -/
  ec : ∀ r, IOCircuit (Fin (F.n r)) (Fin (F.n r))
  /-- depth bound (`O(1)`) -/
  D : ℝ
  /-- ancilla constant (`O(m_r)` ancillas) -/
  a : ℝ
  /-- threshold `δ_th` -/
  δth : ℝ
  /-- `β₁` -/
  β₁ : ℝ
  /-- `β₂` -/
  β₂ : ℝ
  /-- `κ` -/
  κ : ℝ
  /-- `c` -/
  c : ℝ
  /-- `c'` -/
  c' : ℝ

/-- **Definition 23** (fault-tolerant error correction), for every level `r ≥ 1` with uniform
constants: `Φ_{EC_r}` has depth at most `D` and works on at most `n_r + a m_r` qubits, and for every
number of blocks `h`, every reference `R`, all gauge states, every channel `N` with
`|N|_red ≤ β₁ n_r + β₂ n_r` on each block and every `δ < δ_th`, for every choice of the fault
channels, eq. (52) holds:
`(T̃_{Φ_{EC_r}}^{⊗h} ⊗ I[R]) ∘ N ∘ (E_r^{⊗h} ⊗ I[R]) = (1 - τ) N' ∘ (E_r^{⊗h} ⊗ I[R]) +
τ Z ∘ N ∘ (E_r^{⊗h} ⊗ I[R])` with `|N'|_red ≤ β₂ n_r + κ n_r δ` on each block,
`τ ≤ h (c δ)^{c' n_r}` and `Z` an arbitrary channel. -/
def FTECData.IsFTEC {F : CodeFamily} (E : FTECData F) : Prop :=
  0 < E.D ∧ 0 < E.a ∧ 0 < E.δth ∧ 0 < E.β₁ ∧ 0 < E.β₂ ∧ 0 < E.κ ∧ 0 < E.c ∧ 0 < E.c' ∧
  ∀ r, 1 ≤ r →
    ((E.ec r).circ.d : ℝ) ≤ E.D ∧ ((E.ec r).circ.qubitCount : ℝ) ≤ F.n r + E.a * F.m r ∧
    ∀ (h : ℕ), 1 ≤ h → ∀ (R : Type) [Fintype R] [DecidableEq R]
      (η : GaugeStates (F.code r) (Fin h)) (N : Chan (Qb (Fin h × Fin (F.n r)) × R)
        (Qb (Fin h × Fin (F.n r)) × R)),
      η.Valid → IsChannel N → UnifRedWeightLE (F.code r) (E.β₁ * F.n r + E.β₂ * F.n r) N →
      ∀ δ : ℝ, 0 < δ → δ < E.δth → ∀ Z : Fin h → (E.ec r).circ.Faults,
        (∀ i, (E.ec r).circ.ValidFaults (Z i)) →
        ∃ (τ : ℝ) (N' : Chan (Qb (Fin h × Fin (F.n r)) × R) (Qb (Fin h × Fin (F.n r)) × R))
          (Zc : Chan (Qb (Fin h × Fin (F.n r)) × R) (Qb (Fin h × Fin (F.n r)) × R)),
          0 ≤ τ ∧ τ ≤ 1 ∧ τ ≤ h * (E.c * δ) ^ (E.c' * F.n r) ∧
          IsChannel N' ∧ UnifRedWeightLE (F.code r) (E.β₂ * F.n r + E.κ * F.n r * δ) N' ∧
          IsChannel Zc ∧
          withRef R (blocksChan fun i => (E.ec r).io.noisy δ (Z i)) ∘ N ∘
              withRef R (encBlocks (F.code r) η) =
            mix τ (N' ∘ withRef R (encBlocks (F.code r) η))
              (Zc ∘ N ∘ withRef R (encBlocks (F.code r) η))

/-- The standing assumptions of Section 4 (p. 22): a code family satisfying eqs. (44)–(46) (with
the QLDPC property and the trivial `C_1`), an efficient classical decoder correcting reduced
weight `(β/2) n_r − 1`, and fault-tolerant error correction according to Definition 23. -/
structure Setting where
  /-- the code family `C_r` -/
  fam : CodeFamily
  /-- rate constant of eq. (44) -/
  α : ℝ
  /-- distance constant of eq. (46) -/
  β : ℝ
  /-- the fault-tolerant error correction of Definition 23 -/
  ftec : FTECData fam

/-- The standing assumptions hold. -/
def Setting.Holds (S : Setting) : Prop :=
  S.fam.IsStanding S.α S.β ∧ S.fam.HasEfficientDecoder S.β ∧ S.ftec.IsFTEC

/-! ### Register bookkeeping for the interfaces -/

/-- The paper's division of the `m_r` logical qubits of a block of `C_r` into `2^{r-r'}` consecutive
groups of `m_{r'}` (p. 25, `B'_i = {b_{(i-1) m_{r'}+1}, …, b_{i m_{r'}}}`), given
`m_r = 2^{r-r'} m_{r'}`. -/
def levelSplit (F : CodeFamily) (r r' : ℕ) (hm : F.m r = 2 ^ (r - r') * F.m r') :
    Fin (F.m r) ≃ Fin (2 ^ (r - r')) × Fin (F.m r') :=
  (finCongr hm).trans finProdFinEquiv.symm

/-- Refining every block `S × I` along `I ≃ J × K` into `(S × J) × K`. -/
def refineBlocks {S I J K : Type} (e : I ≃ J × K) : S × I ≃ (S × J) × K :=
  (Equiv.prodCongr (Equiv.refl S) e).trans (Equiv.prodAssoc S J K).symm

/-- `Qb (A ⊕ B) × R ≃ Qb B × (Qb A × R)`. -/
def sumRefEquivR (A B R : Type) : Qb (A ⊕ B) × R ≃ Qb B × (Qb A × R) :=
  ((Equiv.arrowCongr (Equiv.sumComm A B) (Equiv.refl (ZMod 2))).prodCongr (Equiv.refl R)).trans
    (sumRefEquiv B A R)

/-- Encoding of blocks of codes of different levels: block `b` is a block of `C_{lev b}` with gauge
state `η b`, `⊗_b E_{lev b, η b}` from the logical qubits `Σ b, Fin m_{lev b}` to the physical
qubits `Σ b, Fin n_{lev b}` (Lemma 31, footnote 11). -/
noncomputable def levelEnc (F : CodeFamily) {B : Type} [Fintype B] [DecidableEq B] (lev : B → ℕ)
    (η : (b : B) → Matrix (Qb (Fin (F.code (lev b)).g)) (Qb (Fin (F.code (lev b)).g)) ℂ) :
    Chan (Qb (Σ b, Fin (F.m (lev b)))) (Qb (Σ b, Fin (F.n (lev b)))) :=
  reindexChan (Equiv.piCurry fun b (_ : Fin (F.n (lev b))) => ZMod 2).symm ∘
    piChan (α := fun b => Qb (Fin (F.code (lev b)).m)) (β := fun b => Qb (Fin (F.n (lev b))))
      (fun b => (F.code (lev b)).enc (η b)) ∘
    reindexChan (Equiv.piCurry fun b (_ : Fin (F.m (lev b))) => ZMod 2)

end FTInterfacesQLDPC


