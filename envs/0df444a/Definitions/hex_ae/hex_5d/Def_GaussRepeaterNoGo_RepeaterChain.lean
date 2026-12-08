-- Prove2me | Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
-- name    : GaussRepeaterNoGo_RepeaterChain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:59.073377+00:00
-- url     : https://prove2.me/theorems/ae5df48d-20d4-51a9-bc3d-28379fdb87cc
-- title:
--   The $N$-mode pure-loss channel $\mathcal A_\eta$ and the class of Gaussian repeater chains $\mathcal R_\eta$ (Fig. 1)
-- statement:
--   $\mathcal A_\eta$ on $N$ modes is the Gaussian channel with $X=\sqrt\eta I$, $Y=(1-\eta)I$, $\delta=0$. A Gaussian repeater chain has $r=s+1\ge1$ nodes and segment transmissivities $\gamma_1,\dots,\gamma_{r+1}$ (`γ : Fin (s+2) → ℝ`). The modes are the $N$ input modes, $L$ working modes per node and $M$ link modes per link $\ell<s$. The chain is the instrument $\mathcal R=\mathrm{Out}\circ P_2\circ\mathrm{Tr}\circ P_1\circ\mathrm{Inj}$:
--   1. the input passes through $\mathcal A_{\gamma_1}$ to node $1$ (all other modes start in the vacuum);
--   2. $P_1$: a GLOCC protocol among the nodes prepares the link states on working and link modes (node $\ell$ holds link $\ell$); the input is not touched;
--   3. the link modes of link $\ell$ go through $\mathcal A_{\gamma_{\ell+2}}$ to node $\ell+1$;
--   4. $P_2$: a GLOCC protocol among the nodes, node $1$ now holding the input, depending on the records of $P_1$ (the paper's GLOCC followed by the teleportation of the input from node $1$ to node $r$);
--   5. $N$ distinct working modes of node $r$ go through $\mathcal A_{\gamma_{r+1}}$ to the receiver; everything else is discarded.
--   All records are kept ($M$). $\mathcal R$ must be an instrument.
--
--   **Formalization Note** Fixed mode sets with unused modes in the vacuum, and $L$, $M$ chosen large enough, change no instance: a link with fewer modes leaves the others in the vacuum, which a node could prepare itself. Teleportation is not a separate stage: any Gaussian teleportation (homodyne detection at node $1$, communication, displacement at node $r$) is a part of $P_2$; $P_2$ may also act on the input together with the link systems, which contains the paper's ordering (GLOCC on the links, then teleportation).
-- source:
--   arXiv:2606.05097v2, pp. 2-3 (Main results, Fig. 1) and p. 4 (Fig. 2, proof of Theorem 1)

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic

open MeasureTheory
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

/-!
# The pure-loss channel and the Gaussian repeater chain `R_η`

Ahmed, Smith, arXiv:2606.05097v2, p. 2 (pure-loss channel `A_η`; "Main results": repeater
nodes restricted to arbitrary Gaussian operations, arbitrary classical communication), p. 3
(Fig. 1; `R_η : A → BM`, `M` holding all classical information), p. 4 (Fig. 2; proof of
Theorem 1).

**Pure loss.** `IsPureLoss N η A`: `A` is the `N`-mode attenuation channel `A_η`, the Gaussian
channel with `X = √η I`, `Y = (1 − η) I`, `δ = 0` (`V ↦ ηV + (1 − η)I`, `d ↦ √η d` on every mode).

**The chain.** There are `s + 1` repeater nodes `R_1, …, R_{s+1}` (`r = s + 1 ≥ 1`), indexed by
`Fin (s + 1)`, and `s + 2` segments with transmissivities `γ : Fin (s + 2) → ℝ`: `γ 0` from the
sender to node `0`, `γ (ℓ + 1)` from node `ℓ` to node `ℓ + 1`, `γ (s + 1)` from the last node
to the receiver. All modes of the protocol form the fixed set
`ChainMode N s L M = Fin N ⊕ ((Fin (s+1) × Fin L) ⊕ (Fin s × Fin M))`:
the `N` input modes, `L` working modes at each node, and `M` link modes per link `ℓ : Fin s`.
`R z (ρ)` is the composition (outcome string `z = (x₁, x₂)`):
1. `Inj`: the sender's `N`-mode input passes through `A_{γ 0}` and arrives at node `0`
   (`ρ ↦ A_{γ 0}(ρ) ⊗ vacuum` on all other modes);
2. `P₁ x₁`: link preparation, a Gaussian LOCC protocol among the nodes acting on their working
   modes and on the link modes they will send (node `ℓ` holds the link modes of link `ℓ`); the input
   modes are untouched (`none`). This prepares arbitrary Gaussian link states, possibly correlated
   through classical communication;
3. `Tr`: for every link `ℓ`, its link modes go through `A_{γ (ℓ+1)}` to node `ℓ + 1`;
4. `P₂ x₁ x₂`: a Gaussian LOCC protocol among the nodes (node `0` now holds the input modes, node
   `ℓ + 1` the link modes of link `ℓ`), depending on the earlier records `x₁`. This contains the
   paper's GLOCC protocol followed by the Gaussian teleportation of the input from node `0` to the
   last node;
5. `Out`: `N` working modes `e` of the last node go through `A_{γ (s+1)}` to the receiver; all
   other modes are discarded.
Every record is kept in `z ∈ ℝ^{K₁ + K₂}`, the register `M`.
-/

namespace GaussRepeaterNoGo

/-- `A` is the `N`-mode pure-loss (attenuation) channel `A_η`: the Gaussian channel with
`X = √η I`, `Y = (1 − η) I`, `δ = 0`. -/
def IsPureLoss (N : ℕ) (η : ℝ) (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) :
    Prop :=
  IsGaussianChannel (Real.sqrt η • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ))
    ((1 - η) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ)) 0 A

/-- All modes of a repeater chain: `N` input modes, `L` working modes per node, `M` link modes per
link. -/
abbrev ChainMode (N s L M : ℕ) : Type := Fin N ⊕ ((Fin (s + 1) × Fin L) ⊕ (Fin s × Fin M))

/-- Owners during link preparation: node `k` holds its working modes, node `ℓ` the link modes of
link `ℓ`; the input modes are not yet available to any node. -/
def ownBefore {N s L M : ℕ} : ChainMode N s L M → Option (Fin (s + 1))
  | Sum.inl _ => none
  | Sum.inr (Sum.inl (k, _)) => some k
  | Sum.inr (Sum.inr (ℓ, _)) => some ℓ.castSucc

/-- Owners after the transmissions: node `0` holds the input modes, node `k` its working modes,
node `ℓ + 1` the link modes of link `ℓ`. -/
def ownAfter {N s L M : ℕ} : ChainMode N s L M → Option (Fin (s + 1))
  | Sum.inl _ => some 0
  | Sum.inr (Sum.inl (k, _)) => some k
  | Sum.inr (Sum.inr (ℓ, _)) => some ℓ.succ

/-- `X` of the injection: the input mode `j` is mapped to the chain mode `inl j` with factor
`√γ₀`. -/
noncomputable def injX (N s L M : ℕ) (γ₀ : ℝ) :
    Matrix (ChainMode N s L M × Fin 2) (Fin N × Fin 2) ℝ :=
  fun a b => if a = (Sum.inl b.1, b.2) then Real.sqrt γ₀ else 0

/-- `Y` of the injection: `(1 − γ₀)` on the input modes (loss), `1` (vacuum) on all other modes. -/
def injY (N s L M : ℕ) (γ₀ : ℝ) :
    Matrix (ChainMode N s L M × Fin 2) (ChainMode N s L M × Fin 2) ℝ :=
  Matrix.diagonal (fun a => match a.1 with
    | Sum.inl _ => 1 - γ₀
    | Sum.inr _ => 1)

/-- `X` of the transmissions: `√γ (ℓ+1)` on the link modes of link `ℓ`, identity elsewhere. -/
noncomputable def transX (N s L M : ℕ) (γ : Fin (s + 2) → ℝ) :
    Matrix (ChainMode N s L M × Fin 2) (ChainMode N s L M × Fin 2) ℝ :=
  Matrix.diagonal (fun a => match a.1 with
    | Sum.inr (Sum.inr (ℓ, _)) => Real.sqrt (γ ℓ.succ.castSucc)
    | _ => 1)

/-- `Y` of the transmissions: `1 − γ (ℓ+1)` on the link modes of link `ℓ`, `0` elsewhere. -/
def transY (N s L M : ℕ) (γ : Fin (s + 2) → ℝ) :
    Matrix (ChainMode N s L M × Fin 2) (ChainMode N s L M × Fin 2) ℝ :=
  Matrix.diagonal (fun a => match a.1 with
    | Sum.inr (Sum.inr (ℓ, _)) => 1 - γ ℓ.succ.castSucc
    | _ => 0)

/-- `X` of the output: output mode `j` is the working mode `e j` of the last node, with factor
`√γ_last`; every other chain mode is traced out. -/
noncomputable def outX (N s L M : ℕ) (e : Fin N → Fin L) (γlast : ℝ) :
    Matrix (Fin N × Fin 2) (ChainMode N s L M × Fin 2) ℝ :=
  fun a b => if b = (Sum.inr (Sum.inl (Fin.last s, e a.1)), a.2) then Real.sqrt γlast else 0

/-- `R` is a Gaussian repeater chain with `s + 1` nodes and segment transmissivities `γ`, an
`N`-mode instrument with `K` real records: `R = Out ∘ P₂ ∘ Tr ∘ P₁ ∘ Inj` as described in the
module header, with `Inj`, `Tr`, `Out` the stated Gaussian channels, `P₁` and `P₂` Gaussian LOCC
protocols among the nodes (owners before and after the transmissions; `P₂` may depend on the
records of `P₁`), and every record kept; `R` is an instrument (its record law is measurable). -/
def IsGaussianRepeaterChain (N s : ℕ) (γ : Fin (s + 2) → ℝ) (K : ℕ)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) : Prop :=
  ∃ (L M K₁ K₂ : ℕ) (hK : K₁ + K₂ = K) (e : Fin N → Fin L)
    (Inj : OscillatorKernel (Fin N) → OscillatorKernel (ChainMode N s L M))
    (P₁ : (Fin K₁ → ℝ) → OscillatorKernel (ChainMode N s L M) →
      OscillatorKernel (ChainMode N s L M))
    (Tr : OscillatorKernel (ChainMode N s L M) → OscillatorKernel (ChainMode N s L M))
    (P₂ : (Fin K₁ → ℝ) → (Fin K₂ → ℝ) → OscillatorKernel (ChainMode N s L M) →
      OscillatorKernel (ChainMode N s L M))
    (Out : OscillatorKernel (ChainMode N s L M) → OscillatorKernel (Fin N)),
    Function.Injective e ∧
    IsGaussianChannel (injX N s L M (γ 0)) (injY N s L M (γ 0)) 0 Inj ∧
    IsGLOCC ownBefore K₁ P₁ ∧
    IsGaussianChannel (transX N s L M γ) (transY N s L M γ) 0 Tr ∧
    (∀ x₁, IsGLOCC ownAfter K₂ (P₂ x₁)) ∧
    IsGaussianChannel (outX N s L M e (γ (Fin.last (s + 1))))
      ((1 - γ (Fin.last (s + 1))) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ)) 0 Out ∧
    IsInstrument R ∧
    ∀ (z : Fin K → ℝ) (ρ : OscillatorKernel (Fin N)),
      R z ρ = Out (P₂ (fun i => z (Fin.cast hK (Fin.castAdd K₂ i)))
        (fun i => z (Fin.cast hK (Fin.natAdd K₁ i)))
        (Tr (P₁ (fun i => z (Fin.cast hK (Fin.castAdd K₂ i))) (Inj ρ))))

end GaussRepeaterNoGo


