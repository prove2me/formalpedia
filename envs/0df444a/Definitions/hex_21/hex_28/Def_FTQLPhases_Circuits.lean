-- Prove2me | Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
-- name    : FTQLPhases_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:24.373167+00:00
-- url     : https://prove2.me/theorems/21286c4f-3066-5aed-8679-8260c89fec1c
-- title:
--   LC circuits, local reversibility (Eq. (2)), measurement-feedback and QL circuits (Eqs. (4)-(6)), noisy realizations (Eqs. (18)-(21))
-- statement:
--   An $(r,\ell)$ LC circuit $C=C_\ell\circ\dots\circ C_1$ has layers of local channel gates $C_{i,\alpha}$ of range $\le r$ with disjoint regions. It is locally reversible w.r.t. $\Sigma$ with reversal $\tilde C=\tilde C_1\circ\dots\circ\tilde C_\ell$ if $\sum_{i,\alpha}\|\tilde C_{i,\alpha}\circ C_{i,\alpha}(\rho^{(i-1)})-\rho^{(i-1)}\|_1=1/\Omega(\mathrm{poly}(n))$ for $\rho\in\Sigma$ (Eq. (2)), with $r'\ell=O(r\ell)$.
--
--   A measurement-feedback circuit measures $\ell_1$ layers of projective measurements and applies an LC circuit $C^{(\sigma)}$ conditioned on the outcomes: $K(\rho)=\sum_\sigma C^{(\sigma)}(\Pi_\sigma\rho\Pi_\sigma^\dagger)$ (Eq. (4)); it is deterministic w.r.t. $\Sigma$ and a subsystem $A$ if every shot gives the same state of $A$ (Eq. (5)). A QL circuit is $\Lambda=K^{(b)}\circ C^{(b)}\circ\dots\circ K^{(1)}\circ C^{(1)}$ (Eq. (6)).
--
--   Noisy realizations: $C^{N}=N_{\ell+1}\circ C_\ell\circ N_\ell\circ\dots\circ C_1\circ N_1$ (Eq. (19)) and $K^{N}(\rho)=\sum_{\sigma,\mu}\mathrm{pr}(\mu)C^{(\sigma+\mu);N}(\Pi_\sigma\rho\Pi_\sigma^\dagger)$ with outcome shifts $\mu$ modulo the number of outcomes (Eq. (20)); $\Lambda^N\in\Lambda^{(N_\tau,M_\zeta)}$ when every qudit-noise layer is in $N_\tau$ and every measurement-error distribution in $M_\zeta$.
--
--   **Formalization Note** The reversal gate $\tilde C_{i,\alpha}$ acts at the location of the gate it reverses (both in a common region of range $r$); Eq. (2) is read uniformly over $\Sigma$ and $O(r\ell)$ as $\le B(r\ell+1)$. In Eq. (6) the last $K^{(b)}$ may be absent, so an LC circuit is a QL circuit; an empty $C^{(a)}$ still carries its noise layer $N_1$ (Eq. (19) with $\ell=0$); the identity is the circuit with no blocks (no noise locations, p. 9). The subsystem $A$ of Eq. (5) is any tensor factor under a unitary identification.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section II, pp. 3-4, Eqs. (2)-(6); Section III B, p. 7, Eqs. (18)-(21)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise

/-!
# LC circuits, local reversibility, measurement-feedback and quantum-local circuits, noisy
realizations

Coane, Gu, Kubica, arXiv:2609.39879v1, Section II (pp. 3-4), Eqs. (2)-(6), Section III B
(p. 7), Eqs. (18)-(21).

**Formalization Note.**
* An `(r, ℓ)` LC circuit has `ℓ` layers; layer `i` consists of gates `C_{i,α}`, each a channel
  supported in a region of diameter `≤ r` (range `r`), with pairwise disjoint regions in a layer
  (`LCCircuit.IsRange`). Layers apply in order `C = C_ℓ ∘ … ∘ C_1` (index `0` first).
* Local reversibility (Eq. (2)) w.r.t. a family of sets of states is given with the reversal gates
  `C̃_{i,α}`; the reversal circuit is `C̃ = C̃_1 ∘ … ∘ C̃_ℓ` (`LCCircuit.reversal`). Reading: the
  reversal gate `C̃_{i,α}` acts at the location of the gate it reverses, both inside a common region
  of range `r` (the circuit's range). The bound of Eq. (2) is read uniformly over the set.
  `IsLocRev` asks for some reversal of range `r'` with `r'ℓ = O(rℓ)` (read as
  `r'ℓ ≤ B (rℓ + 1)`).
* A measurement-feedback circuit (Eq. (4)) measures `ℓ₁` layers of projective measurements
  (outcomes of a measurement with `k` outcomes in `ZMod k`), with the product projector `Π_σ`
  applied in order, then applies an `(r, ℓ₂)` LC circuit `C^{(σ)}` conditioned on the outcomes.
  It is deterministic (Eq. (5)) with respect to a set of states and a subsystem `A` (a tensor
  factor `A ⊗ B` of the Hilbert space under some unitary identification).
* A QL circuit (Eq. (6)) is `Λ = K^{(b)} ∘ C^{(b)} ∘ … ∘ K^{(1)} ∘ C^{(1)}`: a finite sequence of
  blocks `K^{(a)} ∘ C^{(a)}`, where the measurement-feedback part may be absent (so that an LC
  circuit is a QL circuit). The identity is the empty sequence (no noise locations, p. 9).
* Noisy realizations (Eqs. (18)-(20)): an LC circuit `C` of `ℓ` layers becomes
  `N_{ℓ+1} ∘ C_ℓ ∘ N_ℓ ∘ … ∘ C_1 ∘ N_1` (for `ℓ = 0` this is the single layer `N_1`); a
  measurement-feedback circuit becomes `Σ_{σ,μ} pr(μ) C^{(σ+μ);N}(Π_σ ρ Π_σ†)` with outcome
  errors `μ` (shifts modulo `k_α`).
  `(𝒩_τ, M_ζ)`: every qudit-noise layer lies in `𝒩_τ` and every measurement-error distribution is
  `ζ`-bounded over the supports `supp μ` (Eq. (21)).
-/

open Matrix

namespace FTQLPhases

/-- Compose a list of maps, applying the head first: `compAll [f₀, f₁, …] = … ∘ f₁ ∘ f₀`. -/
def compAll {α : Type} : List (α → α) → α → α
  | [] => id
  | f :: fs => compAll fs ∘ f

section Circuits

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- An LC circuit of `ℓ` layers: layer `i` has gates `gate i α` acting in regions `region i α`. -/
structure LCCircuit (V : Type) (d : ℕ) (ℓ : ℕ) where
  /-- number of gates in layer `i` -/
  m : Fin ℓ → ℕ
  /-- region of gate `α` of layer `i` -/
  region : (i : Fin ℓ) → Fin (m i) → Finset V
  /-- the local channel gate `C_{i,α}` -/
  gate : (i : Fin ℓ) → Fin (m i) → SupOp (Cfg V d) (Cfg V d)

namespace LCCircuit

variable {ℓ : ℕ}

/-- The layer `C_i = ⊗_α C_{i,α}` (gates in a layer have disjoint supports). -/
def layer (C : LCCircuit V d ℓ) (i : Fin ℓ) : SupOp (Cfg V d) (Cfg V d) :=
  compAll (List.ofFn (C.gate i))

/-- The circuit `C = C_ℓ ∘ … ∘ C_1`. -/
def apply (C : LCCircuit V d ℓ) : SupOp (Cfg V d) (Cfg V d) :=
  compAll (List.ofFn C.layer)

/-- The first `i` layers, `C_i ∘ … ∘ C_1` (so `C.upTo i ρ` is the intermediate state). -/
def upTo (C : LCCircuit V d ℓ) (i : ℕ) : SupOp (Cfg V d) (Cfg V d) :=
  compAll ((List.ofFn C.layer).take i)

/-- Eq. (19): `C^N = N_{ℓ+1} ∘ C_ℓ ∘ N_ℓ ∘ … ∘ C_1 ∘ N_1`. -/
def noisy (C : LCCircuit V d ℓ) (N : Fin (ℓ + 1) → SupOp (Cfg V d) (Cfg V d)) :
    SupOp (Cfg V d) (Cfg V d) :=
  N (Fin.last ℓ) ∘ compAll (List.ofFn (fun i : Fin ℓ => C.layer i ∘ N i.castSucc))

/-- Appendix D: noise before each layer only, `C_ℓ ∘ N_ℓ ∘ … ∘ C_1 ∘ N_1`. -/
def noisyBefore (C : LCCircuit V d ℓ) (N : Fin ℓ → SupOp (Cfg V d) (Cfg V d)) :
    SupOp (Cfg V d) (Cfg V d) :=
  compAll (List.ofFn (fun i : Fin ℓ => C.layer i ∘ N i))

/-- `C` is an `(r, ℓ)` LC circuit on the site graph `G`: gates are channels supported in their
regions, regions have range `≤ r`, and the regions of a layer are pairwise disjoint. -/
def IsRange (G : SimpleGraph V) (r : ℕ) (C : LCCircuit V d ℓ) : Prop :=
  ∀ i α, IsChannel (C.gate i α) ∧ ChannelSuppIn (C.gate i α) (C.region i α) ∧
    DiamLE G (C.region i α) r ∧ ∀ β, α ≠ β → Disjoint (C.region i α) (C.region i β)

/-- The reversal circuit `C̃ = C̃_1 ∘ … ∘ C̃_ℓ` built from reversal gates `C̃_{i,α}` (the layer
reversing `C_i` is applied `(ℓ − i)`-th). -/
def reversal (C : LCCircuit V d ℓ) (rg : ∀ i, Fin (C.m i) → SupOp (Cfg V d) (Cfg V d))
    (rr : ∀ i, Fin (C.m i) → Finset V) : LCCircuit V d ℓ where
  m := fun j => C.m (Fin.rev j)
  region := fun j α => rr (Fin.rev j) α
  gate := fun j α => rg (Fin.rev j) α

/-- The left-hand side of Eq. (2): `Σ_{i,α} ‖C̃_{i,α} ∘ C_{i,α}(ρ^{(i−1)}) − ρ^{(i−1)}‖₁`. -/
noncomputable def revError (C : LCCircuit V d ℓ)
    (rg : ∀ i, Fin (C.m i) → SupOp (Cfg V d) (Cfg V d)) (ρ : Op V d) : ℝ :=
  ∑ i : Fin ℓ, ∑ α : Fin (C.m i), trDist (rg i α (C.gate i α (C.upTo i ρ))) (C.upTo i ρ)

/-- Corresponding gates act in a common region of range `r`. -/
def CoLocated (G : SimpleGraph V) (r : ℕ) (C : LCCircuit V d ℓ)
    (rr : ∀ i, Fin (C.m i) → Finset V) : Prop :=
  ∀ i α, DiamLE G (C.region i α ∪ rr i α) r

end LCCircuit

/-- A measurement-feedback circuit (Eq. (4)). -/
structure MFCircuit (V : Type) (d : ℕ) where
  /-- number of measurement layers -/
  ℓ₁ : ℕ
  /-- number of measurements in layer `i` -/
  mm : Fin ℓ₁ → ℕ
  /-- number of outcomes of measurement `α` of layer `i` -/
  k : (i : Fin ℓ₁) → Fin (mm i) → ℕ
  [hk : ∀ i α, NeZero (k i α)]
  /-- spectral projectors `Π^{O_{i,α}}_a` -/
  proj : (i : Fin ℓ₁) → (α : Fin (mm i)) → ZMod (k i α) → Op V d
  /-- region of the measured operator -/
  mregion : (i : Fin ℓ₁) → Fin (mm i) → Finset V
  /-- number of layers of the feedback circuit -/
  ℓ₂ : ℕ
  /-- the LC circuit `C^{(σ)}` conditioned on the outcomes `σ` -/
  feedback : ((i : Fin ℓ₁) → (α : Fin (mm i)) → ZMod (k i α)) → LCCircuit V d ℓ₂

attribute [instance] MFCircuit.hk

namespace MFCircuit

/-- Outcome lists `σ = (σ_{i,α})`. -/
abbrev Outcome (K : MFCircuit V d) : Type := (i : Fin K.ℓ₁) → (α : Fin (K.mm i)) → ZMod (K.k i α)

/-- The ordered product of projectors `Π^I_σ` (first layer applied first). -/
def projSeq (K : MFCircuit V d) (σ : K.Outcome) : Op V d :=
  ((List.ofFn (fun i : Fin K.ℓ₁ => (List.ofFn (fun α => K.proj i α (σ i α))).prod)).reverse).prod

/-- Eq. (4): `K(ρ) = Σ_σ C^{(σ)}(Π_σ ρ Π_σ†)`. -/
noncomputable def apply (K : MFCircuit V d) : SupOp (Cfg V d) (Cfg V d) :=
  fun ρ => ∑ σ : K.Outcome, (K.feedback σ).apply (K.projSeq σ * ρ * (K.projSeq σ)ᴴ)

/-- Eq. (20): `K^N(ρ) = Σ_{σ,μ} pr(μ) C^{(σ+μ);N}(Π_σ ρ Π_σ†)`. -/
noncomputable def noisy (K : MFCircuit V d) (pr : K.Outcome → ℝ)
    (N : Fin (K.ℓ₂ + 1) → SupOp (Cfg V d) (Cfg V d)) : SupOp (Cfg V d) (Cfg V d) :=
  fun ρ => ∑ σ : K.Outcome, ∑ μ : K.Outcome,
    (pr μ : ℂ) • (K.feedback (σ + μ)).noisy N (K.projSeq σ * ρ * (K.projSeq σ)ᴴ)

/-- The support of an outcome error: the measurements whose outcome it shifts. -/
noncomputable def errSupp (K : MFCircuit V d) (μ : K.Outcome) : Finset (Σ i, Fin (K.mm i)) := by
  classical exact Finset.univ.filter (fun p => μ p.1 p.2 ≠ 0)

/-- Well-formed `(r, ℓ₁ + ℓ₂)` measurement-feedback circuit: projective measurements of range
`≤ r`, disjoint within a layer, and feedback LC circuits of range `≤ r`. -/
def IsRange (G : SimpleGraph V) (r : ℕ) (K : MFCircuit V d) : Prop :=
  (∀ i α a, (K.proj i α a).IsHermitian ∧ K.proj i α a * K.proj i α a = K.proj i α a ∧
      OpSuppIn (K.proj i α a) (K.mregion i α)) ∧
  (∀ i α a b, a ≠ b → K.proj i α a * K.proj i α b = 0) ∧
  (∀ i α, ∑ a, K.proj i α a = 1) ∧
  (∀ i α, DiamLE G (K.mregion i α) r) ∧
  (∀ i α β, α ≠ β → Disjoint (K.mregion i α) (K.mregion i β)) ∧
  ∀ σ, (K.feedback σ).IsRange G r

/-- Eq. (5) with explicit error `ε`: the circuit is deterministic w.r.t. the set `S` and a
subsystem `A` of some identification `H ≅ A ⊗ B` (unitary `U`): every shot yields the same state
`ρ'_A` of `A`, `C^{(σ)}(Π_σ ρ Π_σ†) ≈_ε c_σ ρ'_A ⊗ ρ'_σ`, `Σ_σ c_σ = 1`. -/
def IsDeterministicUpTo (K : MFCircuit V d) (S : Set (Op V d)) (ε : ℝ) : Prop :=
  ∃ (a b : Type) (_ : Fintype a) (_ : Fintype b) (_ : DecidableEq a) (_ : DecidableEq b)
    (U : Matrix (a × b) (Cfg V d) ℂ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    ∀ ρ ∈ S, ∃ (ρA : Matrix a a ℂ) (c : K.Outcome → ℝ) (ρσ : K.Outcome → Matrix b b ℂ),
      IsState ρA ∧ (∀ σ, 0 ≤ c σ ∧ IsState (ρσ σ)) ∧ ∑ σ, c σ = 1 ∧
      ∀ σ, trDist ((K.feedback σ).apply (K.projSeq σ * ρ * (K.projSeq σ)ᴴ))
        ((c σ : ℂ) • (Uᴴ * Matrix.kroneckerMap (· * ·) ρA (ρσ σ) * U)) ≤ ε

/-- Normalized post-measurement states `Π_σ ρ Π_σ† / Tr(·)` for `ρ ∈ S`. -/
def postMeas (K : MFCircuit V d) (S : Set (Op V d)) (σ : K.Outcome) : Set (Op V d) :=
  {τ | ∃ ρ ∈ S, (K.projSeq σ * ρ * (K.projSeq σ)ᴴ).trace ≠ 0 ∧
    τ = ((K.projSeq σ * ρ * (K.projSeq σ)ᴴ).trace)⁻¹ • (K.projSeq σ * ρ * (K.projSeq σ)ᴴ)}

end MFCircuit

/-- A block `K^{(a)} ∘ C^{(a)}` of a QL circuit (Eq. (6)): an LC circuit `C^{(a)}` of `ℓ` layers
followed by a measurement-feedback circuit `K^{(a)}` (absent in a final pure-LC block). -/
structure Block (V : Type) (d : ℕ) : Type where
  /-- number of layers of `C^{(a)}` -/
  ℓ : ℕ
  /-- the LC circuit `C^{(a)}` -/
  C : LCCircuit V d ℓ
  /-- the measurement-feedback circuit `K^{(a)}`, if any -/
  K : Option (MFCircuit V d)

namespace Block

/-- Noise data of the measurement-feedback part. -/
def MFNoise : Option (MFCircuit V d) → Type
  | none => Unit
  | some K => (K.Outcome → ℝ) × (Fin (K.ℓ₂ + 1) → SupOp (Cfg V d) (Cfg V d))

/-- The noiseless measurement-feedback part. -/
noncomputable def mfApply : Option (MFCircuit V d) → SupOp (Cfg V d) (Cfg V d)
  | none => id
  | some K => K.apply

/-- The noisy measurement-feedback part (Eq. (20)). -/
noncomputable def mfNoisy : (o : Option (MFCircuit V d)) → MFNoise o → SupOp (Cfg V d) (Cfg V d)
  | none, _ => id
  | some K, N => K.noisy N.1 N.2

/-- The measurement-feedback noise lies in `(𝒩_τ, M_ζ)`. -/
def mfNoiseIn (𝒩τ : Set (SupOp (Cfg V d) (Cfg V d))) (ζ : ℝ) :
    (o : Option (MFCircuit V d)) → MFNoise o → Prop
  | none, _ => True
  | some K, N => (∀ i, N.2 i ∈ 𝒩τ) ∧ IsMeasNoise N.1 K.errSupp ζ

/-- The noiseless channel `K^{(a)} ∘ C^{(a)}`. -/
noncomputable def apply (B : Block V d) : SupOp (Cfg V d) (Cfg V d) := mfApply B.K ∘ B.C.apply

/-- Noise data: the `ℓ + 1` qudit-noise layers of `C^{(a)}` (Eq. (19); one layer if `ℓ = 0`)
and the noise of `K^{(a)}` (Eq. (20)). -/
def Noise (B : Block V d) : Type := (Fin (B.ℓ + 1) → SupOp (Cfg V d) (Cfg V d)) × MFNoise B.K

/-- The noisy realization `K^{(a);N} ∘ C^{(a);N}`. -/
noncomputable def noisy (B : Block V d) (N : B.Noise) : SupOp (Cfg V d) (Cfg V d) :=
  mfNoisy B.K N.2 ∘ B.C.noisy N.1

/-- The noise data lies in `(𝒩_τ, M_ζ)`. -/
def NoiseIn (𝒩τ : Set (SupOp (Cfg V d) (Cfg V d))) (ζ : ℝ) (B : Block V d) (N : B.Noise) :
    Prop :=
  (∀ i, N.1 i ∈ 𝒩τ) ∧ mfNoiseIn 𝒩τ ζ B.K N.2

/-- Number of layers of a block. -/
def depth (B : Block V d) : ℕ :=
  B.ℓ + match B.K with
    | none => 0
    | some K => K.ℓ₁ + K.ℓ₂

/-- All gates of the block have range `≤ r`. -/
def IsRange (G : SimpleGraph V) (r : ℕ) (B : Block V d) : Prop :=
  B.C.IsRange G r ∧ match B.K with
    | none => True
    | some K => K.IsRange G r

end Block

/-- A QL circuit (Eq. (6)): blocks applied in order. -/
structure QLCircuit (V : Type) (d : ℕ) where
  /-- number of blocks -/
  b : ℕ
  /-- the blocks, block `0` first -/
  blk : Fin b → Block V d

namespace QLCircuit

/-- The noiseless channel. -/
noncomputable def apply (Λ : QLCircuit V d) : SupOp (Cfg V d) (Cfg V d) :=
  compAll (List.ofFn (fun a => (Λ.blk a).apply))

/-- The first `a` blocks. -/
noncomputable def prefixApply (Λ : QLCircuit V d) (a : ℕ) : SupOp (Cfg V d) (Cfg V d) :=
  compAll ((List.ofFn (fun a => (Λ.blk a).apply)).take a)

/-- Noise data of a noisy realization. -/
def Noise (Λ : QLCircuit V d) : Type := (a : Fin Λ.b) → (Λ.blk a).Noise

/-- Eq. (18): the noisy realization `Λ^N`. -/
noncomputable def noisy (Λ : QLCircuit V d) (N : Λ.Noise) : SupOp (Cfg V d) (Cfg V d) :=
  compAll (List.ofFn (fun a => (Λ.blk a).noisy (N a)))

/-- `Λ^N ∈ Λ^{(𝒩_τ, M_ζ)}`. -/
def NoiseIn (Λ : QLCircuit V d) (𝒩τ : Set (SupOp (Cfg V d) (Cfg V d))) (ζ : ℝ)
    (N : Λ.Noise) : Prop :=
  ∀ a, (Λ.blk a).NoiseIn 𝒩τ ζ (N a)

/-- Total number of layers. -/
def depth (Λ : QLCircuit V d) : ℕ := ∑ a, (Λ.blk a).depth

/-- `Λ₂ ∘ Λ₁` (blocks of `Λ₁` first). -/
def comp (Λ₂ Λ₁ : QLCircuit V d) : QLCircuit V d where
  b := Λ₁.b + Λ₂.b
  blk := Fin.append Λ₁.blk Λ₂.blk

/-- An LC circuit as a one-block QL circuit (no measurement-feedback part). -/
def ofLC {ℓ : ℕ} (C : LCCircuit V d ℓ) : QLCircuit V d := ⟨1, fun _ => ⟨ℓ, C, none⟩⟩

/-- The empty LC circuit. -/
def emptyLC : LCCircuit V d 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- A measurement-feedback circuit as a one-block QL circuit `K ∘ C` with `C` empty (Eq. (6));
its noisy realization carries the noise layer `N_1` of the empty `C` (Eq. (19) with `ℓ = 0`)
before the measurements. -/
def ofMF (K : MFCircuit V d) : QLCircuit V d := ⟨1, fun _ => ⟨0, emptyLC, some K⟩⟩

end QLCircuit

end Circuits

section Families

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]

/-- Eq. (2) for a family, with given reversal gates: corresponding gates are co-located within
range `r`, and `Σ_{i,α} ‖C̃_{i,α} ∘ C_{i,α}(ρ^{(i−1)}) − ρ^{(i−1)}‖₁ = 1/Ω(poly(n))` uniformly over
`ρ ∈ Σ`. -/
def IsLocRevWith (G : ∀ k, SimpleGraph (V k)) (ℓ : ℕ → ℕ) (C : ∀ k, LCCircuit (V k) d (ℓ k))
    (rg : ∀ k i, Fin ((C k).m i) → SupOp (Cfg (V k) d) (Cfg (V k) d))
    (rr : ∀ k i, Fin ((C k).m i) → Finset (V k)) (r : ℕ → ℕ) (Sig : ∀ k, Set (Op (V k) d)) :
    Prop :=
  (∀ k, (C k).CoLocated (G k) (r k) (rr k)) ∧
  UnifSmall (famSize V) Sig (fun k ρ => (C k).revError (rg k) ρ)

/-- One system's piece of local reversibility, with explicit error `ε`: some reversal of range
`r'` exists, with `r'ℓ ≤ B(rℓ + 1)`, co-located within range `max r r'`, and the left side of
Eq. (2) is at most `ε` on `S`. -/
def LCCircuit.IsLocRevUpTo {W : Type} [Fintype W] [DecidableEq W] {ℓ : ℕ}
    (G : SimpleGraph W) (r : ℕ) (B ε : ℝ) (C : LCCircuit W d ℓ) (S : Set (Op W d)) : Prop :=
  ∃ (r' : ℕ) (rg : ∀ i, Fin (C.m i) → SupOp (Cfg W d) (Cfg W d))
    (rr : ∀ i, Fin (C.m i) → Finset W),
    (C.reversal rg rr).IsRange G r' ∧ ((r' * ℓ : ℕ) : ℝ) ≤ B * ((r * ℓ : ℕ) + 1) ∧
    C.CoLocated G (max r r') rr ∧ ∀ ρ ∈ S, C.revError rg ρ ≤ ε

/-- A family of LC circuits is locally reversible w.r.t. `Σ` (Eq. (2)), with reversal circuits
of range `r'` with `r'ℓ = O(rℓ)`. -/
def IsLocRev (G : ∀ k, SimpleGraph (V k)) (ℓ : ℕ → ℕ) (C : ∀ k, LCCircuit (V k) d (ℓ k))
    (r : ℕ → ℕ) (Sig : ∀ k, Set (Op (V k) d)) : Prop :=
  ∃ B Cc c : ℝ, 0 < Cc ∧ 0 < c ∧ ∀ k,
    (C k).IsLocRevUpTo (G k) (r k) B (Cc * ((famSize V k : ℝ) + 1) ^ (-c)) (Sig k)

/-- `Λ` is an `(r, ℓ)` QL circuit family on the site graphs `G`, applied to `Σ`: all gates have
range `≤ r`, there are `ℓ` layers, each LC block is locally reversible w.r.t. the states it is
applied to, and each measurement-feedback block is deterministic w.r.t. the states it is applied
to with feedback circuits locally reversible w.r.t. the post-measurement states (Eqs. (2), (5)),
all with uniform constants. -/
def IsQLCircuit (G : ∀ k, SimpleGraph (V k)) (Λ : ∀ k, QLCircuit (V k) d) (r ℓ : ℕ → ℕ)
    (Sig : ∀ k, Set (Op (V k) d)) : Prop :=
  (∀ k, (Λ k).depth = ℓ k) ∧ (∀ k a, ((Λ k).blk a).IsRange (G k) (r k)) ∧
  ∃ B Cc c : ℝ, 0 < Cc ∧ 0 < c ∧ ∀ k (a : Fin (Λ k).b),
    let ε := Cc * ((famSize V k : ℝ) + 1) ^ (-c)
    let S := (Λ k).prefixApply a '' Sig k
    ((Λ k).blk a).C.IsLocRevUpTo (G k) (r k) B ε S ∧
    match ((Λ k).blk a).K with
    | none => True
    | some K =>
        let S' := ((Λ k).blk a).C.apply '' S
        K.IsDeterministicUpTo S' ε ∧
          ∀ σ, (K.feedback σ).IsLocRevUpTo (G k) (r k) B ε (K.postMeas S' σ)

end Families

end FTQLPhases


