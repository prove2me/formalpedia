-- Prove2me | Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot
-- name    : FTQLPhases_SingleShot
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:02.422675+00:00
-- url     : https://prove2.me/theorems/c2cbb7b3-a9b8-54bd-9b84-f1853b0abca0
-- title:
--   Self-correcting qudit codes: excitation graph $\Gamma$, qudit graph $\Theta$, properties of Section VI B / Appendix F 1, the circuit $\Lambda_{EC}$, CSS codes and logical states
-- statement:
--   For a stabilizer code family on a lattice, single-shot data are the measured generators, chosen corrections $R_\sigma$, an excitation graph $\Gamma$ on the measured generators and a syndrome correction $\hat\mu$. $\Theta$ joins qudits $q_1\ne q_2$ when some edge $\{S_1,S_2\}$ of $\Gamma$ has $q_1,q_2\in\operatorname{supp}S_1\cup\operatorname{supp}S_2$.
--
--   The properties (Section VI B, Appendix F 1): $(v_q,v_s)$ geometrically local generators with $v_q,v_s=O(1)$; $d_V=\Omega(n^a)$; every vertex of $\Gamma$ in an edge, edges between generators $O(1)$ apart; $\partial R^\dagger_\sigma=\sigma$ and $R_{-\sigma}=R^\dagger_\sigma$; (1) maximal connected components of valid syndromes are valid; (2) $R_\sigma=\prod_cR_{\sigma_c}$; (3) $R_{\partial P}P\in S$ when $P$ has connected support on $\Theta$ of weight $\le bn^s$; (4) $R_{\sigma+\kappa}R^\dagger_\sigma R^\dagger_\kappa\in S$ when every component of $\operatorname{supp}\sigma\cup\operatorname{supp}\kappa$ has $\le cn^t$ elements; $\hat\mu(s)$ completes $s$ to a valid syndrome with minimum weight and depends only on $s$ modulo valid syndromes. $\Lambda_{EC}$ measures each measured generator once and applies $R_{s+\hat\mu(s)}$ for the observed syndrome $s$ (Eq. (F10)).
--
--   CSS codes have X-type generators $\bigotimes X^{a_i}$ and Z-type generators $\bigotimes Z^{b_j}$; $|\bar0\rangle^{\otimes k}\propto\Pi^X_0|0\rangle^{\otimes n}$ and $|\bar+\rangle^{\otimes k}\propto\Pi^Z_0|+\rangle^{\otimes n}$ (Eq. (F41)); full corrections $R_\sigma=R^X_{\sigma_Z}R^Z_{\sigma_X}$.
--
--   **Formalization Note** "Support on a single connected component of $\Theta$" in property 3 is read as connected support. Constants are uniform over the family. For Theorem 4 only errors of one Pauli type are allowed in properties 3 and in the corrections.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section VI A-B, p. 18; Appendix F 1, pp. 37-39, Eq. (F10); Appendix F 4, pp. 42-43, Eq. (F41)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

/-!
# Self-correcting qudit codes: excitation graph, single-shot properties, the circuit `Λ_EC`, CSS
codes

Coane, Gu, Kubica, arXiv:2609.39879v1, Section VI A-B (p. 18), Appendix F 1 (pp. 37-39),
Eq. (F10), Appendix F 3-4 (pp. 41-44).

**Formalization Note.**
* `SSData` records, for a stabilizer code family, the measured generators `S_{sel i}`, the chosen
  corrections `R_σ` (vectors `corr σ`), the excitation graph `Γ` on the measured generators and
  the syndrome correction `μ̂` (`mhat`). For Theorem 3 all generators are measured
  (`sel = id`); for Theorem 4 the X-type (or Z-type) generators of a CSS code are measured and
  only Z-type (or X-type) Pauli errors are considered (`allowed`).
* `IsSingleShot`: the properties of Section VI B and Appendix F 1, with constants uniform over the
  family: the code is a stabilizer code whose measured generators are `(v_q, v_s)`
  geometrically local on the lattice (Definition 12), with distance `d_V ≥ c n^a`; every vertex of
  `Γ` lies in an edge, and edges join generators supported within lattice distance `R₀`;
  corrections satisfy `∂R†_σ = σ` and `R_{−σ} = R_σ†` (up to phase) for valid `σ` and are of the
  allowed type; properties 1-4 of Appendix F 1; `μ̂(s)` completes `s` to a valid syndrome with
  minimum weight and depends only on `s` modulo valid syndromes (p. 36: independent of `σ`).
  Property 3 reads "support on a single connected component of `Θ`" as "connected support".
* `Θ` (p. 37): qudits `q₁ ≠ q₂` are adjacent iff some edge `{S₁, S₂}` of `Γ` has
  `q₁, q₂ ∈ supp S₁ ∪ supp S₂`.
* `IsECCircuit`: a measurement-feedback circuit that measures every measured generator exactly once
  (projectors `Π^{S_i}_a`, outcomes in `ZMod d`) and, on observed syndrome `s`, applies
  `R_{s + μ̂(s)}` by one layer of single-qudit gates (Eq. (F10)).
-/

open Matrix

namespace FTQLPhases

/-- Single-shot data for a stabilizer code. -/
structure SSData (V : Type) (d : ℕ) (Cd : StabCode V d) where
  /-- number of measured generators -/
  m' : ℕ
  /-- the measured generators `S_{sel i}` -/
  sel : Fin m' → Fin Cd.m
  /-- correction vectors `R_σ` -/
  corr : Syn m' d → PauliVec V d
  /-- excitation graph on the measured generators -/
  Γ : SimpleGraph (Fin m')
  /-- syndrome correction `μ̂` -/
  mhat : Syn m' d → Syn m' d

namespace SSData

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] {Cd : StabCode V d}

/-- Support of a syndrome on `Γ` (Eq. (F1)). -/
def synSupp (S : SSData V d Cd) (σ : Syn S.m' d) : Finset (Fin S.m') :=
  Finset.univ.filter (fun i => σ i ≠ 0)

/-- The restriction `σ_c` of `σ` to a set `C` of generators (Eq. (F2)). -/
def restrictSyn (S : SSData V d Cd) (σ : Syn S.m' d) (C : Finset (Fin S.m')) : Syn S.m' d :=
  fun i => if i ∈ C then σ i else 0

/-- The qudit graph `Θ` induced by `Γ` (p. 37). -/
def Θ (S : SSData V d Cd) : SimpleGraph V :=
  SimpleGraph.fromRel fun q₁ q₂ => ∃ s₁ s₂, S.Γ.Adj s₁ s₂ ∧
    q₁ ∈ pvSupp (Cd.gen (S.sel s₁)) ∪ pvSupp (Cd.gen (S.sel s₂)) ∧
    q₂ ∈ pvSupp (Cd.gen (S.sel s₁)) ∪ pvSupp (Cd.gen (S.sel s₂))

end SSData

section Families

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]

open Classical in
/-- The properties of Section VI B and Appendix F 1 for a code family `Cd` with single-shot data
`S` on the lattice `G`, for Pauli errors of the allowed type. -/
noncomputable def IsSingleShot (G : ∀ k, SimpleGraph (V k)) (Cd : ∀ k, StabCode (V k) d)
    (S : ∀ k, SSData (V k) d (Cd k)) (allowed : ∀ k, PauliVec (V k) d → Prop) : Prop :=
  (∀ k, (Cd k).IsStabilizer) ∧
  -- geometric locality of the measured generators, `v_q, v_s = O(1)` (Definition 12)
  (∃ vq vs : ℝ, ∀ k, IsGeomLocal (G k) (fun i => (Cd k).genOp ((S k).sel i)) vq vs) ∧
  -- distance `d_V = Ω(n^a)` (Section VI B, condition (3))
  (∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ k,
      (((c * (famSize V k : ℝ) ^ a : ℝ)) : EReal) ≤ (((Cd k).distance : ℕ∞) : EReal)) ∧
  -- the excitation graph
  (∀ k (s : Fin (S k).m'), ∃ s', (S k).Γ.Adj s s') ∧
  (∃ R₀ : ℕ, ∀ k s s', (S k).Γ.Adj s s' → ∃ q ∈ pvSupp ((Cd k).gen ((S k).sel s)),
      ∃ q' ∈ pvSupp ((Cd k).gen ((S k).sel s')), (G k).edist q q' ≤ (R₀ : ℕ∞)) ∧
  -- corrections: `∂R†_σ = σ`, `R_{−σ} = R_σ†` (up to phase), of the allowed type
  (∀ k σ, (Cd k).IsValidSyn (S k).sel σ →
      (Cd k).synd (S k).sel ((S k).corr σ) = -σ ∧ (S k).corr (-σ) = -(S k).corr σ ∧
      allowed k ((S k).corr σ)) ∧
  -- property 1
  (∀ k σ C, (Cd k).IsValidSyn (S k).sel σ → IsMaxConnComp (S k).Γ ((S k).synSupp σ) C →
      (Cd k).IsValidSyn (S k).sel ((S k).restrictSyn σ C)) ∧
  -- property 2
  (∀ k σ, (Cd k).IsValidSyn (S k).sel σ →
      (S k).corr σ = ∑ C ∈ ((S k).synSupp σ).powerset.filter
        (fun C => IsMaxConnComp (S k).Γ ((S k).synSupp σ) C),
        (S k).corr ((S k).restrictSyn σ C)) ∧
  -- property 3
  (∃ b s : ℝ, 0 < b ∧ 0 < s ∧ ∀ k (w : PauliVec (V k) d), allowed k w →
      IsConnSet (S k).Θ (pvSupp w) → ((pvSupp w).card : ℝ) ≤ b * (famSize V k : ℝ) ^ s →
      (S k).corr ((Cd k).synd (S k).sel w) + w ∈ (Cd k).stabSpan) ∧
  -- property 4
  (∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ k σ κ, (Cd k).IsValidSyn (S k).sel σ →
      (Cd k).IsValidSyn (S k).sel κ →
      (∀ C, IsMaxConnComp (S k).Γ ((S k).synSupp σ ∪ (S k).synSupp κ) C →
        (C.card : ℝ) ≤ c * (famSize V k : ℝ) ^ t) →
      (S k).corr (σ + κ) - (S k).corr σ - (S k).corr κ ∈ (Cd k).stabSpan) ∧
  -- the minimum-weight syndrome correction `μ̂`
  (∀ k s, (Cd k).IsValidSyn (S k).sel (s + (S k).mhat s)) ∧
  (∀ k s t, (Cd k).IsValidSyn (S k).sel (s + t) →
      ((S k).synSupp ((S k).mhat s)).card ≤ ((S k).synSupp t).card) ∧
  (∀ k s s', (Cd k).IsValidSyn (S k).sel (s - s') → (S k).mhat s = (S k).mhat s')

/-- `K` implements `Λ_EC` (Eq. (F10)): it measures every measured generator exactly once (with
`d` outcomes and projectors `Π^{S_i}_a`), and on observed outcomes with syndrome `s` applies
`R_{s + μ̂(s)}` by one layer of single-qudit gates. -/
def IsECCircuit {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) {Cd : StabCode W d}
    (S : SSData W d Cd) (K : MFCircuit W d) : Prop :=
  ∃ g : (i : Fin K.ℓ₁) → Fin (K.mm i) → Fin S.m',
    Function.Bijective (fun p : (Σ i, Fin (K.mm i)) => g p.1 p.2) ∧
    (∀ i α, K.k i α = d) ∧
    (∀ i α (a : ZMod (K.k i α)), K.proj i α a = Cd.genProj (S.sel (g i α)) (a.val : ZMod d)) ∧
    K.ℓ₂ = 1 ∧
    ∀ o : K.Outcome,
      let s : Syn S.m' d := fun j => ∑ p : (Σ i, Fin (K.mm i)),
        if g p.1 p.2 = j then ((o p.1 p.2).val : ZMod d) else 0
      (K.feedback o).IsRange G 0 ∧
      ∀ ρ, (K.feedback o).apply ρ =
        pauliOp (S.corr (s + S.mhat s)) * ρ * (pauliOp (S.corr (s + S.mhat s)))ᴴ

end Families

section CSS

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- A CSS code with X-type generators `⊗_q X^{a_i(q)}` and Z-type generators `⊗_q Z^{b_j(q)}`
(no phases, p. 42), as a stabilizer code with the X-type generators first. -/
def cssCode {mx mz : ℕ} (ax : Fin mx → V → ZMod d) (bz : Fin mz → V → ZMod d) :
    StabCode V d where
  m := mx + mz
  phase := fun _ => 0
  gen := Fin.append (fun i => xVec (ax i)) (fun j => zVec (bz j))

/-- The computational product state `|0⟩⟨0|^{⊗n}`. -/
def zeroState : Op V d := Matrix.of fun x y => if x = 0 ∧ y = 0 then 1 else 0

/-- The product state `|+⟩⟨+|^{⊗n}` (all entries `d^{-n}`). -/
noncomputable def plusState : Op V d := Matrix.of fun _ _ => ((d : ℂ) ^ Fintype.card V)⁻¹

/-- The normalized projection `P ρ P / Tr(P ρ P)`. -/
noncomputable def projNormalize (P ρ : Op V d) : Op V d :=
  ((P * ρ * P).trace)⁻¹ • (P * ρ * P)

/-- The logical state `|0̄⟩⟨0̄|^{⊗k}` of a CSS code (Eq. (F41)): `|0̄⟩^{⊗k} ∝ Π^X_0 |0⟩^{⊗n}`. -/
noncomputable def logicalZero {mx mz : ℕ} (ax : Fin mx → V → ZMod d) (bz : Fin mz → V → ZMod d) :
    Op V d :=
  projNormalize ((cssCode ax bz).synProj (Fin.castAdd mz) 0) zeroState

/-- The logical state `|+̄⟩⟨+̄|^{⊗k}` of a CSS code: `|+̄⟩^{⊗k} ∝ Π^Z_0 |+⟩^{⊗n}`. -/
noncomputable def logicalPlus {mx mz : ℕ} (ax : Fin mx → V → ZMod d) (bz : Fin mz → V → ZMod d) :
    Op V d :=
  projNormalize ((cssCode ax bz).synProj (Fin.natAdd mx) 0) plusState

/-- The full corrections `R_σ = R^X_{σ_Z} R^Z_{σ_X}` of a CSS code (up to phase), from Z-type
corrections of X-syndromes and X-type corrections of Z-syndromes. -/
def cssCorr {mx mz : ℕ} (corrZ : Syn mx d → PauliVec V d) (corrX : Syn mz d → PauliVec V d)
    (σ : Syn (mx + mz) d) : PauliVec V d :=
  corrZ (fun i => σ (Fin.castAdd mz i)) + corrX (fun j => σ (Fin.natAdd mx j))

end CSS

end FTQLPhases


