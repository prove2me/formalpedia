-- Prove2me | Definitions.hex_53.hex_0e.Def_FTQLPhases_NoGo
-- name    : FTQLPhases_NoGo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:06.334869+00:00
-- url     : https://prove2.me/theorems/530e1224-145c-52b7-bbee-7207020c6d2c
-- title:
--   The data and properties of Section VII A: Hamiltonian (63), measured operators, corrections (64)-(66), terminal syndromes
-- statement:
--   For each system: unitaries $S_0,T_0$ of $H=-J_S\sum_{S\in S_0}(S+S^\dagger)-J_T\sum_{T\in T_0}(T+T^\dagger)$ with (a) $[S,T]=0$, (b) $\Pi^{T_0}_{+1}=\prod_i\Pi^{T_i}_{+1}\ne0$, (c) $[S_i,S_j]\Pi^{T_0}_{+1}=0$; a multiset $S_{\mathrm{meas}}$ with $\langle S_{\mathrm{meas}}\rangle=\langle S_0\rangle$, each $S_j$ with $d_j$ distinct eigenvalues $e^{2\pi ia/d_j}$; corrections $R_\sigma$ with Eqs. (64)-(65); logical unitaries $L_S$ commuting with $S_0,T_0$. $V$ is the common $+1$ eigenspace of $S_0,T_0$, $\Sigma_V$ its mixed states, $\Gamma$ joins qudits acted on by a common $S\in S_0$. Property 1: $S_0$ is $(v_q,v_s)$ and $S_{\mathrm{meas}}$ $(w_q,w_s)$ geometrically local. Property 2: terminal syndromes $\sigma^\star$ with $|\sigma^\star|=O(w_qw_s)$ and $\nu>0$ such that any $K$ with $\Pi^S_{\sigma^\star}K\rho K^\dagger\Pi^S_{\sigma^\star}\ne0$ for some $\rho\in\Sigma_V$ has a connected component on $\Gamma$ of weight $\Omega(n^\nu)$. Property 3: valid observed syndromes $\omega$ are corrected by $R_\omega$. Eq. (66): $\Lambda=\{R_\sigma\Pi^S_\sigma\}_\sigma$ with $R_\sigma\Pi^S_\sigma\rho_1\Pi^S_\sigma R^\dagger_\sigma=c_\sigma\rho_2$, $\sum c_\sigma=1$, $\Pi^{T_0}_{+1}\rho_1\Pi^{T_0}_{+1}=\rho_1$, $\rho_2\in\Sigma_V$.
--
--   **Formalization Note** $\Pi^{S_j}_a=d_j^{-1}\sum_{t<d_j}e^{-2\pi iat/d_j}S_j^t$; a syndrome is valid iff $\Pi^S_\sigma\ne0$ (as in Section VI A); terminal syndromes are required valid (otherwise property 2 is vacuous); $O(\log\log n)$ is read as $\le C\log\log(n+3)$.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section VII A, pp. 20-21, Eqs. (63)-(66); Definition 12, p. 20

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits

/-!
# Non-robust measurement-feedback circuits: the data and properties of Section VII A

Coane, Gu, Kubica, arXiv:2609.39879v1, Section VII A (pp. 20-21), Eqs. (63)-(66), Definition 12.

**Formalization Note.**
* `NoGoData` holds, for one system: the unitaries `S₀`, `T₀` of the Hamiltonian (63) together with
  the projectors `Π^{T_i}_{+1}` onto the `+1` eigenspaces of the `T_i`; the measured multiset
  `S_meas` (a family with repetitions) with the numbers `d_j` of distinct eigenvalues
  `s_j(a) = e^{2πia/d_j}`; the correction unitaries `R_σ` of `B_S` for all syndrome lists `σ`; a
  family `L_S` of logical unitaries.
* `Π^{S_j}_a = d_j^{-1} Σ_{t<d_j} s_j(a)^{−t} S_j^t` (the spectral projector, as `S_j^{d_j} = 1`);
  `Π^S_σ = Π_j Π^{S_j}_{σ_j}`; `σ` is valid iff `Π^S_σ ≠ 0` (as in Section VI A);
  `Π^{T₀}_{+1} = Π_i Π^{T_i}_{+1}` in index order.
* `V` is the common `+1` eigenspace of `S₀` and `T₀` (the ground space of (63)); `Σ_V` the convex
  hull of its pure states (Eq. (27)). `Γ` links two qudits when some `S ∈ S₀` acts on both.
* `IsNoGoFamily` collects properties (a)-(c), Eqs. (64)-(65), properties 1-3 and Eq. (66) for a
  family, with `v_q, v_s = O(1)` and `w_q, w_s = O(log log n)` (read as `≤ C log log(n + 3)`), and
  with terminal syndromes (property 2) required to be valid.
-/

open Matrix

namespace FTQLPhases

/-- The data of Section VII A for one system. -/
structure NoGoData (W : Type) [Fintype W] [DecidableEq W] (d : ℕ) [NeZero d] where
  /-- number of terms `S ∈ S₀` -/
  pS : ℕ
  /-- the unitaries `S₀` -/
  S0 : Fin pS → Matrix.unitaryGroup (Cfg W d) ℂ
  /-- number of terms `T ∈ T₀` -/
  pT : ℕ
  /-- the unitaries `T₀` -/
  T0 : Fin pT → Matrix.unitaryGroup (Cfg W d) ℂ
  /-- the projectors `Π^{T_i}_{+1}` -/
  PT : Fin pT → Op W d
  /-- size of the multiset `S_meas` -/
  p : ℕ
  /-- the measured unitaries `S_meas` -/
  Smeas : Fin p → Matrix.unitaryGroup (Cfg W d) ℂ
  /-- number `d_j` of distinct eigenvalues of `S_j ∈ S_meas` -/
  dj : Fin p → ℕ
  [hdj : ∀ j, NeZero (dj j)]
  /-- the corrections `R_σ`, `R†_σ ∈ B_S` -/
  corr : ((j : Fin p) → ZMod (dj j)) → Matrix.unitaryGroup (Cfg W d) ℂ
  /-- number of logical unitaries -/
  pL : ℕ
  /-- the logical unitaries `L_S` -/
  logicals : Fin pL → Matrix.unitaryGroup (Cfg W d) ℂ

attribute [instance] NoGoData.hdj

namespace NoGoData

variable {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] (X : NoGoData W d)

/-- Syndrome lists for `S_meas`. -/
abbrev SynM : Type := (j : Fin X.p) → ZMod (X.dj j)

/-- The eigenvalue `s_j(a) = e^{2πia/d_j}`. -/
noncomputable def eig (j : Fin X.p) (a : ZMod (X.dj j)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (X.dj j : ℂ))

/-- `Π^{S_j}_a`. -/
noncomputable def measProj (j : Fin X.p) (a : ZMod (X.dj j)) : Op W d :=
  ((X.dj j : ℂ)⁻¹) • ∑ t : Fin (X.dj j), (X.eig j a)⁻¹ ^ (t : ℕ) • ((X.Smeas j : Op W d) ^ (t : ℕ))

/-- `Π^S_σ`. -/
noncomputable def synProj (σ : X.SynM) : Op W d := (List.ofFn (fun j => X.measProj j (σ j))).prod

/-- `σ` is a valid syndrome. -/
def IsValid (σ : X.SynM) : Prop := X.synProj σ ≠ 0

/-- `Π^{T₀}_{+1}`. -/
def PiT : Op W d := (List.ofFn X.PT).prod

/-- The ground space `V`: common `+1` eigenspace of `S₀` and `T₀`. -/
def groundSpace : Set (Cfg W d → ℂ) :=
  {ψ | (∀ i, (X.S0 i : Op W d) *ᵥ ψ = ψ) ∧ ∀ i, (X.T0 i : Op W d) *ᵥ ψ = ψ}

/-- `Σ_V`. -/
def groundStates : Set (Op W d) :=
  convexHull ℝ {ρ | ∃ ψ ∈ X.groundSpace, ∑ x, Complex.normSq (ψ x) = 1 ∧ ρ = vecMulVec ψ (star ψ)}

/-- The graph `Γ` on qudits: an edge when some `S ∈ S₀` acts nontrivially on both. -/
noncomputable def Γ : SimpleGraph W :=
  SimpleGraph.fromRel fun q q' => ∃ i, q ∈ opSupp (X.S0 i : Op W d) ∧ q' ∈ opSupp (X.S0 i : Op W d)

/-- Weight `|σ|` of a syndrome list. -/
noncomputable def synWeight (σ : X.SynM) : ℕ := by
  classical exact (Finset.univ.filter (fun j => σ j ≠ 0)).card

/-- `P` is the projector onto the `+1` eigenspace of `T`. -/
def IsFixProj (T P : Op W d) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ ∀ v, P *ᵥ v = v ↔ T *ᵥ v = v

/-- Properties (a)-(c) and Eqs. (64)-(65) for one system. -/
def IsAlgebraic : Prop :=
  (∀ i j, (X.S0 i : Op W d) * X.T0 j = X.T0 j * X.S0 i) ∧
  (∀ i, IsFixProj (X.T0 i : Op W d) (X.PT i)) ∧
  X.PiT ≠ 0 ∧
  (∀ i j, ((X.S0 i : Op W d) * X.S0 j - X.S0 j * X.S0 i) * X.PiT = 0) ∧
  Subgroup.closure (Set.range X.Smeas) = Subgroup.closure (Set.range X.S0) ∧
  (∀ j, (X.Smeas j : Op W d) ^ (X.dj j) = 1 ∧
      ∀ a, ∃ v : Cfg W d → ℂ, v ≠ 0 ∧ (X.Smeas j : Op W d) *ᵥ v = X.eig j a • v) ∧
  (∀ l, (∀ i, (X.logicals l : Op W d) * X.S0 i = X.S0 i * X.logicals l) ∧
      ∀ i, (X.logicals l : Op W d) * X.T0 i = X.T0 i * X.logicals l) ∧
  -- Eq. (64)
  (∀ σ, X.IsValid σ → ∀ j, (X.Smeas j : Op W d) * (X.corr σ : Op W d)ᴴ * X.PiT =
      X.eig j (σ j) • ((X.corr σ : Op W d)ᴴ * X.Smeas j * X.PiT)) ∧
  -- Eq. (65)
  (∀ σ κ, X.IsValid σ → X.IsValid κ →
      (X.corr σ : Op W d)ᴴ * X.synProj κ * X.PiT = X.synProj (κ + σ) * (X.corr σ : Op W d)ᴴ * X.PiT ∧
      X.synProj σ * X.synProj κ * X.PiT = (if σ = κ then X.synProj σ * X.PiT else 0) ∧
      ∃ Lop ∈ Subgroup.closure (Set.range X.logicals), ∃ Sop ∈ Subgroup.closure (Set.range X.S0),
        (X.corr σ : Op W d) * X.corr κ * (X.corr (σ + κ) : Op W d)ᴴ * X.PiT =
          (Lop : Op W d) * Sop * X.PiT)

/-- The circuit `K` measures each `S_j ∈ S_meas` exactly once (with `d_j` outcomes and projectors
`Π^{S_j}_a`) and, whenever the observed syndrome `s` is valid, applies `R_s` (property 3,
Eq. (66)); its feedback gates are channels (for invalid observed syndromes nothing else is
assumed). -/
def IsNoGoCircuit (K : MFCircuit W d) : Prop :=
  ∃ g : (i : Fin K.ℓ₁) → Fin (K.mm i) → Fin X.p,
    Function.Bijective (fun q : (Σ i, Fin (K.mm i)) => g q.1 q.2) ∧
    (∀ i α, K.k i α = X.dj (g i α)) ∧
    (∀ i α a, K.proj i α a = X.measProj (g i α) ((a.val : ℕ) : ZMod (X.dj (g i α)))) ∧
    ∀ o : K.Outcome, (∀ i α, IsChannel ((K.feedback o).gate i α)) ∧
      let s : X.SynM := fun j => ∑ q : (Σ i, Fin (K.mm i)),
        if g q.1 q.2 = j then (((o q.1 q.2).val : ℕ) : ZMod (X.dj j)) else 0
      X.IsValid s → ∀ ρ, (K.feedback o).apply ρ = (X.corr s : Op W d) * ρ * (X.corr s : Op W d)ᴴ

end NoGoData


section Family

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]

/-- The hypotheses of Theorem 5 for a family: the data `X k` satisfy (a)-(c), (64)-(65);
property 1 with `v_q, v_s = O(1)` and `w_q, w_s = O(log log n)`; property 2 (valid terminal
syndromes `σ⋆` of weight `O(w_q w_s)`, every terminal operator having a connected component on `Γ`
of weight `≥ c n^ν`); the circuit `K k` measures `S_meas` and corrects valid observed syndromes
(property 3); and Eq. (66): `R_σ Π_σ ρ₁ Π_σ R_σ† = c_σ ρ₂`, `Σ_σ c_σ = 1`,
`Π^{T₀}_{+1} ρ₁ Π^{T₀}_{+1} = ρ₁`, `ρ₂ ∈ Σ_V`. -/
def IsNoGoFamily (G : ∀ k, SimpleGraph (V k)) (X : ∀ k, NoGoData (V k) d)
    (K : ∀ k, MFCircuit (V k) d) (ρ₁ ρ₂ : ∀ k, Op (V k) d) : Prop :=
  (∀ k, (X k).IsAlgebraic) ∧
  -- property 1
  (∃ (vq vs : ℝ) (wq ws : ℕ → ℝ) (C : ℝ),
      (∀ k, IsGeomLocal (G k) (fun i => ((X k).S0 i : Op (V k) d)) vq vs) ∧
      (∀ k, IsGeomLocal (G k) (fun j => ((X k).Smeas j : Op (V k) d)) (wq k) (ws k)) ∧
      (∀ k, wq k ≤ C * Real.log (Real.log ((famSize V k : ℝ) + 3)) ∧
        ws k ≤ C * Real.log (Real.log ((famSize V k : ℝ) + 3))) ∧
      -- property 2
      ∃ (σs : ∀ k, (X k).SynM) (Cσ c ν : ℝ), 0 < c ∧ 0 < ν ∧
        (∀ k, (X k).IsValid (σs k) ∧ ((X k).synWeight (σs k) : ℝ) ≤ Cσ * wq k * ws k) ∧
        ∀ k (Kt : Op (V k) d),
          (∃ ρ ∈ (X k).groundStates,
            (X k).synProj (σs k) * Kt * ρ * Ktᴴ * (X k).synProj (σs k) ≠ 0) →
          ∃ Cc, IsMaxConnComp (X k).Γ (opSupp Kt) Cc ∧ c * (famSize V k : ℝ) ^ ν ≤ (Cc.card : ℝ)) ∧
  -- property 3 and the form of the circuit
  (∀ k, (X k).IsNoGoCircuit (K k)) ∧
  -- Eq. (66)
  (∀ k, IsState (ρ₁ k) ∧ IsState (ρ₂ k) ∧ ρ₂ k ∈ (X k).groundStates ∧
      (X k).PiT * ρ₁ k * (X k).PiT = ρ₁ k ∧
      ∃ c : (X k).SynM → ℝ, (∀ σ, 0 ≤ c σ) ∧ ∑ σ, c σ = 1 ∧
        ∀ σ, ((X k).corr σ : Op (V k) d) * (X k).synProj σ * ρ₁ k * ((X k).synProj σ)ᴴ *
            ((X k).corr σ : Op (V k) d)ᴴ = (c σ : ℂ) • ρ₂ k)

end Family

end FTQLPhases


