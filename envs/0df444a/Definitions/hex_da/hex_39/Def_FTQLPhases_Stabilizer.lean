-- Prove2me | Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
-- name    : FTQLPhases_Stabilizer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:26.400521+00:00
-- url     : https://prove2.me/theorems/da39dcbf-113f-5578-9420-ebd6c233ae9b
-- title:
--   Qudit Pauli operators, stabilizer codes and code spaces $\Sigma_V$, syndromes, $F_R$, $\mathrm{fail}$, induced Pauli channels $\bar N$, excitation noise $N^{\mathrm{exc}}_{\tau,\epsilon}$
-- statement:
--   $X^aZ^b|j\rangle=\omega^{bj}|j+a\rangle$, $\omega=e^{2\pi i/d}$ ($ZX=\omega XZ$). A stabilizer code has generators $S_i=\omega^{c_i}P_{v_i}$ that commute, with no $\omega^aI$ ($a\ne0$) in the generated group (Eq. (28)); $V$ is the common $+1$ eigenspace and $\Sigma_V$ the convex hull of its pure states (Eq. (27)). The distance is the least weight of a Pauli operator commuting with all generators and not in the stabilizer group (up to phase). LDPC: generator weights $\le v_q$, qudit degrees $\le v_s$.
--
--   Syndromes: $(\partial P)_i$ with $S_iP=\omega^{(\partial P)_i}PS_i$ (Eq. (E1)); $\Pi^{S_i}_a$ is the projector onto the $\omega^a$-eigenspace of $S_i$ and $\sigma$ is valid iff $\Pi_\sigma\ne0$. With corrections $R_\sigma$: $F_R(\Phi)=1$ iff some Kraus operator of $\Phi$ has a nonzero coefficient on a Pauli $P=R^\dagger_{\partial P}S_PL_P$ with $L_P\ne I$ (Eq. (E14)); $\mathrm{fail}(N)=\sum_\alpha\mathrm{pr}(\alpha)F_R(\Phi_\alpha)$ (Eq. (E15)); $\bar\Phi(\cdot)=\sum_\sigma\mathrm{pr}_\Phi(\sigma)R^\dagger_\sigma(\cdot)R_\sigma$ with $\mathrm{pr}_\Phi(\sigma)=\sum_K\sum_{\partial P=\sigma}|c^K_P|^2$ (Eqs. (E17)-(E21)). $N^{\mathrm{exc}}_{\tau,\epsilon}$: channels with a decomposition of failure rate $\le\epsilon$ whose syndrome-support distribution (Eqs. (F11)-(F13)) is $\tau$-bounded (Eq. (F14)).
--
--   **Formalization Note** Pauli operators are taken up to phase (vectors $w:V\to\mathbb Z_d^2$); corrections have phase $1$; "$R_{\partial P}P\in S$" is membership of the vector in the span of the generator vectors. Syndromes may be taken w.r.t. a sub-family of measured generators.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section IV A, p. 10, Eqs. (27)-(28); Section VI A, p. 18; Appendix E, pp. 33-35, Eqs. (E1)-(E21); Appendix F 2, p. 39, Eqs. (F11)-(F14)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise

/-!
# Qudit Pauli operators, stabilizer codes, code spaces, syndromes, failure rates, excitation noise

Coane, Gu, Kubica, arXiv:2609.39879v1, Section IV A (p. 10), Eqs. (27)-(28), Section VI A
(p. 18), Appendix E (pp. 33-35), Eqs. (E1)-(E21), Appendix F 2 (p. 39), Eqs. (F11)-(F14).

**Formalization Note.**
* `X^a Z^b |j⟩ = ω^{bj} |j + a⟩`, `ω = e^{2πi/d}`, so `ZX = ωXZ`. A Pauli operator up to phase is a
  vector `w : V → ZMod d × ZMod d`, `P_w = ⊗_q X^{a_q} Z^{b_q}`; `supp w` = qudits with
  `w_q ≠ 0`. `P_v P_w = ω^{⟨v,w⟩} P_w P_v` with `⟨v,w⟩ = Σ_q (b_v a_w − a_v b_w)`.
* A stabilizer code is given by generators `S_i = ω^{c_i} P_{v_i}`, pairwise commuting, with no
  nontrivial scalar `ω^a I` (`a ≠ 0`) in the generated group (Eq. (28)). The code space `V` is the
  common `+1` eigenspace; `Σ_V` is the convex hull of its pure states (Eq. (27)). Up to phases the
  stabilizer group is the additive span of the `v_i`.
* Syndromes (Eq. (E1)) are taken w.r.t. a family of measured generators `S_{sel i}`:
  `(∂P)_i = ⟨v_{sel i}, w⟩`. `Π^{S_i}_a = d^{-1} Σ_t ω^{−at} S_i^t` is the projector onto the
  `ω^a`-eigenspace of `S_i`; a syndrome `σ` is valid iff `Π_σ = Π_i Π^{S_i}_{σ_i} ≠ 0` (p. 18).
* Corrections `R_σ` are Pauli operators (vectors `corr σ`, phase `1`); `R_σ P` is a stabilizer up
  to phase iff `corr(∂P) + w` lies in the span (the logical part `L_P` of `P = R†_{∂P} S_P L_P` is
  trivial). `F_R(Φ)` (Eq. (E14)) is `1` iff some Kraus operator of `Φ` has a nonzero Pauli
  coefficient on such a `P` with `L_P ≠ I`; `fail` is Eq. (E15). The Pauli coefficient of `K` on
  `P_w` is `Tr(P_w† K)/d^n`.
* `bar` (Eqs. (E17), (E18), (E21)): the induced Pauli channel `Φ̄(·) = Σ_σ pr_Φ(σ) R†_σ (·) R_σ` with
  `pr_Φ(σ) = Σ_K Σ_{P : ∂P = σ} |c^K_P|²`, for each term of the decomposition.
* Excitation noise `N^exc_{τ,ϵ}` (Eq. (F14)): channels with a decomposition whose failure rate is
  `≤ ϵ` and whose syndrome-support distribution (Eqs. (F11)-(F13)) is `τ`-bounded.
-/

open Matrix

namespace FTQLPhases

/-- `ω = e^{2πi/d}`. -/
noncomputable def omega (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- Pauli operators up to phase. -/
abbrev PauliVec (V : Type) (d : ℕ) : Type := V → ZMod d × ZMod d

/-- Syndrome vectors for `m` measured generators. -/
abbrev Syn (m d : ℕ) : Type := Fin m → ZMod d

section Pauli

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- The Pauli operator `P_w = ⊗_q X^{a_q} Z^{b_q}`, `X^a Z^b |j⟩ = ω^{bj}|j + a⟩`. -/
noncomputable def pauliOp (w : PauliVec V d) : Op V d :=
  Matrix.of fun x y => ∏ q, if x q = y q + (w q).1 then omega d ^ ((w q).2 * y q).val else 0

/-- Support of a Pauli operator. -/
def pvSupp (w : PauliVec V d) : Finset V := Finset.univ.filter (fun q => w q ≠ 0)

/-- The commutation phase exponent: `P_v P_w = ω^{symp v w} P_w P_v`. -/
def symp (v w : PauliVec V d) : ZMod d := ∑ q, ((v q).2 * (w q).1 - (v q).1 * (w q).2)

/-- X-type Pauli vector `⊗_q X^{a_q}`. -/
def xVec (a : V → ZMod d) : PauliVec V d := fun q => (a q, 0)

/-- Z-type Pauli vector `⊗_q Z^{b_q}`. -/
def zVec (b : V → ZMod d) : PauliVec V d := fun q => (0, b q)

/-- `w` is X-type. -/
def IsXType (w : PauliVec V d) : Prop := ∀ q, (w q).2 = 0

/-- `w` is Z-type. -/
def IsZType (w : PauliVec V d) : Prop := ∀ q, (w q).1 = 0

/-- Coefficient of `K` on the Pauli basis element `P_w`: `Tr(P_w† K)/d^n`. -/
noncomputable def pauliCoeff (K : Op V d) (w : PauliVec V d) : ℂ :=
  ((pauliOp w)ᴴ * K).trace / (d : ℂ) ^ Fintype.card V

end Pauli

/-- A qudit stabilizer code: generators `S_i = ω^{c_i} P_{v_i}`. -/
structure StabCode (V : Type) (d : ℕ) where
  /-- number of generators -/
  m : ℕ
  /-- phase exponents `c_i` -/
  phase : Fin m → ZMod d
  /-- Pauli vectors `v_i` -/
  gen : Fin m → PauliVec V d

namespace StabCode

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- The generator `S_i` as an operator. -/
noncomputable def genOp (Cd : StabCode V d) (i : Fin Cd.m) : Op V d :=
  omega d ^ (Cd.phase i).val • pauliOp (Cd.gen i)

/-- Eq. (28): the generators commute and the generated group contains no `ω^a I` with `a ≠ 0`. -/
def IsStabilizer (Cd : StabCode V d) : Prop :=
  (∀ i j, Cd.genOp i * Cd.genOp j = Cd.genOp j * Cd.genOp i) ∧
  ∀ a : ZMod d, a ≠ 0 → (omega d ^ a.val • (1 : Op V d)) ∉ Submonoid.closure (Set.range Cd.genOp)

/-- The code space `V`: the common `+1` eigenspace of the generators. -/
def codeSpace (Cd : StabCode V d) : Set (Cfg V d → ℂ) :=
  {ψ | ∀ i, Cd.genOp i *ᵥ ψ = ψ}

/-- Eq. (27): `Σ_V`, the convex hull of the pure code states. -/
def codeStates (Cd : StabCode V d) : Set (Op V d) :=
  convexHull ℝ {ρ | ∃ ψ ∈ Cd.codeSpace, ∑ x, Complex.normSq (ψ x) = 1 ∧ ρ = vecMulVec ψ (star ψ)}

/-- The stabilizer group up to phases: the additive span of the generator vectors. -/
def stabSpan (Cd : StabCode V d) : AddSubgroup (PauliVec V d) :=
  AddSubgroup.closure (Set.range Cd.gen)

/-- Syndrome of `P_w` w.r.t. the measured generators `S_{sel i}` (Eq. (E1)). -/
def synd (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (w : PauliVec V d) : Syn m' d :=
  fun i => symp (Cd.gen (sel i)) w

/-- Code distance: least weight of a Pauli operator commuting with all generators and not in the
stabilizer group up to phase (`⊤` if there is none). -/
noncomputable def distance (Cd : StabCode V d) : ℕ∞ :=
  sInf ((fun w => ((pvSupp w).card : ℕ∞)) ''
    {w | Cd.synd id w = 0 ∧ w ∉ Cd.stabSpan})

/-- LDPC with constants `vq, vs`: every generator has weight `≤ vq` and every qudit lies in the
support of `≤ vs` generators. -/
def IsLDPC (Cd : StabCode V d) (vq vs : ℕ) : Prop :=
  (∀ i, (pvSupp (Cd.gen i)).card ≤ vq) ∧
  ∀ q : V, (Finset.univ.filter (fun i => q ∈ pvSupp (Cd.gen i))).card ≤ vs

/-- Projector onto the `ω^a`-eigenspace of `S_i`: `d^{-1} Σ_{t<d} ω^{−at} S_i^t`. -/
noncomputable def genProj (Cd : StabCode V d) (i : Fin Cd.m) (a : ZMod d) : Op V d :=
  ((d : ℂ)⁻¹) • ∑ t : Fin d, omega d ^ ((-(a * (t : ZMod d))).val) • (Cd.genOp i) ^ (t : ℕ)

/-- `Π_σ = Π_i Π^{S_{sel i}}_{σ_i}` for the measured generators. -/
noncomputable def synProj (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (σ : Syn m' d) :
    Op V d :=
  (List.ofFn (fun i => Cd.genProj (sel i) (σ i))).prod

/-- A syndrome is valid iff `Π_σ ≠ 0` (p. 18). -/
def IsValidSyn (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (σ : Syn m' d) : Prop :=
  Cd.synProj sel σ ≠ 0

/-- `F_R(Φ)` (Eq. (E14)) for a Kraus family `K`, w.r.t. corrections `corr`: `1` iff some Kraus
operator has a nonzero coefficient on a Pauli `P_w` whose logical part is nontrivial
(`R_{∂P} P` is not a stabilizer up to phase). -/
noncomputable def failInd (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m)
    (corr : Syn m' d → PauliVec V d) {κ : Type} (K : κ → Op V d) : ℝ := by
  classical exact (
    if ∃ j w, pauliCoeff (K j) w ≠ 0 ∧ corr (Cd.synd sel w) + w ∉ Cd.stabSpan then 1 else 0)

/-- `fail(N) = Σ_α pr(α) F_R(Φ_α)` (Eq. (E15)). -/
noncomputable def fail (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m)
    (corr : Syn m' d → PauliVec V d) (D : KDecomp V d) : ℝ :=
  ∑ i, D.pr i * Cd.failInd sel corr (D.K i)

/-- `pr_Φ(σ) = Σ_K Σ_{P : ∂P = σ} |c^K_P|²` (Eq. (E17)). -/
noncomputable def synDist (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) {κ : Type}
    [Fintype κ] (K : κ → Op V d) (σ : Syn m' d) : ℝ := by
  classical exact (∑ j, ∑ w : PauliVec V d,
    if Cd.synd sel w = σ then Complex.normSq (pauliCoeff (K j) w) else 0)

/-- `N̄` (Eqs. (E18), (E21)): each `Φ_α` replaced by `Φ̄_α(·) = Σ_σ pr_{Φ_α}(σ) R†_σ (·) R_σ`. -/
noncomputable def bar (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m)
    (corr : Syn m' d → PauliVec V d) (D : KDecomp V d) : KDecomp V d where
  ι := D.ι
  pr := D.pr
  κ := fun _ => Syn m' d
  K := fun i σ => (Real.sqrt (Cd.synDist sel (D.K i) σ) : ℂ) • (pauliOp (corr σ))ᴴ

/-- Syndrome support of an operator (Eq. (F11)): the generators excited by some Pauli component. -/
noncomputable def synSuppOp (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (K : Op V d) :
    Finset (Fin m') := by
  classical exact ((Finset.univ : Finset (Fin m')).filter
    (fun i => ∃ w : PauliVec V d, pauliCoeff K w ≠ 0 ∧ Cd.synd sel w i ≠ 0))

/-- Syndrome support of `Φ_α` (Eq. (F12)). -/
noncomputable def synSupp (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (D : KDecomp V d)
    (i : D.ι) : Finset (Fin m') := by
  classical exact ((Finset.univ : Finset (Fin m')).filter
    (fun g => ∃ j, g ∈ Cd.synSuppOp sel (D.K i j)))

/-- The excitation-noise class `N^exc_{τ,ϵ}` relative to the recovery with corrections `corr`
(Eq. (F14)). -/
def NExc (Cd : StabCode V d) {m' : ℕ} (sel : Fin m' → Fin Cd.m) (corr : Syn m' d → PauliVec V d)
    (τ ϵ : ℝ) : Set (SupOp (Cfg V d) (Cfg V d)) :=
  {N | ∃ D : KDecomp V d, D.Represents N ∧ Cd.fail sel corr D ≤ ϵ ∧
    IsBoundedDist D.pr (Cd.synSupp sel D) τ}

end StabCode

/-- A decoding map is an isometry on `Σ` (p. 6, p. 10). -/
def IsIsometricOn {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (D : SupOp a b) (S : Set (Matrix a a ℂ)) : Prop :=
  ∀ ρ ∈ S, ∀ σ ∈ S, trDist (D ρ) (D σ) = trDist ρ σ

end FTQLPhases


