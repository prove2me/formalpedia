-- Prove2me | Definitions.hex_38.hex_6b.Def_DupuisDecoupling_Broadcast_Codes
-- name    : DupuisDecoupling_Broadcast_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:02.765748+00:00
-- url     : https://prove2.me/theorems/386b61c3-07ee-5d02-b359-d6a6971ef309
-- title:
--   Broadcast channels, Stinespring extensions, codes with rate-limited entanglement assistance, achievable four-tuples and the regions (5.13), (5.14) (§5.2)
-- statement:
--   A quantum broadcast channel $\mathcal N^{A'\to C_1C_2}$ is a CPTP map whose outputs $C_1$, $C_2$ are held by separate receivers (Def. 5.1); $U_{\mathcal N}^{A'\to C_1C_2E}$ is a Stinespring extension: an isometry with $\mathcal N(X)=\operatorname{Tr}_E(U_{\mathcal N}XU_{\mathcal N}^\dagger)$.
--
--   A block-length-$n$ code (§5.2, p. 72) consists of message systems $M_i\cong R_i$ of dimension $m_i\ge1$, Alice's halves $\tilde A_i\cong B_i$ of the preshared entanglement with Bob $i$ of dimension $e_i\ge1$, a CPTP encoder $\mathcal E^{M_1\tilde A_1M_2\tilde A_2\to A'^n}$ and CPTP decoders $\mathcal D_i^{C_i^nB_i\to M_i}$. Its error is
--   $$\big\|((\mathcal D_1\otimes\mathcal D_2)\circ\mathcal N^{\otimes n}\circ\mathcal E)(\Phi^{R_1M_1}\otimes\Phi^{\tilde A_1B_1}\otimes\Phi^{R_2M_2}\otimes\Phi^{\tilde A_2B_2})-\Phi^{R_1M_1}\otimes\Phi^{R_2M_2}\big\|_1,$$
--   with $\Phi$ maximally entangled and the unhalved trace norm. A four-tuple $(Q_1,Q_2,E_1,E_2)$ is achievable if some sequence of codes has error tending to 0 and $Q_i=\lim_n\frac1n\log|M_{i,n}|$, $E_i=\lim_n\frac1n\log|\tilde A_{i,n}|$; the capacity region is the set of achievable four-tuples.
--
--   For a pure $\sigma^{A_1A_2A'D}$, `outState U σ` is $\rho^{A_1A_2C_1C_2}$ of $\rho=U_{\mathcal N}\cdot\sigma$; for a pure $\varphi^{A_1A_2A'^nD}$, `blockOutState U n φ` is $\psi^{A_1A_2C_1^nC_2^n}$ of $U_{\mathcal N}^{\otimes n}|\varphi\rangle$. Region (5.13) of such a state is the set of nonnegative $(Q_1,Q_2,E_1,E_2)$ with $0\le Q_1+E_1<H(A_1)$, $Q_1-E_1<I(A_1\rangle C_1)$, $0\le Q_2+E_2<H(A_2)$, $Q_2-E_2<I(A_2\rangle C_2)$, $Q_1+E_1+Q_2+E_2<H(A_1A_2)$; the quantum Marton region is the set of nonnegative $(Q_1,Q_2)$ with $Q_1<\frac12I(A_1;C_1)$, $Q_2<\frac12I(A_2;C_2)$, $Q_1+Q_2<\frac12I(A_1;C_1)+\frac12I(A_2;C_2)-\frac12I(A_1;A_2)$; region (5.14) for block length $n$ is the set of nonnegative points with $Q_1+E_1\le\frac1nH(A_1)$, $Q_1-E_1\le\frac1nI(A_1\rangle C_1^n)$, $Q_2+E_2\le\frac1nH(A_2)$, $Q_2-E_2\le\frac1nI(A_2\rangle C_2^n)$, $Q_1+Q_2+E_1+E_2\le\frac1nH(A_1A_2)$.
--
--   **Formalization Note** `codeOutput` applies the encoder and the channel with the identity on $R_1R_2B_1B_2$, then $\mathcal D_1\otimes\mathcal D_2$ (`QFairEx.kronMap`); $\mathcal N^{\otimes n}$ is the published `piSuperop` with outputs regrouped by receiver. The encoder of p. 72 is printed $\mathcal E_n^{M_{1,n}\tilde A_{1,n}\to A'^n}$; it acts on both message pairs, as the error display shows. Encoders and decoders are CPTP. The regions are sets of nonnegative rate points: §5.2 defines every rate as a limit of $\frac1n\log$ of a dimension $\ge1$, so the source's "rates" are nonnegative (a reading, declared in Theorems 5.3 and 5.4).
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Definition 5.1 and Section 5.2, pp. 71–72; Theorems 5.3 and 5.4, pp. 79–82

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_29.hex_ca.Def_DupuisDecoupling_Broadcast_Entropies

/-!
# Quantum broadcast channels and rate-limited entanglement-assisted codes
(Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §5.2)

Systems are finite types (complex finite-dimensional Hilbert spaces with a fixed basis).
Superoperators are the published `QAlgorithms.Superop`; channels (CPTP maps) are
`QAlgorithms.IsChannel` (a finite normalized Kraus family). The trace norm is the published
unhalved `QAlgorithms.traceNorm`; entropies are in bits.
-/

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder Kronecker
open Filter Topology

namespace DupuisDecoupling.Broadcast

open QAlgorithms

/-- Stinespring extension (p. 7, used on pp. 74, 79): the isometry `U^{A′→YE}`
(`U†U = 𝟙`) satisfies `N(X) = Tr_E(U X U†)` for every operator `X`. -/
def IsStinespring {A' Y E : Type} [Fintype A'] [Fintype Y] [Fintype E] [DecidableEq A']
    (N : Superop A' Y) (U : Matrix (Y × E) A' ℂ) : Prop :=
  Uᴴ * U = 1 ∧ ∀ X : Matrix A' A' ℂ, N X = traceRight (U * X * Uᴴ)

/-- `U · σ` for a pure state `|σ⟩^{XA′D}` and an isometry `U^{A′→Y}` acting on `A′`:
the vector `(𝟙^X ⊗ U ⊗ 𝟙^D)|σ⟩` on `X ⊗ Y ⊗ D`. -/
def stineApply {X A' Y D : Type} [Fintype A'] (U : Matrix Y A' ℂ)
    (σ : EuclideanSpace ℂ ((X × A') × D)) : EuclideanSpace ℂ ((X × Y) × D) :=
  WithLp.toLp 2 fun p => ∑ a : A', U p.1.2 a * σ ((p.1.1, a), p.2)

/-- The `n`-fold tensor power `U^{⊗n}` of an isometry `U^{A′→Y}`:
`(U^{⊗n})_{y, x} = Π_t U_{y_t, x_t}`. -/
def isoPow {A' Y : Type} (U : Matrix Y A' ℂ) (n : ℕ) : Matrix (Fin n → Y) (Fin n → A') ℂ :=
  Matrix.of fun y x => ∏ t, U (y t) (x t)

/-- `N^{⊗n}` for a broadcast channel `N^{A′→C₁C₂}`, with the outputs regrouped by receiver:
a superoperator `A′ⁿ → C₁ⁿ C₂ⁿ` (published `piSuperop`, defined on every operator by the
matrix-unit expansion, so entangled inputs are included). -/
def blockChannel {A' C1 C2 : Type} [Fintype A'] [DecidableEq A'] (N : Superop A' (C1 × C2))
    (n : ℕ) : Superop (Fin n → A') ((Fin n → C1) × (Fin n → C2)) :=
  fun X => Matrix.of fun y y' =>
    piSuperop (fun _ : Fin n => N) X (fun t => (y.1 t, y.2 t)) (fun t => (y'.1 t, y'.2 t))

/-- The output of the protocol of §5.2, p. 72: `((D₁ ⊗ D₂) ∘ N ∘ E)(ψ)` for a pure input
`|ψ⟩` on `(R₁R₂)(B₁B₂)(I₁I₂)` (references `R_i`, Bob `i`'s systems `B_i`, Alice's inputs `I_i`),
with the identity on `R₁R₂B₁B₂` while `E^{I₁I₂→X}` and `N^{X→C₁C₂}` act, followed by
`D₁^{C₁B₁→O₁} ⊗ D₂^{C₂B₂→O₂}` (published `QFairEx.kronMap`). The result is an operator on
`(R₁R₂)(O₁O₂)`. -/
def codeOutput {R1 R2 B1 B2 I1 I2 X C1 C2 O1 O2 : Type}
    [Fintype I1] [Fintype I2] [Fintype X] [Fintype C1] [Fintype C2] [Fintype B1] [Fintype B2]
    [DecidableEq C1] [DecidableEq C2] [DecidableEq B1] [DecidableEq B2]
    (enc : Superop (I1 × I2) X) (N : Superop X (C1 × C2))
    (dec1 : Superop (C1 × B1) O1) (dec2 : Superop (C2 × B2) O2)
    (ψ : EuclideanSpace ℂ (((R1 × R2) × (B1 × B2)) × (I1 × I2))) :
    Matrix ((R1 × R2) × (O1 × O2)) ((R1 × R2) × (O1 × O2)) ℂ :=
  let Y1 := idTensorSuperop enc (pureDensity ψ)
  let Y2 := idTensorSuperop N Y1
  let Z : Matrix ((R1 × R2) × ((C1 × B1) × (C2 × B2))) ((R1 × R2) × ((C1 × B1) × (C2 × B2))) ℂ :=
    Matrix.of fun p q =>
      Y2 ((p.1, (p.2.1.2, p.2.2.2)), (p.2.1.1, p.2.2.1))
        ((q.1, (q.2.1.2, q.2.2.2)), (q.2.1.1, q.2.2.1))
  idTensorSuperop (QFairEx.kronMap dec1 dec2) Z

/-- The one-shot input `ψ₁^{A₁B₁R₁} ⊗ ψ₂^{A₂B₂R₂}` of §5.2, p. 71, arranged on
`(R₁R₂)(B₁B₂)(A₁A₂)` for `codeOutput`. -/
def oneShotInput {A1 B1 R1 A2 B2 R2 : Type} (ψ1 : EuclideanSpace ℂ ((A1 × B1) × R1))
    (ψ2 : EuclideanSpace ℂ ((A2 × B2) × R2)) :
    EuclideanSpace ℂ (((R1 × R2) × (B1 × B2)) × (A1 × A2)) :=
  WithLp.toLp 2 fun p => ψ1 ((p.2.1, p.1.2.1), p.1.1.1) * ψ2 ((p.2.2, p.1.2.2), p.1.1.2)

/-- The same state `ψ₁ ⊗ ψ₂` arranged on `(R₁R₂)((A₁B₁)(A₂B₂))`, the target of the one-shot
protocol (p. 72). -/
def oneShotTarget {A1 B1 R1 A2 B2 R2 : Type} (ψ1 : EuclideanSpace ℂ ((A1 × B1) × R1))
    (ψ2 : EuclideanSpace ℂ ((A2 × B2) × R2)) :
    EuclideanSpace ℂ ((R1 × R2) × ((A1 × B1) × (A2 × B2))) :=
  WithLp.toLp 2 fun p => ψ1 (p.2.1, p.1.1) * ψ2 (p.2.2, p.1.2)

/-- Amplitudes of the maximally entangled vector `|Φ⟩ = |d|^{−1/2} Σ_i |i⟩|i⟩` on a pair of
`d`-dimensional systems (Notation, p. ix). -/
def phiAmp (d : ℕ) (i j : Fin d) : ℂ :=
  if i = j then ((Real.sqrt d)⁻¹ : ℂ) else 0

/-- A block-length-`n` code for quantum transmission with rate-limited entanglement
assistance through a broadcast channel `N^{A′→C₁C₂}` (§5.2, p. 72): message systems
`M_i ≅ R_i` of dimension `m_i ≥ 1`, Alice's halves `Ã_i ≅ B_i` of the preshared entanglement
with Bob `i` of dimension `e_i ≥ 1`, an encoder `E^{M₁Ã₁M₂Ã₂→A′ⁿ}` and decoders
`D_i^{C_iⁿB_i→M_i}`, all CPTP. -/
structure BroadcastCode (A' C1 C2 : Type) (n : ℕ) where
  m1 : ℕ
  m2 : ℕ
  e1 : ℕ
  e2 : ℕ
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  e1_pos : 0 < e1
  e2_pos : 0 < e2
  enc : Superop ((Fin m1 × Fin e1) × (Fin m2 × Fin e2)) (Fin n → A')
  dec1 : Superop ((Fin n → C1) × Fin e1) (Fin m1)
  dec2 : Superop ((Fin n → C2) × Fin e2) (Fin m2)

/-- The encoder and both decoders of a code are channels (CPTP). -/
def BroadcastCode.IsCPTP {A' C1 C2 : Type} [Fintype A'] [Fintype C1] [DecidableEq C1]
    [Fintype C2] [DecidableEq C2] {n : ℕ}
    (C : BroadcastCode A' C1 C2 n) : Prop :=
  IsChannel C.enc ∧ IsChannel C.dec1 ∧ IsChannel C.dec2

/-- The input `Φ^{R₁M₁} ⊗ Φ^{Ã₁B₁} ⊗ Φ^{R₂M₂} ⊗ Φ^{Ã₂B₂}` of §5.2, p. 72, arranged on
`(R₁R₂)(B₁B₂)((M₁Ã₁)(M₂Ã₂))`. -/
def codeInput (m1 m2 e1 e2 : ℕ) :
    EuclideanSpace ℂ (((Fin m1 × Fin m2) × (Fin e1 × Fin e2)) ×
      ((Fin m1 × Fin e1) × (Fin m2 × Fin e2))) :=
  WithLp.toLp 2 fun p =>
    phiAmp m1 p.1.1.1 p.2.1.1 * phiAmp e1 p.2.1.2 p.1.2.1 *
      phiAmp m2 p.1.1.2 p.2.2.1 * phiAmp e2 p.2.2.2 p.1.2.2

/-- The target `Φ^{R₁M₁} ⊗ Φ^{R₂M₂}` of §5.2, p. 72, arranged on `(R₁R₂)(M₁M₂)`. -/
def codeTarget (m1 m2 : ℕ) : EuclideanSpace ℂ ((Fin m1 × Fin m2) × (Fin m1 × Fin m2)) :=
  WithLp.toLp 2 fun p => phiAmp m1 p.1.1 p.2.1 * phiAmp m2 p.1.2 p.2.2

/-- The error of a code (§5.2, p. 72), unhalved trace norm:
`‖((D₁ ⊗ D₂) ∘ N^{⊗n} ∘ E)(Φ^{R₁M₁} ⊗ Φ^{Ã₁B₁} ⊗ Φ^{R₂M₂} ⊗ Φ^{Ã₂B₂}) − Φ^{R₁M₁} ⊗ Φ^{R₂M₂}‖₁`. -/
def BroadcastCode.error {A' C1 C2 : Type} [Fintype A'] [DecidableEq A'] [Fintype C1]
    [DecidableEq C1] [Fintype C2] [DecidableEq C2] {n : ℕ}
    (N : Superop A' (C1 × C2)) (C : BroadcastCode A' C1 C2 n) : ℝ :=
  traceNorm (codeOutput C.enc (blockChannel N n) C.dec1 C.dec2 (codeInput C.m1 C.m2 C.e1 C.e2) -
    pureDensity (codeTarget C.m1 C.m2))

/-- Achievable four-tuple, §5.2, p. 72: `(Q₁, Q₂, E₁, E₂)` is achievable for quantum
transmission with rate-limited entanglement assistance through `N` if there is a sequence of
codes, one for each block length `n`, whose error tends to `0` and with
`Q_i = lim (1/n) log |M_{i,n}|`, `E_i = lim (1/n) log |Ã_{i,n}|` (base-2 logarithms). -/
def IsAchievable {A' C1 C2 : Type} [Fintype A'] [DecidableEq A'] [Fintype C1] [DecidableEq C1]
    [Fintype C2] [DecidableEq C2] (N : Superop A' (C1 × C2)) (Q1 Q2 E1 E2 : ℝ) : Prop :=
  ∃ C : (n : ℕ) → BroadcastCode A' C1 C2 n,
    (∀ n, (C n).IsCPTP) ∧
    Tendsto (fun n => (C n).error N) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (C n).m1 / n) atTop (𝓝 Q1) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (C n).m2 / n) atTop (𝓝 Q2) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (C n).e1 / n) atTop (𝓝 E1) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (C n).e2 / n) atTop (𝓝 E2)

/-- The capacity region for rate-limited quantum transmission (p. 82): the set of achievable
four-tuples `(Q₁, Q₂, E₁, E₂)`. -/
def capacityRegion {A' C1 C2 : Type} [Fintype A'] [DecidableEq A'] [Fintype C1] [DecidableEq C1]
    [Fintype C2] [DecidableEq C2] (N : Superop A' (C1 × C2)) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | IsAchievable N x.1 x.2.1 x.2.2.1 x.2.2.2}

/-- The state `ρ^{A₁A₂C₁C₂}` of `U · φ` for a pure `|φ⟩^{A₁A₂A′D}` and an isometry
`U^{A′→C₁C₂E}` (tracing `E` and `D`). -/
def outState {A1 A2 A' C1 C2 E D : Type} [Fintype A'] [Fintype E] [Fintype D]
    (U : Matrix ((C1 × C2) × E) A' ℂ) (φ : EuclideanSpace ℂ (((A1 × A2) × A') × D)) :
    Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ :=
  margVec (fun (x : (A1 × A2) × (C1 × C2)) (k : E × D) => ((x.1, (x.2, k.1)), k.2))
    (stineApply U φ)

/-- The state `ρ^{A₁A₂C₁ⁿC₂ⁿ}` of `U^{⊗n} |φ⟩` for a pure `|φ⟩^{A₁A₂A′ⁿD}` (tracing `Eⁿ` and
`D`), with the channel outputs regrouped by receiver. -/
def blockOutState {A1 A2 A' C1 C2 E D : Type} [Fintype A'] [Fintype E] [Fintype D]
    (U : Matrix ((C1 × C2) × E) A' ℂ) (n : ℕ)
    (φ : EuclideanSpace ℂ (((A1 × A2) × (Fin n → A')) × D)) :
    Matrix ((A1 × A2) × ((Fin n → C1) × (Fin n → C2)))
      ((A1 × A2) × ((Fin n → C1) × (Fin n → C2))) ℂ :=
  margVec (fun (x : (A1 × A2) × ((Fin n → C1) × (Fin n → C2))) (k : (Fin n → E) × D) =>
      ((x.1, fun t => ((x.2.1 t, x.2.2 t), k.1 t)), k.2))
    (stineApply (isoPow U n) φ)

/-- `ρ^{A₁C₁}` of a state on `(A₁A₂)(C₁C₂)`. -/
def margA1C1 {A1 A2 C1 C2 : Type} [Fintype A2] [Fintype C2]
    (ρ : Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ) :
    Matrix (A1 × C1) (A1 × C1) ℂ :=
  Matrix.of fun p q => ∑ a2 : A2, ∑ c2 : C2, ρ ((p.1, a2), (p.2, c2)) ((q.1, a2), (q.2, c2))

/-- `ρ^{A₂C₂}` of a state on `(A₁A₂)(C₁C₂)`. -/
def margA2C2 {A1 A2 C1 C2 : Type} [Fintype A1] [Fintype C1]
    (ρ : Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ) :
    Matrix (A2 × C2) (A2 × C2) ℂ :=
  Matrix.of fun p q => ∑ a1 : A1, ∑ c1 : C1, ρ ((a1, p.1), (c1, p.2)) ((a1, q.1), (c1, q.2))

/-- Region (5.13), p. 79, for the state `ρ^{A₁A₂C₁C₂}`, on nonnegative rates
`(Q₁, Q₂, E₁, E₂)`: `0 ≤ Q₁ + E₁ < H(A₁)`, `Q₁ − E₁ < I(A₁⟩C₁)`, `0 ≤ Q₂ + E₂ < H(A₂)`,
`Q₂ − E₂ < I(A₂⟩C₂)`, `Q₁ + E₁ + Q₂ + E₂ < H(A₁A₂)`. -/
def region513 {A1 A2 C1 C2 : Type} [Fintype A1] [DecidableEq A1] [Fintype A2] [DecidableEq A2]
    [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2]
    (ρ : Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | let Q1 := x.1; let Q2 := x.2.1; let E1 := x.2.2.1; let E2 := x.2.2.2
    0 ≤ Q1 ∧ 0 ≤ Q2 ∧ 0 ≤ E1 ∧ 0 ≤ E2 ∧
    0 ≤ Q1 + E1 ∧ Q1 + E1 < vnEntropy (traceRight (traceRight ρ)) ∧
    Q1 - E1 < DupuisDecoupling.Coding.coherentInfo (margA1C1 ρ) ∧
    0 ≤ Q2 + E2 ∧ Q2 + E2 < vnEntropy (traceLeft (traceRight ρ)) ∧
    Q2 - E2 < DupuisDecoupling.Coding.coherentInfo (margA2C2 ρ) ∧
    Q1 + E1 + Q2 + E2 < vnEntropy (traceRight ρ)}

/-- The quantum Marton region of Theorem 5.3, p. 80, for the state `ρ^{A₁A₂C₁C₂}`, on
nonnegative rates `(Q₁, Q₂)`: `Q₁ < ½ I(A₁;C₁)`, `Q₂ < ½ I(A₂;C₂)`,
`Q₁ + Q₂ < ½ I(A₁;C₁) + ½ I(A₂;C₂) − ½ I(A₁;A₂)`. -/
def martonRegion {A1 A2 C1 C2 : Type} [Fintype A1] [DecidableEq A1] [Fintype A2] [DecidableEq A2]
    [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2]
    (ρ : Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    q.1 < mutualInfo (margA1C1 ρ) / 2 ∧ q.2 < mutualInfo (margA2C2 ρ) / 2 ∧
    q.1 + q.2 < mutualInfo (margA1C1 ρ) / 2 + mutualInfo (margA2C2 ρ) / 2 -
      mutualInfo (traceRight ρ) / 2}

/-- Region (5.14), p. 82, for block length `n` and the state `ψ^{A₁A₂C₁ⁿC₂ⁿ}`, on nonnegative
rates: `Q₁ + E₁ ≤ (1/n) H(A₁)`, `Q₁ − E₁ ≤ (1/n) I(A₁⟩C₁ⁿ)`, `Q₂ + E₂ ≤ (1/n) H(A₂)`,
`Q₂ − E₂ ≤ (1/n) I(A₂⟩C₂ⁿ)`, `Q₁ + Q₂ + E₁ + E₂ ≤ (1/n) H(A₁A₂)`. -/
def region514 {A1 A2 C1 C2 : Type} [Fintype A1] [DecidableEq A1] [Fintype A2] [DecidableEq A2]
    [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] (n : ℕ)
    (ψ : Matrix ((A1 × A2) × (C1 × C2)) ((A1 × A2) × (C1 × C2)) ℂ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | let Q1 := x.1; let Q2 := x.2.1; let E1 := x.2.2.1; let E2 := x.2.2.2
    0 ≤ Q1 ∧ 0 ≤ Q2 ∧ 0 ≤ E1 ∧ 0 ≤ E2 ∧
    Q1 + E1 ≤ vnEntropy (traceRight (traceRight ψ)) / n ∧
    Q1 - E1 ≤ DupuisDecoupling.Coding.coherentInfo (margA1C1 ψ) / n ∧
    Q2 + E2 ≤ vnEntropy (traceLeft (traceRight ψ)) / n ∧
    Q2 - E2 ≤ DupuisDecoupling.Coding.coherentInfo (margA2C2 ψ) / n ∧
    Q1 + Q2 + E1 + E2 ≤ vnEntropy (traceRight ψ) / n}

end DupuisDecoupling.Broadcast

end


