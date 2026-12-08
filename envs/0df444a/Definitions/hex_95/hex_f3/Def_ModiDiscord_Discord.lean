-- Prove2me | Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
-- name    : ModiDiscord_Discord
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:32.353602+00:00
-- url     : https://prove2.me/theorems/95f3aa0e-535e-5c07-86c0-1ef35d8742fc
-- title:
--   Eqs. (1)-(8), (16): $S(B|\{E_a\})$, $J(B|A)$ and $D(B|A)$ over all POVMs on $A$, $S(B|A)$, dephasing, the blocks $\langle b|\rho_{AB}|b'\rangle$, thermal discord $\tilde D_{\rm th}$, extremal POVMs
-- statement:
--   Let $\rho_{AB}$ be an operator on $\mathcal H_A\otimes\mathcal H_B$ (finite dimensional; indexed by $A\times B$, $A$ first). $S$ is the von Neumann entropy in bits, $\rho_A=\mathrm{tr}_B\rho$, $\rho_B=\mathrm{tr}_A\rho$.
--
--   * **Shannon entropy** $S(\{p_i\})=-\sum_ip_i\log_2p_i$ of a finite family.
--   * **Outcome probability and conditional state** (p. 4): for an operator $E_a$ on $A$, $p_a=\mathrm{tr}((E_a\otimes 1)\rho_{AB})$ and $\rho_{B|a}=\mathrm{tr}_A((E_a\otimes1)\rho_{AB})/p_a$.
--   * **Classical-quantum conditional entropy** $S(B|\{E_a\})=\sum_ap_aS(\rho_{B|a})$ for a family $\{E_a\}$ with any finite outcome set.
--   * **Classical correlations** (Eqs. (4)-(5)): $J(B|A)=\max_{\{E_a\}}[S(B)-S(B|\{E_a\})]$ over **all** POVMs on $A$ with finitely many outcomes.
--   * **Quantum discord** (Eq. (7)): $D(B|A)=I(A:B)-J(B|A)$, the measurement on $A$.
--   * **Conditional entropy** $S(B|A)=S(AB)-S(A)$.
--   * **Dephasing** in an orthonormal basis $\{|e_a\rangle\}$ of $A$ (and $\{|f_b\rangle\}$ of $B$), $\Pi_a=|e_a\rangle\langle e_a|$: $\rho\mapsto\sum_a(\Pi_a\otimes1)\rho(\Pi_a\otimes1)$; $\rho\mapsto\sum_b(1\otimes\Pi_b)\rho(1\otimes\Pi_b)$; $\rho\mapsto\sum_{a,b}(\Pi_a\otimes\Pi_b)\rho(\Pi_a\otimes\Pi_b)$ (Eq. (16)).
--   * **Blocks** (Sec. IV.C.2): $\rho_{A|bb'}=\langle b|\rho_{AB}|b'\rangle$, an operator on $A$, for an orthonormal basis $\{|b\rangle\}$ of $B$.
--   * **Projective thermal discord** (Eq. (8)): $\tilde D_{\rm th}(B|A)=\min_{\{\Pi_a\}}[S(A')+S(B|\{\Pi_a\})]-S(AB)$ over orthonormal bases of $A$, with $S(A')=S(\{p_a\})$ the entropy of $A$ after the measurement.
--   * **Extremal POVM** (Sec. II.I.3): an extreme point of the convex set of POVMs on $A$ with outcome set $\{0,\dots,n-1\}$.
--
--   **Formalization Note** The maximum in $J$ and the minimum in $\tilde D_{\rm th}$ are `sSup`/`sInf` of the sets of values; for density matrices these sets are nonempty and bounded, so no junk value enters; attainment is stated in the theorems that claim it. At $p_a=0$ the conditional state is the zero matrix and is always multiplied by $p_a$. The published `DattaDiscord.discord`/`classicalCorr` are not reused: they measure $B$ and restrict to rank-one POVMs, while Eq. (7) measures $A$ and optimises over all POVMs. Systems are finite types in `Type` (the published classical-state predicates are stated in `Type`).
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Eqs. (1)-(8), pp. 3-5; Eq. (16), p. 6; Sec. IV.C.2, p. 27; Sec. II.I.3, p. 11

import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo
import Definitions.hex_56.hex_dc.Def_NoLocalBroadcast_Broadcast_Model

open scoped ComplexConjugate Kronecker

namespace ModiDiscord

/-!
# Discord `D(B|A)`, classical correlation `J(B|A)`, thermal discord, dephasing

K. Modi, A. Brodutch, H. Cable, T. Paterek, V. Vedral, *The classical-quantum boundary for
correlations: discord and related measures*, arXiv:1112.6238v3: Eqs. (1)-(8), pp. 3-5; Eq. (16),
p. 6; Sec. IV.C.2, p. 27 (the blocks `⟨b|ρ_AB|b'⟩`).

A bipartite state of `A ⊗ B` is a matrix indexed by `A × B` (`A` first). In `D(B|A)` and
`J(B|A)` the party after the bar, `A`, is measured (Eq. (3)). Entropies are the published
`QAlgorithms.vnEntropy` (base 2, `0 log 0 = 0`); `ρ_A = QAlgorithms.traceRight ρ` (trace out
`B`), `ρ_B = QAlgorithms.traceLeft ρ` (trace out `A`); `I(A:B)` is the published
`DattaDiscord.mutualInfo`. Systems are finite types in `Type`.
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Shannon entropy** in bits `S({p_i}) = −Σ_i p_i log₂ p_i` of a finite family (p. 3;
`0 log 0 = 0` since `Real.logb 2 0 = 0`). -/
noncomputable def shannon {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, -(p i * Real.logb 2 (p i))

/-- **Outcome probability** `p_a = tr(E_a ρ_AB)` of the POVM element `E_a` of `A`, Eq. (3), p. 4
(`E_a` acts as `E_a ⊗ 1_B`; the real part of the trace). -/
noncomputable def probA (ρ : Matrix (A × B) (A × B) ℂ) (E : Matrix A A ℂ) : ℝ :=
  (Matrix.trace ((E ⊗ₖ (1 : Matrix B B ℂ)) * ρ)).re

/-- **Conditional state of `B`** `ρ_{B|a} = tr_A(E_a ρ_AB)/p_a`, p. 4.

**Formalization Note** At `p_a = 0` the value is the zero matrix (`0⁻¹ = 0`); every use multiplies
it by `p_a`, which drops outcomes of probability zero. -/
noncomputable def condStateB (ρ : Matrix (A × B) (A × B) ℂ) (E : Matrix A A ℂ) : Matrix B B ℂ :=
  ((probA ρ E : ℂ)⁻¹) • QAlgorithms.traceLeft ((E ⊗ₖ (1 : Matrix B B ℂ)) * ρ)

/-- **Classical-quantum conditional entropy** `S(B|{E_a}) = Σ_a p_a S(ρ_{B|a})`, p. 4, for a
family `E` of operators on `A` indexed by any finite outcome type. -/
noncomputable def measCondEntropy {O : Type} [Fintype O] (ρ : Matrix (A × B) (A × B) ℂ)
    (E : O → Matrix A A ℂ) : ℝ :=
  ∑ o, probA ρ (E o) * QAlgorithms.vnEntropy (condStateB ρ (E o))

/-- **Classical correlations** `J(B|A) = max_{E} [S(B) − S(B|{E_a})]`, Eqs. (4)-(5), p. 4: the
optimum over **all** POVMs `{E_a}` on `A` (published `QAlgorithms.IsPOVM`) with any finite number
of outcomes.

**Formalization Note** The maximum is the supremum `sSup`; for a density matrix the set is nonempty
(the one-outcome POVM `{1}`) and bounded above by `S(ρ_B)`. Attainment is stated where a result
needs it. -/
noncomputable def classicalCorr (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (E : Fin n → Matrix A A ℂ), QAlgorithms.IsPOVM E ∧
    x = QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ) - measCondEntropy ρ E}

/-- **Quantum discord** `D(B|A) = I(A:B) − J(B|A)`, Eq. (7), p. 4, with the measurement on `A`
(equivalently `min_E S(B|{E_a}) + S(A) − S(AB)`). -/
noncomputable def discord (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  DattaDiscord.mutualInfo ρ - classicalCorr ρ

/-- **Conditional entropy** `S(B|A) = S(AB) − S(A)`, p. 4. -/
noncomputable def condEntropy (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  QAlgorithms.vnEntropy ρ - QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ)

/-- The rank-one projector `Π_a = |e_a⟩⟨e_a|` onto the vector `e_a` of an orthonormal basis `e` of
`A` (a complete set of rank-one orthogonal projectors, p. 4). -/
noncomputable def basisProj (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (a : A) :
    Matrix A A ℂ :=
  QAlgorithms.pureDensity (e a)

/-- **Dephasing of `A`** in the basis `e`: `ρ ↦ Σ_a (Π_a ⊗ 1) ρ (Π_a ⊗ 1)` (Eqs. (3), (6), p. 4;
Sec. II.G, p. 8; the dephasing channel of Sec. IV.A, p. 25). -/
noncomputable def dephaseA (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ∑ a, (basisProj e a ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (basisProj e a ⊗ₖ (1 : Matrix B B ℂ))

/-- **Dephasing of `B`** in the basis `f`: `ρ ↦ Σ_b (1 ⊗ Π_b) ρ (1 ⊗ Π_b)` (measurement on `B`,
Sec. V.B.2, p. 31). -/
noncomputable def dephaseB (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B))
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ∑ b, ((1 : Matrix A A ℂ) ⊗ₖ basisProj f b) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ basisProj f b)

/-- **Two-sided dephasing** `ρ ↦ Σ_{a,b} (Π_a ⊗ Π_b) ρ (Π_a ⊗ Π_b)`, Eq. (16), p. 6. -/
noncomputable def dephaseAB (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ a, ∑ b, (basisProj e a ⊗ₖ basisProj f b) * ρ * (basisProj e a ⊗ₖ basisProj f b)

/-- **The operators `ρ_{A|bb'} = ⟨b|ρ_AB|b'⟩`** on `A`, Sec. IV.C.2, p. 27, for an orthonormal basis
`f = {|b⟩}` of `B`: `(ρ_{A|bb'})_{a a'} = Σ_{y,y'} conj(f_b(y)) ρ_{(a,y),(a',y')} f_{b'}(y')`. -/
noncomputable def blockA (ρ : Matrix (A × B) (A × B) ℂ) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B))
    (b b' : B) : Matrix A A ℂ :=
  Matrix.of fun a a' => ∑ y, ∑ y', star (f b y) * ρ (a, y) (a', y') * f b' y'

/-- **Projective thermal discord** `D̃_th(B|A) = min_{Π_a} [S(A') + S(B|{Π_a})] − S(AB)`, Eq. (8),
p. 4: the minimum over complete sets of rank-one orthogonal projectors `{Π_a}` on `A` (orthonormal
bases `e`), where `S(A') = S(Σ_a p_a Π_a) = S({p_a})` is the entropy of `A` after the measurement.

**Formalization Note** The minimum is `sInf`; the set is nonempty (every finite-dimensional space
has an orthonormal basis) and bounded below by `0`. -/
noncomputable def thermalDiscord (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A),
    x = shannon (fun a => probA ρ (basisProj e a)) + measCondEntropy ρ (basisProj e)
      - QAlgorithms.vnEntropy ρ}

/-- **Extremal POVM** (Sec. II.I.3, p. 11): `E` is an extreme point of the convex set of POVMs on
`A` with the outcome set `Fin n` (it is not a proper convex combination `p E¹ + (1 − p) E⁰` of two
other `n`-outcome POVMs). -/
def IsExtremePOVM {n : ℕ} (E : Fin n → Matrix A A ℂ) : Prop :=
  E ∈ Set.extremePoints ℝ {F : Fin n → Matrix A A ℂ | QAlgorithms.IsPOVM F}

/-! ### Sanity tests -/

example (ρ : Matrix (A × B) (A × B) ℂ) (E : Fin 0 → Matrix A A ℂ) :
    measCondEntropy ρ E = 0 := by
  simp [measCondEntropy]

example : shannon (fun _ : Unit => (1 : ℝ)) = 0 := by
  simp [shannon]

end ModiDiscord


