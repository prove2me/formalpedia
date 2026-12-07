-- Prove2me | Definitions.hex_36.hex_53.Def_ScroogeSRQC_Main_Hypothesis
-- name    : ScroogeSRQC_Main_Hypothesis
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:54.90872+00:00
-- url     : https://prove2.me/theorems/3653cc67-0b68-5234-9d23-7a6ea345c58e
-- title:
--   Scrooge ensembles $\mathcal S_\rho$, post-measurement ensembles $\mathcal E_A(U_{AB},x_B)$, background states and the Scrooge Hypothesis
-- statement:
--   1. **Scrooge ensemble (Definition 1, item 1).** For an $n$-qubit density matrix $\rho$, $\mathcal S_\rho$ is obtained by sampling $|\phi\rangle$ from $\mu'(d\phi)=2^n\langle\phi|\rho|\phi\rangle\,\mu_H(d\phi)$, where $\mu_H$ is the Haar measure on unit vectors of $\mathbb C^{2^n}$, and returning $|\psi_\phi\rangle=\sqrt\rho|\phi\rangle/\|\sqrt\rho|\phi\rangle\|$.
--   2. **Moments.** For an ensemble $\mathcal E$ of pure states and a $k$-copy observable $O$, $\chi^{(k)}_{\mathcal E}[O]=\mathbb E_{\psi\sim\mathcal E}\operatorname{tr}(O|\psi\rangle\langle\psi|^{\otimes k})$ (Eq. (3)).
--   3. **Post-measurement ensemble and background state (Eqs. (1)–(2)).** For a partition $[n]=ABC$, fixed $U_{AB}$ and outcome $x_B$, $\mathcal E_A(U_{AB},x_B)$ is the law, over random $U_C$ and $x_C$ drawn from the Born rule given $x_B$, of the normalized post-measurement state $\langle x_{BC}|U|0^n\rangle$ on $A$. Its first moment is the **background state**
--   $$\rho_A(U_{AB},x_B)=\frac{\operatorname{tr}_C(\langle x_B|U|0^n\rangle\langle0^n|U^\dagger|x_B\rangle)}{\operatorname{tr}_{AC}(\langle x_B|U|0^n\rangle\langle0^n|U^\dagger|x_B\rangle)},$$
--   and $x_B$ occurs with probability $p(x_B;U_{AB})$, the denominator.
--   4. **The Scrooge Hypothesis** (the paper's central conjecture) with threshold depth $d^*$: for every depth $d>d^*$ and every $k\ge1$ there are constants $C_0,a_0,c_0,c_1>0$ such that, for every $m$ ($n=m^2$), every partition $[n]=ABC$ in which $C$ contains an $l_C\times l_C$ square and every $k$-copy observable $O_A\succeq0$, with probability at least $1-\varepsilon$ over $U_{AB}$ and $x_B\sim p(x_B;U_{AB})$, where $\varepsilon=C_0n^{a_0}e^{-c_0\min(l_C,\mathrm{dist}(A,C))}$ (Eq. (5)):
--      (i) $|\chi^{(k)}_{\mathcal E_A(U_{AB},x_B)}[O_A]-\chi^{(k)}_{\mathcal S_{\rho_A}}[O_A]|\le\varepsilon\,\chi^{(k)}_{\mathcal S_{\rho_A}}[O_A]$ (Eq. (4)), and
--      (ii) $S_\infty(\rho_A)\ge c_1|\partial A|$.
--      In the **Haar version** the gates are Haar random and the Scrooge ensemble is $\mathcal S_\rho$; in the **Clifford version** the gates are uniformly random Cliffords and $\mathcal S_\rho$ is replaced by $\mathcal D_\rho$.
--
--   The hypothesis is a proposition of $d^*$; "there is $d^*=O(1)$ such that…" is $\exists d^*$, and Lemma 1 and Claim 1 take it as a hypothesis. It is never asserted.
--
--   **Formalization Note** $O(1)$, $\mathrm{poly}(n)$ and $\Omega(\cdot)$ are pinned as above: one $d^*$, and for each $d>d^*$ and $k$ constants depending only on $d$ and $k$, uniform over $n$, the partition and $O_A$. Ensembles with a continuous law are probability measures on state vectors. $U_{AB}$ is the set of gates in the backward lightcone of $A\cup B$; the post-measurement ensemble resamples all other gates. Probabilities over $(U_{AB},x_B)$ are lower Lebesgue integrals over a random circuit and its outcome.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, PDF pp. 2–3, Eqs. (1)–(5) and the Scrooge Hypothesis (p. 3); Definition 1 item 1 and Eq. (A1) (PDF p. 11); (A3) (PDF p. 12)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit

/-!
# Scrooge ensembles, post-measurement ensembles, background states and the Scrooge Hypothesis

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1:
* Definition 1, item 1 (PDF p. 11): the Scrooge ensemble `S_ρ`, obtained by sampling `|φ⟩` from
  `μ'(dφ) = 2^n ⟨φ|ρ|φ⟩ μ_H(dφ)` and returning `√ρ|φ⟩/‖√ρ|φ⟩‖`;
* Eqs. (1)–(2) (PDF pp. 2–3): the post-measurement ensemble `E_A(U_AB, x_B)`, the background
  state `ρ_A(U_AB, x_B)` and the outcome probability `p(x_B; U_AB)`;
* Eqs. (3)–(4) (PDF p. 3): `k`-th moments `χ^{(k)}_E[O_A]` and closeness in relative error;
* the **Scrooge Hypothesis** (PDF p. 3), in its Haar and Clifford versions, as a proposition
  (it is the paper's central conjecture, never assumed as an axiom).

Ensembles of pure states with a continuous law are probability measures on state vectors
(`EuclideanSpace`, Borel σ-algebra); all quantities used are invariant under global phases.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder
open QAdvFew.PoQOracle.Supplement

/-! ## Moments of ensembles -/

/-- The vector `v` as an element of the Euclidean space. -/
def toE {ι : Type} (v : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 v

/-- `v/‖v‖` (and `0` for `v = 0`). -/
def normalizeV {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  if v = 0 then 0 else ((‖v‖ : ℂ))⁻¹ • v

/-- The `k`-th moment `χ^{(k)}_E[O] = E_{ψ∼E} tr(O |ψ⟩⟨ψ|^{⊗k})` of an ensemble `E` of pure states
given as a measure on state vectors (Eq. (3), PDF p. 3; (A3), PDF p. 12). -/
def ensMoment {ι : Type} [Fintype ι] (k : ℕ) (O : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (μ : Measure (EuclideanSpace ℂ ι)) : ℝ :=
  ∫ ψ, kMoment k O (fun x => ψ x) ∂μ

/-! ## Haar-random states and the Scrooge ensemble (Definition 1) -/

/-- A Haar-random state `|φ⟩ = V|0^n⟩` from the Haar-random unitary `V`. -/
def haarStateOf {Q : Type} [Fintype Q] [DecidableEq Q]
    (V : Matrix.unitaryGroup (Q → Bool) ℂ) : (Q → Bool) → ℂ :=
  (V : Matrix (Q → Bool) (Q → Bool) ℂ) *ᵥ ket (zeroAssign Q)

/-- The **Scrooge ensemble `S_ρ`** of an `n`-qubit density matrix `ρ` (Definition 1, item 1,
PDF p. 11): sample `|φ⟩` from `μ'(dφ) = 2^n ⟨φ|ρ|φ⟩ μ_H(dφ)`, where `μ_H` is the Haar measure on
unit vectors of `ℂ^{2^n}` (the law of `V|0^n⟩` for a Haar-random unitary `V`), and return the
distorted state `√ρ|φ⟩/‖√ρ|φ⟩‖` (Eq. (A1)). -/
def scrooge {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) :
    Measure (EuclideanSpace ℂ (Q → Bool)) :=
  Measure.map (fun V => normalizeV (toE (CFC.sqrt ρ *ᵥ haarStateOf V)))
    ((haarU (Q → Bool)).withDensity (fun V => ENNReal.ofReal
      ((Fintype.card (Q → Bool) : ℝ) * (star (haarStateOf V) ⬝ᵥ (ρ *ᵥ haarStateOf V)).re)))

/-! ## Post-measurement ensembles and background states (Eqs. (1)–(2)) -/

/-- `[n] = A ⊔ B ⊔ C`: three pairwise disjoint sets of qubits covering the grid. -/
def IsPartition3 {m : ℕ} (A B C : Finset (GQ m)) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ

/-- The unnormalized post-measurement vector `⟨x_B x_C|U|0^n⟩` on `A`, for the outcome `x` on `B`
and `z` on `C`. -/
def postVec {m d : ℕ} (g : Gates m d) (A C : Finset (GQ m)) (x : GQ m → Bool)
    (z : ↥C → Bool) : (↥A → Bool) → ℂ :=
  fun y => outState g (glue (glue x C z) A y)

/-- **The post-measurement ensemble `E_A(U_AB, x_B)`** (Eq. (1), PDF p. 2): the gates of `g` in
the backward lightcone of `A ∪ B` (i.e. `U_AB`) and the outcome `x` on `B` are fixed; the
remaining gates `U_C` are resampled from the gate law `ν`, the outcome `x_C` on `C` is drawn from
the Born rule conditioned on `x_B`, and the ensemble is the law of the normalized
post-measurement state on `A`. -/
def postEnsemble {m d : ℕ} (ν : Measure Gate2) (A B C : Finset (GQ m)) (g : Gates m d)
    (x : GQ m → Bool) : Measure (EuclideanSpace ℂ (↥A → Bool)) :=
  ∑ z : ↥C → Bool,
    Measure.map (fun h => normalizeV (toE (postVec (mergeGates (A ∪ B) g h) A C x z)))
      ((circuitLaw m d ν).withDensity (fun h => ENNReal.ofReal
        (normSq (postVec (mergeGates (A ∪ B) g h) A C x z) /
          marg (outProb (mergeGates (A ∪ B) g h)) B x)))

/-- **The background state `ρ_A(U_AB, x_B)`** (Eq. (2), PDF p. 2):
`tr_C(⟨x_B|U|0^n⟩⟨0^n|U†|x_B⟩) / tr_{AC}(⟨x_B|U|0^n⟩⟨0^n|U†|x_B⟩)`, the first moment of
`E_A(U_AB, x_B)`. The denominator is `p(x_B; U_AB)`, the `B`-marginal of the output
distribution. -/
def backgroundState {m d : ℕ} (g : Gates m d) (A B C : Finset (GQ m)) (x : GQ m → Bool) :
    Matrix (↥A → Bool) (↥A → Bool) ℂ :=
  fun a a' => (∑ c : ↥C → Bool, outState g (glue (glue x A a) C c) *
      star (outState g (glue (glue x A a') C c))) / (marg (outProb g) B x : ℂ)

/-- The probability, over a random circuit `g ∼ circuitLaw m d ν` and its outcome `x ∼ p_g`, of an
event `E g x` (a lower Lebesgue integral, so the probability of any event is defined). -/
def probCircuitOutcome {m d : ℕ} (ν : Measure Gate2) (E : Gates m d → (GQ m → Bool) → Prop) :
    ENNReal :=
  ∫⁻ g, ∑ x : GQ m → Bool, (by classical exact if E g x then ENNReal.ofReal (outProb g x) else 0)
    ∂(circuitLaw m d ν)

/-! ## The Scrooge Hypothesis (PDF p. 3) -/

/-- **The Scrooge Hypothesis for a gate law `ν` and Scrooge moments `scr`**, with threshold depth
`d*` (PDF p. 3). For every depth `d > d*` and every number of copies `k ≥ 1` there are constants
`C₀, a₀, c₀, c₁ > 0` (depending only on `d` and `k`) such that for every grid side `m` (`n = m²`),
every partition `[n] = ABC` in which `C` contains an `l_C × l_C` square, and every positive
semidefinite `k`-copy observable `O_A`, with probability at least `1 - ε` over `U_AB` and
`x_B ∼ p(x_B; U_AB)`, where `ε = C₀ n^{a₀} e^{-c₀ min(l_C, dist(A,C))}` (Eq. (5)):
1. the `k`-th moment of `E_A(U_AB, x_B)` is `ε`-close in relative error to the Scrooge moment
   `scr k O_A ρ_A` of the background state (Eq. (4));
2. `S∞(ρ_A) ≥ c₁ |∂A|`. -/
def ScroogeHypothesisFor (ν : Measure Gate2)
    (scr : ∀ {m : ℕ} {A : Finset (GQ m)} (k : ℕ),
      Matrix (Fin k → ↥A → Bool) (Fin k → ↥A → Bool) ℂ → Matrix (↥A → Bool) (↥A → Bool) ℂ → ℝ)
    (dstar : ℕ) : Prop :=
  ∀ d : ℕ, dstar < d → ∀ k : ℕ, 1 ≤ k → ∃ C0 a0 c0 c1 : ℝ, 0 < C0 ∧ 0 < a0 ∧ 0 < c0 ∧ 0 < c1 ∧
    ∀ (m : ℕ) (A B C : Finset (GQ m)), IsPartition3 A B C → ∀ lC : ℕ, ContainsSquare C lC →
    ∀ O : Matrix (Fin k → ↥A → Bool) (Fin k → ↥A → Bool) ℂ, O.PosSemidef →
      let ε : ℝ := C0 * ((m : ℝ) ^ 2) ^ a0 *
        Real.exp (-c0 * (min lC (setDist A C) : ℕ))
      ENNReal.ofReal (1 - ε) ≤ probCircuitOutcome (m := m) (d := d) ν (fun g x =>
        let ρ := backgroundState g A B C x
        |ensMoment k O (postEnsemble ν A B C g x) - scr k O ρ| ≤ ε * scr k O ρ ∧
          c1 * ((bdry A).card : ℝ) ≤ minEntropy ρ)

/-- The Scrooge moments `χ^{(k)}_{S_ρ}[O]` (Haar version). -/
def scroogeMoment {m : ℕ} {A : Finset (GQ m)} (k : ℕ)
    (O : Matrix (Fin k → ↥A → Bool) (Fin k → ↥A → Bool) ℂ)
    (ρ : Matrix (↥A → Bool) (↥A → Bool) ℂ) : ℝ :=
  ensMoment k O (scrooge ρ)

/-- The stabilizer Scrooge moments `χ^{(k)}_{D_ρ}[O]` (Clifford version). -/
def stabScroogeMoment {m : ℕ} {A : Finset (GQ m)} (k : ℕ)
    (O : Matrix (Fin k → ↥A → Bool) (Fin k → ↥A → Bool) ℂ)
    (ρ : Matrix (↥A → Bool) (↥A → Bool) ℂ) : ℝ :=
  ensExp (stabScrooge ρ) (projMoment k O)

/-- **The Scrooge Hypothesis, Haar version** (PDF p. 3): every two-qubit gate is Haar random and
the Scrooge ensemble is `S_ρ`. "There is a `d* = O(1)` such that …" is
`∃ dstar, ScroogeHypothesisHaar dstar`. -/
def ScroogeHypothesisHaar (dstar : ℕ) : Prop :=
  ScroogeHypothesisFor haarGateLaw (fun k O ρ => scroogeMoment k O ρ) dstar

/-- **The Scrooge Hypothesis, Clifford version** (PDF p. 3, "resp. Clifford random", "resp.
`D_ρ`"): every two-qubit gate is a uniformly random Clifford and the Scrooge ensemble is the
stabilizer Scrooge distribution `D_ρ`. -/
def ScroogeHypothesisClifford (dstar : ℕ) : Prop :=
  ScroogeHypothesisFor cliffordGateLaw (fun k O ρ => stabScroogeMoment k O ρ) dstar

end ScroogeSRQC.Main


