-- Prove2me | Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
-- name    : FTOneShotEnt_Noise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:22.839566+00:00
-- url     : https://prove2.me/theorems/e07646a9-5d26-5cbd-a84d-9d63043eee3b
-- title:
--   Local stochastic (Pauli) noise, combs, the relation $\tilde C \gtrsim_{(\Lambda,\lambda)} C$, robust implementations and the thresholds $p_0$
-- statement:
--   The noise models and the comparison notions of the paper.
--
--   **Local stochastic Pauli noise (Definition 2.4.1).** Stochastic Pauli noise on a depth-$D$ circuit on the qubits $V$ is a random Pauli fault $F$ on the wires $W_C=[D]\times V$, with an arbitrary joint distribution. It is local of strength $p$, written $F\sim\mathcal N^{\mathsf P}_C(p)$, if
--   $$\Pr\big[W\subseteq\operatorname{supp}F\big]\le p^{|W|}\qquad\text{for every } W\subseteq W_C .$$
--   A random $n$-qubit Pauli string is local stochastic of strength $p$ if it is so as a fault supported on one layer of wires.
--
--   **The relation $\gtrsim$ (Definition 5.2.1).** $\tilde C\gtrsim_{(\Lambda,\lambda)}C$ if $\Lambda,\lambda>0$ and for every $\tilde p\in[0,1]$ and every $\tilde F\sim\mathcal N^{\mathsf P}_{\tilde C}(\tilde p)$ there is $F\sim\mathcal N^{\mathsf P}_C(\Lambda\tilde p^{\lambda})$ on the same probability space with $F\bowtie C=\tilde F\bowtie\tilde C$ for every realization. When $\tilde C$ has more qubits than $C$ (Section 7.1), the extra qubits start in $|0\rangle$ and are traced out.
--
--   **Robust implementations (Definition 4.1.1).** $C_{\rm FT}$ (same numbers of input and output qubits as $C$) is an $f$-robust implementation of $C$ under local stochastic Pauli noise if for every $p\in[0,1]$ and every $F\sim\mathcal N^{\mathsf P}_{C_{\rm FT}}(p)$,
--   $$\Pr\big[F\bowtie C_{\rm FT}\neq C\big]\le f(p),$$
--   the comparison being between CPTP maps from the input to the output qubits. $C_{\rm FT}$ implements $C$ except with probability $\varepsilon$ under noise of strength $p\le p_0$ if this probability is at most $\varepsilon$ for every $p\in[0,\min\{1,p_0\}]$.
--
--   **Locations, combs and general local stochastic noise (Sections 2.5, 2.6).** The locations $\mathrm{Loc}(C)$ are the gates of all layers, wait locations included. A comb with support $F\subseteq\mathrm{Loc}(C)$ is, at every layer containing a location of $F$, a quantum channel acting on a reference system $R$ (initialized in a fixed state) and the qubits of the faulty locations of that layer; $E\bowtie C$ replaces the faulty operations by these channels and traces out $R$. The localization $E\!\restriction_L$ is $E$ if $\operatorname{supp}E\subseteq L$ and the trivial comb otherwise (Eq. (2.5)). A random comb $E$ is local stochastic noise of strength $p$ if $\Pr[F\subseteq\operatorname{supp}E]\le p^{|F|}$ for every $F\subseteq\mathrm{Loc}(C)$.
--
--   **Thresholds.** With constants $p_*,g,\Lambda,\lambda$, Eqs. (6.5) and (7.2) define
--   $$p_0(N,\varepsilon)=\min\Big\{\Big(\frac{p_*}{2\Lambda}\Big)^{1/\lambda},\Big(\frac{\varepsilon}{8Ng\Lambda}\Big)^{1/\lambda}\Big\},\qquad p_{\rm thres}(\varepsilon)=\min\Big\{\frac{\varepsilon}{26},\,p_0(1,\varepsilon/2)\Big\},$$
--   and the overheads $\Theta(\mathrm{poly}(\log1/\varepsilon,\log S))$ are measured in $x=\max\{2,\log_2(1/\varepsilon)+\log_2 S\}$.
--
--   These are the notions in which the threshold statements of Sections 4-8 are made.
--
--   **Formalization Note** A random object is a function on a probability space $(\Omega,\mu)$; a random Pauli fault is a measurable map into the finite set of faults. The defining inequality is imposed for every real $p$: for $p\in[0,1]$ it is Definition 2.4.1, and for $p\ge1$ it holds for every random fault. Probabilities of events about random combs (which do not form a finite set) are outer measures. A faulty measurement location is modelled by the comb's channel followed by the ideal measurement, which records the outcome; this realizes every faulty instrument.
-- source:
--   arXiv:2604.05870v1, Definition 2.4.1 and the product F1·F2 (pp. 16-17), Sections 2.5-2.6 (pp. 18-19, Eq. (2.5)), Definition 4.1.1 (p. 30), Definition 5.2.1 (p. 47), Eqs. (6.5) (p. 59) and (7.2) (p. 64), Theorem 8.2.1 (p_thres, p. 68), Section 4.5 (log base 2, p. 37)

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits

/-!
# Local stochastic noise, the relation `≳`, and robust implementations

Harley and König, arXiv:2604.05870v1: Definition 2.4.1 (local stochastic Pauli noise), the product
`F₁ · F₂` (p. 17), Section 2.5 (locations, combs, localization `E↾L`, Eq. (2.5)), Section 2.6
(general local stochastic noise), Definition 4.1.1 (robust implementation), Definition 5.2.1
(the relation `C̃ ≳_(Λ,λ) C`), Eq. (7.2) (the threshold `p₀^{1D,res}`).

Conventions.
* A random object is a function on a probability space `(Ω, μ)`. A random Pauli fault is a
  measurable map into the finite set of faults; probabilities of events about combs (which are
  not a finite set) are outer measures `μ s`, so no measurability is needed there.
* The defining inequality `Pr[W ⊆ supp F] ≤ p^{|W|}` is imposed for every real `p`; for
  `p ∈ [0,1]` it is the paper's definition, and for `p ≥ 1` it holds for every random fault.
-/

namespace FTOneShotEnt

open MeasureTheory Matrix

/-! ### Local stochastic Pauli noise -/

/-- Stochastic Pauli noise `F` on a depth-`D` circuit on the qubits `V` is local of strength `p`
(Definition 2.4.1): `F` is a random fault and `Pr[W ⊆ supp F] ≤ p^{|W|}` for every set `W` of
wires. -/
def IsLocalStochastic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (F : Ω → Fault D V) (p : ℝ) : Prop :=
  Measurable F ∧
    ∀ W : Finset (Fin D × V), μ {ω | W ⊆ (F ω).supp} ≤ ENNReal.ofReal (p ^ W.card)

/-- A random `n`-qubit Pauli string is local stochastic of strength `p` (it is regarded as a
fault supported on a single layer of wires). -/
def IsLocalStochasticString {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    [Fintype V] [DecidableEq V] (P : Ω → V → Pauli) (p : ℝ) : Prop :=
  IsLocalStochastic μ (fun ω (_ : Fin 1) => P ω) p

/-! ### The relation `≳` (Definition 5.2.1) -/

/-- `C̃ ≳_(Λ,λ) C` along the embedding `ι` of the qubits of `C` into those of `C̃`: `Λ, λ > 0`, and
for every `p̃ ∈ [0,1]` and local stochastic Pauli noise `F̃` of strength `p̃` on `C̃` there is local
stochastic Pauli noise `F` of strength `Λ p̃^λ` on `C` (on the same probability space) with
`F ▷◁ C = F̃ ▷◁ C̃` for every realization. The extra qubits of `C̃` start in `|0⟩` and are traced
out (Section 7.1, p. 61). -/
def GtrsimVia {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (ι : V ↪ V') (Λ lam : ℝ) (C' : Circuit V') (C : Circuit V) : Prop :=
  0 < Λ ∧ 0 < lam ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ),
      0 ≤ p → p ≤ 1 → ∀ F' : Ω → Fault C'.depth V', IsLocalStochastic μ F' p →
        ∃ F : Ω → Fault C.depth V, IsLocalStochastic μ F (Λ * p ^ lam) ∧
          ∀ ω, C.noisyChannel (F ω) = restrictChannel ι (C'.noisyChannel (F' ω))

/-- `C̃ ≳_(Λ,λ) C` for two circuits on the same qubits (Definition 5.2.1). -/
def Gtrsim {V : Type*} [Fintype V] [DecidableEq V] (Λ lam : ℝ) (C' C : Circuit V) : Prop :=
  GtrsimVia (Function.Embedding.refl V) Λ lam C' C

/-! ### Robust implementations under local stochastic Pauli noise (Definition 4.1.1) -/

/-- `C_FT` is an `f`-robust implementation of `C` under local stochastic Pauli noise
(Definition 4.1.1): for every `p ∈ [0,1]` and every local stochastic Pauli noise `F` of strength
`p` on `C_FT`, `Pr[F ▷◁ C_FT ≠ C] ≤ f(p)`, comparing CPTP maps from the input to the output
qubits. -/
def IsRobustImpl {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {Nin Nout : ℕ} (CFT : IOCircuit V' Nin Nout) (C : IOCircuit V Nin Nout) (f : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Ω → Fault CFT.circ.depth V'), IsLocalStochastic μ F p →
        μ {ω | CFT.noisyIO (F ω) ≠ C.ioChannel} ≤ ENNReal.ofReal (f p)

/-- `C_FT` implements the same functionality as `C` except with probability `ε` in the presence of
local stochastic Pauli noise of any strength `p ≤ p₀` (`p ∈ [0,1]`). -/
def ImplementsExceptWithProb {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] {Nin Nout : ℕ} (CFT : IOCircuit V' Nin Nout) (C : IOCircuit V Nin Nout)
    (p₀ ε : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≤ p₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Ω → Fault CFT.circ.depth V'), IsLocalStochastic μ F p →
        μ {ω | CFT.noisyIO (F ω) ≠ C.ioChannel} ≤ ENNReal.ofReal ε

/-! ### Locations, combs and general local stochastic noise (Sections 2.5, 2.6) -/

section Combs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The locations `Loc(C)` of a circuit: the gates of all layers (wait locations included). -/
abbrev Loc (C : Circuit V) := Σ t : Fin C.depth, Fin (C.layerAt t).length

/-- The gate at a location. -/
def Loc.gate {C : Circuit V} (ℓ : Loc C) : Gate V := (C.layerAt ℓ.1).get ℓ.2

/-- A comb (Section 2.5, Fig. 3): a set `supp` of fault locations and, for each layer, a family of
Kraus operators `W t κ`, `κ ∈ Fin (k+1)`, acting on a reference system `R = ℂ^{r+1}` (initialized
in its basis state `0`) and the qubits. At a layer containing fault locations, the channel
`ρ ↦ Σ_κ W t κ ρ (W t κ)†` replaces the operations at these locations (a faulty measurement is
modelled by this channel followed by the ideal measurement, which records its outcome). -/
structure Comb (C : Circuit V) where
  r : ℕ
  k : ℕ
  supp : Finset (Loc C)
  W : Fin C.depth → Fin (k + 1) →
    Matrix (Fin (r + 1) × (V → Fin 2)) (Fin (r + 1) × (V → Fin 2)) ℂ

namespace Comb

variable {C : Circuit V}

/-- The qubits acted on by the fault locations of the comb in layer `t`. -/
def faultyQubits (E : Comb C) (t : Fin C.depth) : Finset V :=
  (E.supp.filter fun ℓ => ℓ.1 = t).biUnion fun ℓ => ℓ.gate.support

/-- Layer `t` contains a fault location. -/
def IsFaultyLayer (E : Comb C) (t : Fin C.depth) : Prop := ∃ ℓ ∈ E.supp, ℓ.1 = t

/-- `A` acts on the reference system and the qubits `S` only. -/
def SupportedWithRef {R : Type*} (S : Finset V) (A : Matrix (R × (V → Fin 2)) (R × (V → Fin 2)) ℂ) :
    Prop :=
  ∃ B : Matrix (R × (S → Fin 2)) (R × (S → Fin 2)) ℂ, ∀ a i b j,
    A (a, i) (b, j) =
      if (∀ v, v ∉ S → i v = j v) then B (a, fun v => i v.1) (b, fun v => j v.1) else 0

/-- A valid comb: at every faulty layer the Kraus family is trace preserving and acts only on the
reference system and the qubits of the fault locations of that layer. -/
def IsValid (E : Comb C) : Prop :=
  ∀ t : Fin C.depth, E.IsFaultyLayer t →
    (∑ κ, (E.W t κ)ᴴ * E.W t κ = 1) ∧ ∀ κ, SupportedWithRef (E.faultyQubits t) (E.W t κ)

/-- The trivial comb (empty support), with `I ▷◁ C = C`. -/
def trivial (C : Circuit V) : Comb C where
  r := 0
  k := 0
  supp := ∅
  W := fun _ _ => 1

/-- The localization `E↾L` (Eq. (2.5)): `E` if its support lies in `L`, the trivial comb
otherwise. -/
def restrict (E : Comb C) (L : Finset (Loc C)) : Comb C :=
  if E.supp ⊆ L then E else Comb.trivial C

/-- `I_R ⊗ A`. -/
def liftRef (r : ℕ) (A : Op V) : Matrix (Fin (r + 1) × (V → Fin 2)) (Fin (r + 1) × (V → Fin 2)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0

/-- The Kraus operator of the operations at a fault location (applied after the comb's channel):
the ideal measurement projector for a measurement location (recording its outcome), the
identity otherwise (for a preparation location, with reset bit `0`). -/
noncomputable def faultyKraus (x : Record) (y : V → Fin 2) : Gate V → Op V
  | Gate.meas q l => onQubit q (ketbra (x l) (x l))
  | Gate.prep q => if y q = 0 then 1 else 0
  | _ => 1

/-- The Kraus operator of layer `t` of `E ▷◁ C` on the record `x`, the reset bits `y` of the layer
and the comb index `κ`. -/
noncomputable def layerKraus (E : Comb C) (t : Fin C.depth) (x : Record) (y : V → Fin 2)
    (κ : Fin (E.k + 1)) :
    Matrix (Fin (E.r + 1) × (V → Fin 2)) (Fin (E.r + 1) × (V → Fin 2)) ℂ := by
  classical
  exact
    if E.IsFaultyLayer t then
      liftRef E.r (((List.finRange (C.layerAt t).length).map fun i =>
          if (⟨t, i⟩ : Loc C) ∈ E.supp then faultyKraus x y ((C.layerAt t).get i)
          else ((C.layerAt t).get i).kraus x y).prod) * E.W t κ
    else if κ = 0 then liftRef E.r (FTOneShotEnt.layerKraus (C.layerAt t) x y) else 0

/-- The noisy execution `E ▷◁ C` of a comb as a CPTP map on all qubits (Section 2.5): the
reference system starts in its basis state `0` and is traced out; the measurement record, the
reset bits and the comb's Kraus indices are summed over. -/
noncomputable def noisyChannel (E : Comb C) (ρ : Op V) : Op V := by
  classical
  exact ∑ x : C.measLabels → Fin 2, ∑ y : Fin C.depth → V → Fin 2,
    ∑ κ : Fin C.depth → Fin (E.k + 1),
    if (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) then
      (let K := ((List.finRange C.depth).map fun t =>
        E.layerKraus t (C.extLabels x) (y t) (κ t)).reverse.prod
      let σ : Matrix (Fin (E.r + 1) × (V → Fin 2)) (Fin (E.r + 1) × (V → Fin 2)) ℂ :=
        Matrix.of fun p q => if p.1 = 0 ∧ q.1 = 0 then ρ p.2 q.2 else 0
      Matrix.of fun i j => ∑ a, (K * σ * Kᴴ) (a, i) (a, j))
    else 0

end Comb

/-- A random comb is local stochastic noise of strength `p` on `C` (Section 2.6): every
realization is a valid comb and `Pr[F ⊆ supp E] ≤ p^{|F|}` for every set `F` of locations. -/
def IsLocalStochasticComb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {C : Circuit V}
    (E : Ω → Comb C) (p : ℝ) : Prop :=
  (∀ ω, (E ω).IsValid) ∧
    ∀ F : Finset (Loc C), μ {ω | F ⊆ (E ω).supp} ≤ ENNReal.ofReal (p ^ F.card)

/-- The noisy execution of a comb on a circuit with input and output. -/
noncomputable def combNoisyIO {Nin Nout : ℕ} (C : IOCircuit V Nin Nout) (E : Comb C.circ) :
    Op (Fin Nin) → Op (Fin Nout) :=
  fun ρ => ptraceTo C.out (E.noisyChannel (embedState C.inp ρ))

end Combs

/-! ### Thresholds and overhead -/

/-- The argument of the polylogarithmic overheads `Θ(poly(log 1/ε, log S))`:
`x = max{2, log₂(1/ε) + log₂ S}`. -/
noncomputable def polyArg (ε : ℝ) (S : ℕ) : ℝ := max 2 (Real.logb 2 (1 / ε) + Real.logb 2 S)

/-- The threshold of Eq. (6.5)/(7.2):
`p₀(N, ε) = min{(p*/(2Λ))^{1/λ}, (ε/(8NgΛ))^{1/λ}}`. -/
noncomputable def thresholdFn (pstar g Λ lam : ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  min ((pstar / (2 * Λ)) ^ (1 / lam)) ((ε / (8 * N * g * Λ)) ^ (1 / lam))

/-- The threshold `p_thres(ε) = min{ε/26, p₀^{1D,res}(1, ε/2)}` of Theorem 8.2.1. -/
noncomputable def pThres (pstar g Λ lam ε : ℝ) : ℝ :=
  min (ε / 26) (thresholdFn pstar g Λ lam 1 (ε / 2))

end FTOneShotEnt


