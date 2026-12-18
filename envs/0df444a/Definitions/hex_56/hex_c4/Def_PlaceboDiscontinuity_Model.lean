-- Prove2me | Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
-- name    : PlaceboDiscontinuity_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:00.111768+00:00
-- url     : https://prove2.me/theorems/56c48aa6-b84a-55c6-af8f-fc5f020d3939
-- title:
--   Placebo discontinuity model: pointwise conditional laws, τ₀, Assumptions 1-6, B.1-B.2, C.1-C.3, Definition 1
-- statement:
--   The structural placebo-discontinuity model of Section 3: $Y=Y(A,D,Z,U,\eta_y)$, $W=W(A,D,Z,U,\eta_w)$, $A=A(D,Z,U,\eta_a)$ with binary treatment $A$, running variable $D$, cutoff $d^*$, confounder $U$, placebo treatment $Z$ and placebo outcome $W$, together with a pointwise family of conditional laws (the law of $U$ given $D=d$ for every $d$, including $d^*$; of $Z$ given $(D,U)$; of $U$ given $(D,Z)$; of the noise given $(D,Z,U)$), coherent and with $P(u\mid d,z)\ll P(u\mid d)$. It defines the conditional laws and expectations of the observed variables, the target $\tau_0=E[Y(1,D,U,\eta_y)-Y(0,D,U,\eta_y)\mid D=d^*]$, the neighbourhoods $\mathcal D_\pm(\epsilon)$, the placebo support $\mathcal Z(\epsilon)$, the independences of Lemmas 1, B.1, C.1, Assumptions 1-6 (pointwise readings; Assumption 4 continuous on $\mathcal D(\epsilon)\cup\{d^*\}$), the sharp design (Definition 1), confounding bridges and their observed-data versions, Assumptions B.1-B.2 (read at the cutoff) and C.1-C.3.
-- source:
--   arXiv:2507.12693v2, Section 3 (pp. 8-19), Assumptions 1-6, Definition 1, Appendices B-C (pp. 39-47)

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-!
# The placebo discontinuity model (Singh–Stewart, arXiv:2507.12693v2, Section 3, pp. 8-19;
Appendices B-C, pp. 39-47)

**Formalization Note.** The paper conditions on the running variable *at a point*
(`D = d`, including `d = d*`), with conditional laws given by densities that may jump at `d*`
(p. 9, Assumption 2c).  Mathlib's conditional expectation is only defined almost everywhere and
says nothing at a single point, so the model is a *pointwise* family of conditional laws:

* `lawU d`        — the law of `U` given `D = d` (every real `d`, the cutoff included);
* `zGivenDU (d,u)` — the law of `Z` given `D = d, U = u`;
* `uGivenDZ (d,z)` — the law of `U` given `D = d, Z = z`;
* `noise (d,z,u)`  — the law of the idiosyncratic noise `(η_y, η_w, η_a)` given `D = d, Z = z, U = u`.

The two disintegrations of the joint law of `(U, Z)` given `D = d` agree for **every** `d`
(`coherent`), and each `uGivenDZ (d,z)` is absolutely continuous with respect to `lawU d`
(`bayes_ac`), as the Bayes formula `f(u|d,z) = f(z|d,u) f(u|d) / f(z|d)` gives for the paper's
densities.  Observed variables are the structural maps of p. 9 evaluated at the treatment
`A = A(D,Z,U,η_a)`; Assumption 2a (causal consistency) therefore holds by construction.
The treatment is binary (`A_binary`), as `τ₀` and the proof of Lemma 2 (p. 35) presuppose.
`Yr a d u η_y` is the potential outcome `Y(a, d, U, η_y)` of p. 8, in which `τ₀` is defined.
All maps are measurable (random variables). -/

/-- The left, right and two-sided punctured neighbourhoods of the cutoff (p. 9). -/
def Dminus (dstar ε : ℝ) : Set ℝ := Ioo (dstar - ε) dstar
/-- `D₊(ε) = (d*, d* + ε)`. -/
def Dplus (dstar ε : ℝ) : Set ℝ := Ioo dstar (dstar + ε)
/-- `D(ε) = D₋(ε) ∪ D₊(ε)` (the cutoff itself is excluded). -/
def Dnbhd (dstar ε : ℝ) : Set ℝ := Dminus dstar ε ∪ Dplus dstar ε

/-- The structural placebo-discontinuity model with its pointwise family of conditional laws.
`𝒵` carries the placebo treatment, `𝒰` the confounder, `𝒲` the placebo outcome, and
`Hy, Hw, Ha` the noises `η_y, η_w, η_a`. -/
structure Model (𝒵 𝒰 𝒲 Hy Hw Ha : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha] where
  /-- the cutoff `d*` -/
  dstar : ℝ
  /-- `Y(a, d, z, u, η_y)` (p. 9) -/
  Y : ℝ → ℝ → 𝒵 → 𝒰 → Hy → ℝ
  /-- `W(a, d, z, u, η_w)` (p. 9) -/
  W : ℝ → ℝ → 𝒵 → 𝒰 → Hw → 𝒲
  /-- `A(d, z, u, η_a)` (p. 9) -/
  A : ℝ → 𝒵 → 𝒰 → Ha → ℝ
  /-- `Y(a, d, u, η_y)`, the potential outcome of p. 8 in which `τ₀` is defined -/
  Yr : ℝ → ℝ → 𝒰 → Hy → ℝ
  measurable_Y : ∀ a d, Measurable (fun p : 𝒵 × 𝒰 × Hy => Y a d p.1 p.2.1 p.2.2)
  measurable_W : ∀ a d, Measurable (fun p : 𝒵 × 𝒰 × Hw => W a d p.1 p.2.1 p.2.2)
  measurable_A : ∀ d, Measurable (fun p : 𝒵 × 𝒰 × Ha => A d p.1 p.2.1 p.2.2)
  measurable_Yr : ∀ a d, Measurable (fun p : 𝒰 × Hy => Yr a d p.1 p.2)
  /-- the treatment is binary -/
  A_binary : ∀ d z u η, A d z u η = 0 ∨ A d z u η = 1
  /-- law of `U` given `D = d` -/
  lawU : Kernel ℝ 𝒰
  /-- law of `Z` given `D = d, U = u` -/
  zGivenDU : Kernel (ℝ × 𝒰) 𝒵
  /-- law of `U` given `D = d, Z = z` -/
  uGivenDZ : Kernel (ℝ × 𝒵) 𝒰
  /-- law of `(η_y, η_w, η_a)` given `D = d, Z = z, U = u` -/
  noise : Kernel (ℝ × 𝒵 × 𝒰) (Hy × Hw × Ha)
  [lawU_markov : IsMarkovKernel lawU]
  [zGivenDU_markov : IsMarkovKernel zGivenDU]
  [uGivenDZ_markov : IsMarkovKernel uGivenDZ]
  [noise_markov : IsMarkovKernel noise]
  /-- both disintegrations of the law of `(Z, U)` given `D = d` agree, for every `d` -/
  coherent : ∀ d : ℝ,
    (lawU d).bind (fun u => (zGivenDU (d, u)).map (fun z => (z, u))) =
      ((lawU d).bind (fun u => zGivenDU (d, u))).bind
        (fun z => (uGivenDZ (d, z)).map (fun u => (z, u)))
  /-- Bayes: the law of `U` given `D = d, Z = z` is absolutely continuous w.r.t. that given
  `D = d` -/
  bayes_ac : ∀ d z, uGivenDZ (d, z) ≪ lawU d

attribute [instance] Model.lawU_markov Model.zGivenDU_markov Model.uGivenDZ_markov
  Model.noise_markov

namespace Model

variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
  [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
  (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)

/-! ## Observed variables and conditional laws -/

/-- The observed treatment `A = A(d, z, u, η_a)`. -/
def Aof (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) : ℝ := M.A d z u η.2.2
/-- The observed outcome `Y = Y(A, d, z, u, η_y)`. -/
def Yof (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) : ℝ := M.Y (M.Aof d z u η) d z u η.1
/-- The observed placebo outcome `W = W(A, d, z, u, η_w)`. -/
def Wof (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) : 𝒲 := M.W (M.Aof d z u η) d z u η.2.1

/-- Law of `(U, Z, η)` given `D = d` (on `𝒰 × 𝒵 × noise`). -/
noncomputable def lawD (d : ℝ) : Measure (𝒰 × 𝒵 × (Hy × Hw × Ha)) :=
  (M.lawU d).bind fun u => (M.zGivenDU (d, u)).bind fun z =>
    (M.noise (d, z, u)).map fun η => (u, z, η)

/-- Law of `(Z, η)` given `D = d, U = u`. -/
noncomputable def lawDU (d : ℝ) (u : 𝒰) : Measure (𝒵 × (Hy × Hw × Ha)) :=
  (M.zGivenDU (d, u)).bind fun z => (M.noise (d, z, u)).map fun η => (z, η)

/-- Law of `(U, η)` given `D = d, Z = z`. -/
noncomputable def lawDZ (d : ℝ) (z : 𝒵) : Measure (𝒰 × (Hy × Hw × Ha)) :=
  (M.uGivenDZ (d, z)).bind fun u => (M.noise (d, z, u)).map fun η => (u, η)

/-- `P(Y ∈ · | D = d, Z = z, U = u)`. -/
noncomputable def lawY_DZU (d : ℝ) (z : 𝒵) (u : 𝒰) : Measure ℝ :=
  (M.noise (d, z, u)).map (M.Yof d z u)
/-- `P(W ∈ · | D = d, Z = z, U = u)`. -/
noncomputable def lawW_DZU (d : ℝ) (z : 𝒵) (u : 𝒰) : Measure 𝒲 :=
  (M.noise (d, z, u)).map (M.Wof d z u)
/-- `P((A, Y) ∈ · | D = d, Z = z, U = u)`. -/
noncomputable def lawAY_DZU (d : ℝ) (z : 𝒵) (u : 𝒰) : Measure (ℝ × ℝ) :=
  (M.noise (d, z, u)).map fun η => (M.Aof d z u η, M.Yof d z u η)

/-- `P(Y ∈ · | D = d, U = u)`. -/
noncomputable def lawY_DU (d : ℝ) (u : 𝒰) : Measure ℝ :=
  (M.lawDU d u).map fun p => M.Yof d p.1 u p.2
/-- `P(W ∈ · | D = d, U = u)`. -/
noncomputable def lawW_DU (d : ℝ) (u : 𝒰) : Measure 𝒲 :=
  (M.lawDU d u).map fun p => M.Wof d p.1 u p.2
/-- `P(A ∈ · | D = d, U = u)`. -/
noncomputable def lawA_DU (d : ℝ) (u : 𝒰) : Measure ℝ :=
  (M.lawDU d u).map fun p => M.Aof d p.1 u p.2
/-- `P((A, Y) ∈ · | D = d, U = u)`. -/
noncomputable def lawAY_DU (d : ℝ) (u : 𝒰) : Measure (ℝ × ℝ) :=
  (M.lawDU d u).map fun p => (M.Aof d p.1 u p.2, M.Yof d p.1 u p.2)

/-- `P(Y ∈ · | D = d, Z = z)`. -/
noncomputable def lawY_DZ (d : ℝ) (z : 𝒵) : Measure ℝ :=
  (M.lawDZ d z).map fun p => M.Yof d z p.1 p.2
/-- `P(W ∈ · | D = d, Z = z)`. -/
noncomputable def lawW_DZ (d : ℝ) (z : 𝒵) : Measure 𝒲 :=
  (M.lawDZ d z).map fun p => M.Wof d z p.1 p.2

/-- `P(W ∈ · | D = d)`. -/
noncomputable def lawW_D (d : ℝ) : Measure 𝒲 :=
  (M.lawD d).map fun p => M.Wof d p.2.1 p.1 p.2.2
/-- `P(A ∈ · | D = d)`. -/
noncomputable def lawA_D (d : ℝ) : Measure ℝ :=
  (M.lawD d).map fun p => M.Aof d p.2.1 p.1 p.2.2

/-- `E[Y | D = d, U = u]`. -/
noncomputable def EY_DU (d : ℝ) (u : 𝒰) : ℝ := ∫ p, M.Yof d p.1 u p.2 ∂(M.lawDU d u)
/-- `E[A | D = d, U = u]`. -/
noncomputable def EA_DU (d : ℝ) (u : 𝒰) : ℝ := ∫ p, M.Aof d p.1 u p.2 ∂(M.lawDU d u)
/-- `E[Y | D = d, Z = z]`. -/
noncomputable def EY_DZ (d : ℝ) (z : 𝒵) : ℝ := ∫ p, M.Yof d z p.1 p.2 ∂(M.lawDZ d z)
/-- `E[A | D = d]`. -/
noncomputable def EA_D (d : ℝ) : ℝ := ∫ p, M.Aof d p.2.1 p.1 p.2.2 ∂(M.lawD d)
/-- `E[Y(a, D, U, η_y) | D = d, U = u]` (the potential-outcome regression of Assumption 4). -/
noncomputable def EYr_DU (a d : ℝ) (u : 𝒰) : ℝ := ∫ p, M.Yr a d u p.2.1 ∂(M.lawDU d u)

/-- The target parameter `τ₀ = E[Y(1, D, U, η_y) − Y(0, D, U, η_y) | D = d*]` (p. 8). -/
noncomputable def tau0 : ℝ :=
  ∫ p, (M.Yr 1 M.dstar p.1 p.2.2.1 - M.Yr 0 M.dstar p.1 p.2.2.1) ∂(M.lawD M.dstar)

/-- The one-sided jump `lim_{ε↓0} (E[A | D = d* + ε] − E[A | D = d* − ε])` (the denominator of
Lemma 2 and Theorem 1; Lean's `limUnder`, existence is asserted separately). -/
noncomputable def jumpA : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun e => M.EA_D (M.dstar + e) - M.EA_D (M.dstar - e)

/-- The `U`-conditional outcome jump `lim_{ε↓0} (E[Y | D = d* + ε, U = u] − E[Y | D = d* − ε, U = u])`. -/
noncomputable def jumpY_U (u : 𝒰) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u

/-- The `U`-conditional treatment jump `lim_{ε↓0} (E[A | D = d* + ε, U = u] − E[A | D = d* − ε, U = u])`. -/
noncomputable def jumpA_U (u : 𝒰) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun e => M.EA_DU (M.dstar + e) u - M.EA_DU (M.dstar - e) u

/-! ## The placebo support `Z(ε)` and the independences of Lemmas 1, B.1, C.1 -/

/-- `Z(ε)` with `P(Z ∈ Z(ε) | D ∈ D(ε)) = 1` (p. 10), read pointwise: for every `d ∈ D(ε)` and
every `u`, the law of `Z` given `D = d, U = u` is carried by `Z(ε)`. -/
def IsPlaceboSupport (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  MeasurableSet Zε ∧ ∀ d ∈ Dnbhd M.dstar ε, ∀ u, M.zGivenDU (d, u) Zεᶜ = 0

/-- Lemma 1a / B.1a: `Y ⫫ Z | D, U` on `D(ε) × Z(ε)`, i.e. the law of `Y` given
`D = d, Z = z, U = u` is the law of `Y` given `D = d, U = u`. -/
def YIndepZ (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, M.lawY_DZU d z u = M.lawY_DU d u

/-- Lemma 1b: `W ⫫ (D, Z) | U` on `D(ε) × Z(ε)`: one law `ν u` of `W` given `U = u` is the law of
`W` given `D = d, Z = z, U = u` for every `d ∈ D(ε)`, `z ∈ Z(ε)`. -/
def WIndepDZ (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∃ ν : 𝒰 → Measure 𝒲, ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, M.lawW_DZU d z u = ν u

/-- Lemma B.1b: `W ⫫ Z | D, U` on `D(ε) × Z(ε)`. -/
def WIndepZ (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, M.lawW_DZU d z u = M.lawW_DU d u

/-- Lemma 1c: `A ⫫ U | D` on `D(ε)`: the law of `A` given `D = d, U = u` is that given `D = d`. -/
def AIndepU (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ u, M.lawA_DU d u = M.lawA_D d

/-- Lemma C.1a: `(A, Y) ⫫ Z | D, U` on `D(ε) × Z(ε)`. -/
def AYIndepZ (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, M.lawAY_DZU d z u = M.lawAY_DU d u

/-! ## Assumptions 1-6 and Definition 1 -/

/-- Assumption 1 (RDD, p. 10): the one-sided limits of `E[A | D = d* ∓ ε]` exist and are unequal. -/
def Assumption1 : Prop :=
  ∃ am ap : ℝ, Tendsto (fun e => M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 am) ∧
    Tendsto (fun e => M.EA_D (M.dstar + e)) (𝓝[>] 0) (𝓝 ap) ∧ am ≠ ap

/-- Definition 1 (sharp design, p. 10): there is no `η_a` — `A` is fully determined by `D` — and
`E[A | D = d* − ε̃] = 0`, `E[A | D = d* + ε̃] = 1` for every `ε̃ ∈ D₊(ε) − d* = (0, ε)`. -/
def IsSharp (ε : ℝ) : Prop :=
  (∃ a : ℝ → ℝ, ∀ d z u η, M.A d z u η = a d) ∧
    ∀ e ∈ Ioo (0 : ℝ) ε, M.EA_D (M.dstar - e) = 0 ∧ M.EA_D (M.dstar + e) = 1

/-- Overlap (Assumption 2c), read on the confounder: for every `d ∈ D(ε)` the law of `U` given
`D = d` and the law of `U` given `D = d*` are mutually absolutely continuous (the densities
`f(u | d)` are positive wherever `f(u) > 0`, in a neighbourhood of `d*` including `d*`, p. 9). -/
def Overlap (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, M.lawU d ≪ M.lawU M.dstar ∧ M.lawU M.dstar ≪ M.lawU d

/-- Exclusion (Assumption 2d), pointwise in `(d, z, u)` and almost surely in the noise:
`Y(a,d,z,U,η_y) = Y(a,d,U,η_y)`, `W(a,d,z,U,η_w) = W(U,η_w)`, `A(d,z,U,η_a) = A(d,η_a)`. -/
def Exclusion (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  (∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, ∀ a ∈ ({0, 1} : Set ℝ),
      ∀ᵐ η ∂(M.noise (d, z, u)), M.Y a d z u η.1 = M.Yr a d u η.1) ∧
  (∃ Wr : 𝒰 → Hw → 𝒲, Measurable (fun p : 𝒰 × Hw => Wr p.1 p.2) ∧
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, ∀ a ∈ ({0, 1} : Set ℝ),
      ∀ᵐ η ∂(M.noise (d, z, u)), M.W a d z u η.2.1 = Wr u η.2.1) ∧
  (∃ Ar : ℝ → Ha → ℝ, (∀ d, Measurable (Ar d)) ∧
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      ∀ᵐ η ∂(M.noise (d, z, u)), M.A d z u η.2.2 = Ar d η.2.2)

/-- Assumption 2 (placebo variables, p. 10) for the standing `ε` and `Z(ε)`.
(a) causal consistency holds by construction of the observed variables;
(b) `Z ⫫ (η_y, η_a) | U, D` and `η_w ⫫ (D, Z) | U`, pointwise on `D(ε) × Z(ε)`;
(c) overlap (`Overlap`); (d) exclusion (`Exclusion`). -/
def Assumption2 (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  (∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2))) ∧
  (∃ ν : 𝒰 → Measure Hw, ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = ν u) ∧
  M.Overlap ε ∧ M.Exclusion ε Zε

/-- Assumption 3 (p. 11): `η_a ⫫ (η_y, U) | D = d` for every `d ∈ D(ε)`, pointwise in `u`: the law
of `(η_y, η_a)` given `D = d, U = u` is the product of the law of `η_y` given `D = d, U = u` and
the law of `η_a` given `D = d`. -/
def Assumption3 (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ u,
    (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)) =
      ((M.lawDU d u).map (fun p => p.2.1)).prod ((M.lawD d).map (fun p => p.2.2.2.2))

/-- Assumption 4 (continuity, p. 14), read at the cutoff: for `a ∈ {0, 1}` and every `u`,
`d ↦ E[Y(a, D, U, η_y) | D = d, U = u]` is continuous on `D(ε) ∪ {d*}` (Remark 1, Figure 2:
"continuous at the cutoff"); the expectations exist (the potential outcomes are integrable
given `D = d, U = u` for these `d`, and `Y(1) − Y(0)` given `D = d*`, so that `τ₀` exists). -/
def Assumption4 (ε : ℝ) : Prop :=
  (∀ a ∈ ({0, 1} : Set ℝ), ∀ u, ContinuousOn (fun d => M.EYr_DU a d u)
      (Dnbhd M.dstar ε ∪ {M.dstar})) ∧
  (∀ a ∈ ({0, 1} : Set ℝ), ∀ d ∈ Dnbhd M.dstar ε ∪ {M.dstar}, ∀ u,
      Integrable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yr a d u p.2.1) (M.lawDU d u)) ∧
  Integrable (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) =>
      M.Yr 1 M.dstar p.1 p.2.2.1 - M.Yr 0 M.dstar p.1 p.2.2.1) (M.lawD M.dstar)

/-- A right confounding bridge (Assumption 5, p. 15): a measurable `h₊(t, w)`, bounded for
`t ∈ (0, ε)`, with `E[Y | D = d, U] = ∫ h₊(d − d*, w) dP(w | D = d, U)` almost surely (under the
law of `U` given `D = d`) for every `d ∈ D₊(ε)`. -/
def IsBridgePlus (ε : ℝ) (h : ℝ → 𝒲 → ℝ) : Prop :=
  Measurable (fun p : ℝ × 𝒲 => h p.1 p.2) ∧ (∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) ε, ∀ w, |h t w| ≤ C) ∧
  ∀ d ∈ Dplus M.dstar ε, ∀ᵐ u ∂(M.lawU d),
    M.EY_DU d u = ∫ w, h (d - M.dstar) w ∂(M.lawW_DU d u)

/-- A left confounding bridge (Assumption 5): as `IsBridgePlus` with `t ∈ (−ε, 0)`, `d ∈ D₋(ε)`. -/
def IsBridgeMinus (ε : ℝ) (h : ℝ → 𝒲 → ℝ) : Prop :=
  Measurable (fun p : ℝ × 𝒲 => h p.1 p.2) ∧ (∃ C : ℝ, ∀ t ∈ Ioo (-ε) 0, ∀ w, |h t w| ≤ C) ∧
  ∀ d ∈ Dminus M.dstar ε, ∀ᵐ u ∂(M.lawU d),
    M.EY_DU d u = ∫ w, h (d - M.dstar) w ∂(M.lawW_DU d u)

/-- Assumption 5 (confounding bridge): bounded solutions exist on both sides. -/
def Assumption5 (ε : ℝ) : Prop :=
  (∃ h, M.IsBridgePlus ε h) ∧ ∃ h, M.IsBridgeMinus ε h

/-- An observed-data right bridge (the equation of Lemma 3 / Lemma 4, pp. 17-18), in the bounded
measurable class of Assumption 5: `E[Y | D = d, Z = z] = ∫ h₊(d − d*, w) dP(w | D = d, Z = z)` for
every `d ∈ D₊(ε)`, `z ∈ Z(ε)`. -/
def IsObsBridgePlus (ε : ℝ) (Zε : Set 𝒵) (h : ℝ → 𝒲 → ℝ) : Prop :=
  Measurable (fun p : ℝ × 𝒲 => h p.1 p.2) ∧ (∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) ε, ∀ w, |h t w| ≤ C) ∧
  ∀ d ∈ Dplus M.dstar ε, ∀ z ∈ Zε, M.EY_DZ d z = ∫ w, h (d - M.dstar) w ∂(M.lawW_DZ d z)

/-- An observed-data left bridge. -/
def IsObsBridgeMinus (ε : ℝ) (Zε : Set 𝒵) (h : ℝ → 𝒲 → ℝ) : Prop :=
  Measurable (fun p : ℝ × 𝒲 => h p.1 p.2) ∧ (∃ C : ℝ, ∀ t ∈ Ioo (-ε) 0, ∀ w, |h t w| ≤ C) ∧
  ∀ d ∈ Dminus M.dstar ε, ∀ z ∈ Zε, M.EY_DZ d z = ∫ w, h (d - M.dstar) w ∂(M.lawW_DZ d z)

/-- Assumption 6 (completeness, p. 17), with the quantifier over `z` inside: for every
`d ∈ D(ε)` and measurable `f`, if `E[f(U) | D = d, Z = z] = 0` for every `z ∈ Z(ε)` then
`f(U) = 0` almost surely (given `D = d`).  (The converse direction is automatic.) -/
def Assumption6 (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ f : 𝒰 → ℝ, Measurable f →
    (∀ z ∈ Zε, Integrable f (M.uGivenDZ (d, z)) ∧ ∫ u, f u ∂(M.uGivenDZ (d, z)) = 0) →
      f =ᵐ[M.lawU d] 0

/-- The conditional expectations `E[Y | D = d, Z = z]` exist on `D(ε) × Z(ε)` (the outcome is
integrable given `D = d, Z = z`); presupposed by Lemmas 3-4 and the identification clauses. -/
def ObsIntegrable (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε,
    Integrable (fun p : 𝒰 × (Hy × Hw × Ha) => M.Yof d z p.1 p.2) (M.lawDZ d z)

/-- The placebo outcome's law given `U` at the cutoff (used at `d' = d*` in step 1 of the proof of
Theorem 1, p. 38): for every `d ∈ D(ε)`, `P(W | D = d*, U = u) = P(W | D = d, U = u)` for almost
every `u` (given `D = d*`). -/
def PlaceboOutcomeAtCutoff (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ᵐ u ∂(M.lawU M.dstar), M.lawW_DU M.dstar u = M.lawW_DU d u

/-! ## Appendices B and C -/

/-- Assumption B.1 (p. 40): as Assumption 2 with (b) replaced by `Z ⫫ (η_y, η_a, η_w) | U, D`. -/
def AssumptionB1 (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  (∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      M.noise (d, z, u) = (M.lawDU d u).map (fun p => p.2)) ∧
  M.Overlap ε ∧ M.Exclusion ε Zε

/-- Assumption B.2 (p. 41), read at the cutoff with the bridges extended (boundedly) to `t = 0`,
where Theorem B.1 evaluates them: `h₊(0, ·)`, `h₋(0, ·)` are bounded, and for every `u`,
`d ↦ E[h₊(d − d*, W) | D = d, U = u]` is continuous on `D₊(ε) ∪ {d*}` and
`d ↦ E[h₋(d − d*, W) | D = d, U = u]` on `D₋(ε) ∪ {d*}`. -/
def AssumptionB2 (ε : ℝ) (hp hm : ℝ → 𝒲 → ℝ) : Prop :=
  (∃ C : ℝ, ∀ w, |hp 0 w| ≤ C ∧ |hm 0 w| ≤ C) ∧
  (∀ u, ContinuousOn (fun d => ∫ w, hp (d - M.dstar) w ∂(M.lawW_DU d u))
      (Dplus M.dstar ε ∪ {M.dstar})) ∧
  (∀ u, ContinuousOn (fun d => ∫ w, hm (d - M.dstar) w ∂(M.lawW_DU d u))
      (Dminus M.dstar ε ∪ {M.dstar}))

/-- Assumption C.1 (p. 44): for every `u`, the one-sided limits of `E[A | D = d* ∓ ε, U = u]` exist. -/
def AssumptionC1 : Prop :=
  ∀ u, (∃ am, Tendsto (fun e => M.EA_DU (M.dstar - e) u) (𝓝[>] 0) (𝓝 am)) ∧
    ∃ ap, Tendsto (fun e => M.EA_DU (M.dstar + e) u) (𝓝[>] 0) (𝓝 ap)

/-- Assumption C.2 (pp. 44-45): Assumption 2 with the treatment exclusion relaxed to
`A(d, z, U, η_a) = A(d, U, η_a)`. -/
def AssumptionC2 (ε : ℝ) (Zε : Set 𝒵) : Prop :=
  (∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2))) ∧
  (∃ ν : 𝒰 → Measure Hw, ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = ν u) ∧
  M.Overlap ε ∧
  (∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, ∀ a ∈ ({0, 1} : Set ℝ),
      ∀ᵐ η ∂(M.noise (d, z, u)), M.Y a d z u η.1 = M.Yr a d u η.1) ∧
  (∃ Wr : 𝒰 → Hw → 𝒲, Measurable (fun p : 𝒰 × Hw => Wr p.1 p.2) ∧
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, ∀ a ∈ ({0, 1} : Set ℝ),
      ∀ᵐ η ∂(M.noise (d, z, u)), M.W a d z u η.2.1 = Wr u η.2.1) ∧
  (∃ Ar : ℝ → 𝒰 → Ha → ℝ, (∀ d, Measurable (fun p : 𝒰 × Ha => Ar d p.1 p.2)) ∧
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      ∀ᵐ η ∂(M.noise (d, z, u)), M.A d z u η.2.2 = Ar d u η.2.2)

/-- Assumption C.3 (homogeneity, p. 45): for `d ∈ D(ε)` the individual effect equals `τ₀`
almost surely (given `D = d, U = u`, for every `u`). -/
def AssumptionC3 (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd M.dstar ε, ∀ u, ∀ᵐ p ∂(M.lawDU d u), M.Yr 1 d u p.2.1 - M.Yr 0 d u p.2.1 = M.tau0

end Model

end PlaceboDiscontinuity


