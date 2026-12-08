-- Prove2me | Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
-- name    : LatticeLindbladSim_Dilation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:16.646094+00:00
-- url     : https://prove2.me/theorems/f09c279f-ddfa-5d4d-97f3-406452153fd5
-- title:
--   The vacuum dilation: Fock realization by exponential vectors, Hudson–Parthasarathy propagators U_A(t,s), HHKL layers, M-stage channels, pointwise annihilators and S_K (§3.1–3.4, App. C)
-- statement:
--   The fields $a_{\alpha,e}$ are labelled by `Field n d`; test functions are `TestFn ι` $=L^2(\mathbb R)^\iota$. `IsFockRealization e` says that $e:L^2(\mathbb R)^\iota\to F$ are exponential vectors of a Fock space: $\langle e(f),e(g)\rangle=\exp\langle f,g\rangle$ and their span is dense (every such $(F,e)$ is unitarily equivalent to the symmetric Fock space; $e(0)$ is the vacuum). The joint space is $\ell^2(S;F)\cong H_S\otimes F$ (`JS`), with `prodVec u φ` $=u\otimes\varphi$, `sysOp M` $=M\otimes I$, `superExt Ω` $=\Omega\otimes\mathrm{id}_E$, `adOp U Y` $=UYU^\dagger$, `vacState v σ` $=\sigma\otimes|v\rangle\langle v|$ and `tracedChannel v W X` $=\mathrm{tr}_E[W(X\otimes|v\rangle\langle v|)W^\dagger]$.
--
--   `IsHPPropagator D e A U`: $U(t,s)$, $s\le t$, solves the weak Hudson–Parthasarathy QSDE of $H_A(\tau)=\sum_{e\in A}(h_e+\sum_\alpha(L_{\alpha,e}a^\dagger_{\alpha,e}(\tau)+\mathrm{h.c.}))$ (Eqs. (8)–(11)): $\langle u\otimes e(f),U(t,s)\,v\otimes e(g)\rangle=\langle u,v\rangle e^{\langle f,g\rangle}+\int_s^t\langle u\otimes e(f),(G_\tau\otimes I)U(\tau,s)\,v\otimes e(g)\rangle d\tau$ with integrable integrand, $G_\tau=-i\sum_{e\in A}h_e-\tfrac12\sum L^\dagger L-i\sum(\overline{f_{e,\alpha}(\tau)}L_{\alpha,e}+g_{e,\alpha}(\tau)L^\dagger_{\alpha,e})$ (`hpGen`; the symmetric δ of Eq. (6) is the Itô correction), and $U(t,s)=U(s,t)^\dagger$ for $t<s$. The solution is unique and exists [HP84]; `IsHPFamily` asks this for every edge set. `edgesIn n a b` are the edges inside the site interval $(a:b]$; `hhklU U l t s` $=U^{(l)}_3(t,s)U^{(l)}_2(s,t)U^{(l)}_1(t,s)$ (Eqs. (28)–(29)) and `hhklChannel` its vacuum-traced channel $\mathcal E^{(l)}(t,s)$. `Stages` are $M$-stage data $(A_i,n_i,m_i)$ with $t_i=n_i\delta$, $s_i=m_i\delta$ (Eq. (41)); `stagesChannel` is $\mathcal E$ (Eq. (42)); `splitChannel` is $\mathcal E^{split}$ (Eqs. (151)–(155), even edges = even left endpoint, bins in the order of Eq. (47c)); `Stages.tmax` $=\max_{i,j}|t_i-s_j|$. `theta t s τ` is $\Theta_{t,s}(\tau)$ (Eq. (15)).
--
--   Pointwise fields: `IsAnnPt e j Ψ A` says $A(\tau)=a_j(\tau)\Psi$ for almost every $\tau$, characterized by $\int\overline{f(\tau)}\langle w\otimes e(k),A(\tau)\rangle d\tau=\frac{d}{d\varepsilon}\langle w\otimes e(k+\varepsilon f\delta_j),\Psi\rangle|_{\varepsilon=0}=\langle w\otimes e(k),a_j(f)\Psi\rangle$; `IsLeftAnnPt` is left multiplication of an operator, `IsRightCreaPt` right multiplication by $a^\dagger_j(\tau)$. `InSK e U K ϕ` is Definition 3.2: $\phi=\Omega_1\mathcal U_{A_1}(t_1,s_1)\cdots\Omega_M\mathcal U_{A_M}(t_M,s_M)(\sigma_S\otimes|vac\rangle\langle vac|)$ with linear $\Omega_i$, $\|\Omega_i\|_\diamond\le1$, $\|\sigma_S\|_1\le1$, and every $\tau$ in at most $K$ of the intervals $(t_i,s_i)_{ord}$.
-- source:
--   arXiv:2609.36203v1, Section 3.1–3.4, Eqs. (5)–(15), (28)–(29), (41)–(46), Definition 3.2, pp. 4–15; Eqs. (151)–(155), p. 36

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

/-!
# The vacuum dilation of a lattice Lindbladian

Definitions for arXiv:2609.36203v1, Sections 3.1–3.4 (pp. 4–15) and Appendix C (p. 36).

* `Field n d = Fin n × Fin (d⁴ − 1)` labels the bosonic fields `a_{α,e}`, one per jump.
* `TestFn ι = ι → L²(ℝ)`; `testInner f g = ∑_j ⟨f_j, g_j⟩`.
* `IsFockRealization e`: `e : TestFn ι → F` are exponential vectors of the symmetric Fock space
  `Γ(L²(ℝ)^ι)` — `⟨e f, e g⟩ = exp ⟨f, g⟩` and their span is dense. Every such pair `(F, e)` is
  unitarily equivalent to the Fock space with its exponential vectors; `e 0` is the vacuum.
* `JS S F = H_S ⊗ F` realized as `ℓ²(S; F)`; `prodVec u φ = u ⊗ φ`, `sysOp M = M ⊗ I_E`.
* `IsHPPropagator D e A U`: `U(t,s)` (`s ≤ t`) is the Hudson–Parthasarathy propagator of
  `H_A(τ) = ∑_{e ∈ A} (h_e + ∑_α (L_{α,e} a†_{α,e}(τ) + L†_{α,e} a_{α,e}(τ)))` (Eqs. (8)–(11)),
  the solution of the quantum stochastic differential equation
  `dU = (−i H_A − ½ ∑ L†L) U dτ − i ∑ (L dA† + L† dA) U` (the symmetric-δ convention of
  Eq. (6) is the Itô correction `−½ ∑ L†L`), stated weakly on exponential vectors; and
  `U(t,s) = U(s,t)†` for `t < s` (backward evolution). The weak equation determines `U`
  uniquely (linear integral equation for its matrix elements between total vectors) and the
  solution exists [HP84].
* `tracedChannel e W X = tr_E[W (X ⊗ |vac⟩⟨vac|) W†]`.
* `hhklU`, `hhklChannel`: the three-layer unitary `U^(l)(t,s)` of Eqs. (28)–(29) and its
  channel `E^(l)(t,s)`.
* `Stages`: `M`-stage data `(A_i, n_i, m_i)` with `t_i = n_i δ`, `s_i = m_i δ` (Eqs. (41), (45));
  `stagesChannel` is `E` (Eq. (42)), `splitChannel` is `E^split` (Eqs. (151)–(155)).
* `theta t s τ` — `Θ_{t,s}(τ)` of Eq. (15).
* `Stages.tmax` — `max_{i,j} |t_i − s_j|` (a finite maximum; `0` for `M = 0`).
* `IsAnnPt e j Ψ A`: `A τ = a_j(τ) Ψ` — the pointwise annihilator applied to a vector, defined by
  `∫ conj(f τ) ⟨w ⊗ e(k), A τ⟩ dτ = ⟨w ⊗ e(k), a_j(f) Ψ⟩ = d/dε ⟨w ⊗ e(k + ε f δ_j), Ψ⟩|_{ε=0}`
  for all test data (determines `A` almost everywhere). `IsLeftAnnPt` lifts it to left
  multiplication of an operator, `IsRightCreaPt` to right multiplication by `a†_j(τ)`.
* `InSK D e U K ϕ` — the operator space `S_K` of Definition 3.2.
* Smeared fields (Lemmas 3.6, 3.7, B.1): `annV e j f ψ = a_j(f)ψ`, `creV e j f ψ = a_j†(f)ψ` (characterized
  on exponential vectors by `IsAnnSm`, `IsCreSm`); `boxFn τ η = (2η)⁻¹ 1_{[τ−η, τ+η]}`;
  `fieldH D e A τ η ψ = H_A(τ)ψ` with the fields smeared against `boxFn τ η` — as `η → 0⁺` this is the
  symmetric δ of Eq. (6). `edgesOf X`, `boundaryEdges X Y` (the edges of `H^(∂)_{X,Y}`), `edgeDist`.
* `RankOnes` — finite sums `∑ |A⟩⟨B|` with `ad` (`𝓤`), `comm` (`𝓗 = [H, ·]`), `nested`
  (`[𝓗₁, 𝓤 𝓗₂ 𝓤†]`), `pair` (`⟨χ₁, ρ χ₂⟩`) and `trE`; `trPair X ϕ = tr(X ϕ)` over a Hilbert basis.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Matrix
open scoped Matrix ComplexConjugate ENNReal InnerProductSpace

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- Field labels: one bosonic field per jump operator `(e, α)`. -/
abbrev Field (n d : ℕ) := Fin n × Fin (d ^ 4 - 1)

/-- Test functions `ι → L²(ℝ)`. -/
abbrev TestFn (ι : Type) := ι → Lp ℂ 2 (volume : Measure ℝ)

/-- Inner product of `L²(ℝ)^ι`. -/
def testInner {ι : Type} [Fintype ι] (f g : TestFn ι) : ℂ := ∑ j, ⟪f j, g j⟫_ℂ

/-- `e` is a family of exponential vectors of the symmetric Fock space over `L²(ℝ)^ι`. -/
structure IsFockRealization {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (e : TestFn ι → F) : Prop where
  inner_exp : ∀ f g, ⟪e f, e g⟫_ℂ = Complex.exp (testInner f g)
  dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤

/-- The joint system–environment Hilbert space `H_S ⊗ F ≅ ℓ²(S; F)`. -/
abbrev JS (S F : Type) [Fintype S] [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  PiLp 2 (fun _ : S => F)

section joint

variable {S F : Type} [Fintype S] [DecidableEq S] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- `u ⊗ φ`. -/
def prodVec (u : S → ℂ) (φ : F) : JS S F := WithLp.toLp 2 (fun s => u s • φ)

/-- The `s`-th component `JS → F`. -/
def compCLM (s : S) : JS S F →L[ℂ] F :=
  (ContinuousLinearMap.proj s).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => F)).toContinuousLinearMap

/-- The inclusion of the `s`-th component `F → JS`. -/
def inclCLM (s : S) : F →L[ℂ] JS S F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : S => F) s)

/-- A system operator acting on `H_S ⊗ F` as `M ⊗ I_E`. -/
def sysOp (M : Op S) : JS S F →L[ℂ] JS S F :=
  ∑ i, ∑ j, M i j • (inclCLM i).comp (compCLM j)

/-- A system superoperator `Ω` acting on operators of `H_S ⊗ F` as `Ω ⊗ id_E`:
`(Ω ⊗ id)(Y)_{ij} = ∑_{k,l} Ω(|k⟩⟨l|)_{ij} Y_{kl}` on the `F`-blocks `Y_{kl}` of `Y`. -/
def superExt (Ω : Op S → Op S) (Y : JS S F →L[ℂ] JS S F) : JS S F →L[ℂ] JS S F :=
  ∑ i, ∑ j, ∑ k, ∑ l, Ω (Matrix.single k l 1) i j •
    (inclCLM i).comp (((compCLM k).comp Y).comp ((inclCLM l).comp (compCLM j)))

/-- Conjugation super-operator `Y ↦ U Y U†`. -/
def adOp (U Y : JS S F →L[ℂ] JS S F) : JS S F →L[ℂ] JS S F :=
  U.comp (Y.comp (ContinuousLinearMap.adjoint U))

/-- `σ ⊗ |vac⟩⟨vac|` for the vacuum vector `v`. -/
def vacState (v : F) (σ : Op S) : JS S F →L[ℂ] JS S F :=
  ∑ i, ∑ j, σ i j • (inclCLM i).comp (((innerSL ℂ v).smulRight v).comp (compCLM j))

/-- `tr_E[W (X ⊗ |vac⟩⟨vac|) W†]` with vacuum vector `v`:
its `(i, j)` entry is `∑_{k,l} X_{kl} ⟨(W(|l⟩ ⊗ v))_j, (W(|k⟩ ⊗ v))_i⟩_F`. -/
def tracedChannel (v : F) (W : JS S F →L[ℂ] JS S F) (X : Op S) : Op S :=
  fun i j => ∑ k, ∑ l, X k l *
    ⟪(W (prodVec (Pi.single l 1) v)) j, (W (prodVec (Pi.single k 1) v)) i⟫_ℂ

end joint

/-- The generator of the weak QSDE of `U_A` between exponential vectors `e(f)`, `e(g)` at
time `τ`: `−i ∑_{e∈A} h_e − ½ ∑_{e∈A,α} L†L − i ∑_{e∈A,α} (conj(f_{e,α}(τ)) L + g_{e,α}(τ) L†)`. -/
def hpGen {n d : ℕ} (D : LindbladData n d) (A : Finset (Fin n)) (f g : TestFn (Field n d))
    (τ : ℝ) : Op (Sys (n + 1) d) :=
  ∑ x ∈ A, ((-Complex.I) • embedEdge x (D.h x) +
    ∑ α, (-(1 / 2 : ℂ) • ((embedEdge x (D.L x α))ᴴ * embedEdge x (D.L x α)) +
      (-Complex.I) • (conj ((f (x, α) : ℝ → ℂ) τ) • embedEdge x (D.L x α) +
        (g (x, α) : ℝ → ℂ) τ • (embedEdge x (D.L x α))ᴴ)))

section hp

variable {n d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `U` is the Hudson–Parthasarathy propagator `U_A(t, s) = T exp(−i ∫_s^t H_A(τ) dτ)` of the
dilated edge set `A` (Eq. (11)), extended backwards by `U_A(t, s) = U_A(s, t)†` for `t < s`.
Forward in time it is characterized by the weak QSDE on exponential vectors: for `s ≤ t`,
`⟨u ⊗ e(f), U(t,s)(v ⊗ e(g))⟩ = ⟨u, v⟩ e^{⟨f,g⟩}
   + ∫_s^t ⟨u ⊗ e(f), (G_τ ⊗ I) U(τ,s)(v ⊗ e(g))⟩ dτ` with `G_τ = hpGen D A f g τ` and an
integrable integrand. -/
def IsHPPropagator (D : LindbladData n d) (e : TestFn (Field n d) → F) (A : Finset (Fin n))
    (U : ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F)) : Prop :=
  (∀ s t : ℝ, s ≤ t → ∀ (f g : TestFn (Field n d)) (u v : Sys (n + 1) d → ℂ),
    IntervalIntegrable (fun τ => ⟪prodVec u (e f),
        sysOp (hpGen D A f g τ) (U τ s (prodVec v (e g)))⟫_ℂ) volume s t ∧
    ⟪prodVec u (e f), U t s (prodVec v (e g))⟫_ℂ =
      (∑ x, conj (u x) * v x) * Complex.exp (testInner f g) +
        ∫ τ in s..t, ⟪prodVec u (e f), sysOp (hpGen D A f g τ) (U τ s (prodVec v (e g)))⟫_ℂ) ∧
  (∀ s t : ℝ, t < s → U t s = ContinuousLinearMap.adjoint (U s t))

/-- A family of propagators `U_A(t, s)`, one for every edge set `A`. -/
def IsHPFamily (D : LindbladData n d) (e : TestFn (Field n d) → F)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F)) : Prop :=
  ∀ A, IsHPPropagator D e A (U A)

/-- The edges `x` (joining 1-based sites `x + 1`, `x + 2`) contained in the 1-based site
interval `(a : b] = {a + 1, …, b}`. -/
def edgesIn (n : ℕ) (a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => a ≤ x.val ∧ x.val + 2 ≤ b

/-- The three-layer HHKL unitary `U^(l)(t,s) = U^(l)_3(t,s) U^(l)_2(s,t) U^(l)_1(t,s)` of
Eqs. (28)–(29) on `N = n + 1` sites:
`U^(l)_1(t,s) = ∏_{j=0}^{⌊N/2l⌋} U_{(2jl : 2(j+1)l]}(t,s)`,
`U^(l)_2(s,t) = ∏_{j=0}^{⌊N/l⌋} U_{((j+1)l : (j+2)l]}(s,t)`,
`U^(l)_3(t,s) = ∏_{j=0}^{⌊N/2l⌋} U_{((2j+1)l : (2j+3)l]}(t,s)` (the factors of a layer act on
disjoint edge sets with disjoint supports and commute; the product is taken with `j = 0`
leftmost). -/
def hhklU (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (l : ℕ) (t s : ℝ) : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F :=
  let N := n + 1
  let U₁ := ((List.range (N / (2 * l) + 1)).map fun j =>
    U (edgesIn n (2 * j * l) (2 * (j + 1) * l)) t s).prod
  let U₂ := ((List.range (N / l + 1)).map fun j =>
    U (edgesIn n ((j + 1) * l) ((j + 2) * l)) s t).prod
  let U₃ := ((List.range (N / (2 * l) + 1)).map fun j =>
    U (edgesIn n ((2 * j + 1) * l) ((2 * j + 3) * l)) t s).prod
  U₃ * U₂ * U₁

/-- `E^(l)(t,s)(X) = tr_E[U^(l)(t,s)(X ⊗ |vac⟩⟨vac|)U^(l)(t,s)†]` (Lemma 3.8). -/
def hhklChannel (e : TestFn (Field n d) → F)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (l : ℕ) (t s : ℝ) : Op (Sys (n + 1) d) → Op (Sys (n + 1) d) :=
  tracedChannel (e 0) (hhklU U l t s)

end hp

/-- `M`-stage data (Eq. (41)): stage `i` evolves the edge set `A i` from `s_i = m_i δ` to
`t_i = n_i δ` (forward if `n_i ≥ m_i`, backward otherwise, Eq. (46)). -/
structure Stages (n : ℕ) where
  /-- number of stages -/
  M : ℕ
  /-- edge set of each stage -/
  A : Fin M → Finset (Fin n)
  /-- `t_i = nT i * δ` -/
  nT : Fin M → ℤ
  /-- `s_i = mT i * δ` -/
  mT : Fin M → ℤ

/-- `t_max = max_{i,j} |t_i − s_j|` (Lemma 3.9). -/
def Stages.tmax {n : ℕ} (St : Stages n) (δ : ℝ) : ℝ :=
  ⨆ p : Fin St.M × Fin St.M, |(St.nT p.1 : ℝ) * δ - (St.mT p.2 : ℝ) * δ|

/-- Even edges: the left endpoint (1-based site `x + 1`) is even (p. 36, Eq. (48)). -/
def IsEvenEdge {n : ℕ} (x : Fin n) : Prop := (x.val + 1) % 2 = 0

/-- The bins `j` visited by stage `i`, in the order of Eq. (47c): `n_i, n_i − 1, …, m_i + 1`
(forward) or `n_i + 1, n_i + 2, …, m_i` (backward); the product is taken in this order with the
first bin leftmost. -/
def Stages.binOrder {n : ℕ} (St : Stages n) (i : Fin St.M) : List ℤ :=
  if St.mT i ≤ St.nT i then
    (List.range (St.nT i - St.mT i).toNat).map fun k => St.nT i - k
  else
    (List.range (St.mT i - St.nT i).toNat).map fun k => St.nT i + 1 + k

section stages

variable {n d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `U = U_{A_M}(t_M, s_M) ⋯ U_{A_1}(t_1, s_1)` (Eq. (41)). -/
def stagesU (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (St : Stages n) (δ : ℝ) : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F :=
  ((List.ofFn fun i : Fin St.M => U (St.A i) (St.nT i * δ) (St.mT i * δ)).reverse).prod

/-- `E(X) = Tr_E[U (X ⊗ |vac⟩⟨vac|) U†]` (Eq. (42)). -/
def stagesChannel (e : TestFn (Field n d) → F)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (St : Stages n) (δ : ℝ) : Op (Sys (n + 1) d) → Op (Sys (n + 1) d) :=
  tracedChannel (e 0) (stagesU U St δ)

/-- The Trotter-split unitary `U^split` of Eqs. (151)–(154): each bin `j` of stage `i` is
replaced by `U_{i,e}(jδ,(j−1)δ) U_{i,o}(jδ,(j−1)δ)` (forward) or
`U_{i,o}((j−1)δ,jδ) U_{i,e}((j−1)δ,jδ)` (backward), `U_{i,e}`, `U_{i,o}` the exact dilated
evolutions of the even and odd edges of `A_i`. -/
def splitU (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (St : Stages n) (δ : ℝ) : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F :=
  let Aev (i : Fin St.M) := (St.A i).filter fun x => IsEvenEdge x
  let Aod (i : Fin St.M) := (St.A i).filter fun x => ¬ IsEvenEdge x
  let step (i : Fin St.M) (j : ℤ) :=
    if St.mT i ≤ St.nT i then
      U (Aev i) (j * δ) ((j - 1) * δ) * U (Aod i) (j * δ) ((j - 1) * δ)
    else
      U (Aod i) ((j - 1) * δ) (j * δ) * U (Aev i) ((j - 1) * δ) (j * δ)
  ((List.ofFn fun i : Fin St.M => ((St.binOrder i).map (step i)).prod).reverse).prod

/-- `E^split(X) = Tr_E[U^split (X ⊗ |vac⟩⟨vac|) (U^split)†]` (Eq. (155)). -/
def splitChannel (e : TestFn (Field n d) → F)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (St : Stages n) (δ : ℝ) : Op (Sys (n + 1) d) → Op (Sys (n + 1) d) :=
  tracedChannel (e 0) (splitU U St δ)

end stages

/-- `Θ_{t,s}(τ)` of Eq. (15): `sgn(t − s)` times `1/2` at the endpoints, `1` strictly between
them, `0` otherwise. -/
def theta (t s τ : ℝ) : ℝ :=
  (if s < t then 1 else -1) *
    (if τ = s ∨ τ = t then 1 / 2 else if min t s < τ ∧ τ < max t s then 1 else 0)

section fields

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S F : Type} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `A τ = a_j(τ) Ψ` for almost every `τ`: for every test function `f ∈ L²(ℝ)`, every `k` and
every system vector `w`, `τ ↦ conj(f τ) ⟨w ⊗ e(k), A τ⟩` is integrable and its integral is
`⟨w ⊗ e(k), a_j(f) Ψ⟩ = d/dε ⟨w ⊗ e(k + ε f δ_j), Ψ⟩ |_{ε = 0}` (`a_j(f) = ∫ conj(f(τ)) a_j(τ) dτ`,
`a_j(f)† e(k) = d/dε e(k + ε f δ_j)`). -/
def IsAnnPt (e : TestFn ι → F) (j : ι) (Ψ : JS S F) (A : ℝ → JS S F) : Prop :=
  ∀ (k : TestFn ι) (w : S → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)),
    Integrable (fun τ => conj ((f : ℝ → ℂ) τ) * ⟪prodVec w (e k), A τ⟫_ℂ) ∧
    HasDerivAt (fun ε : ℝ => ⟪prodVec w (e (k + (ε : ℂ) • (Pi.single j f : TestFn ι))), Ψ⟫_ℂ)
      (∫ τ, conj ((f : ℝ → ℂ) τ) * ⟪prodVec w (e k), A τ⟫_ℂ) 0

/-- `Aϕ τ = a_j(τ) ϕ` (left multiplication of an operator): `Aϕ τ χ = a_j(τ)(ϕ χ)` for every `χ`. -/
def IsLeftAnnPt (e : TestFn ι → F) (j : ι) (ϕ : JS S F →L[ℂ] JS S F)
    (Aϕ : ℝ → (JS S F →L[ℂ] JS S F)) : Prop :=
  ∀ χ : JS S F, IsAnnPt e j (ϕ χ) (fun τ => Aϕ τ χ)

/-- `Bϕ τ = ϕ a†_j(τ)` (right multiplication), i.e. `(Bϕ τ)† = a_j(τ) ϕ†`. -/
def IsRightCreaPt (e : TestFn ι → F) (j : ι) (ϕ : JS S F →L[ℂ] JS S F)
    (Bϕ : ℝ → (JS S F →L[ℂ] JS S F)) : Prop :=
  IsLeftAnnPt e j (ContinuousLinearMap.adjoint ϕ) (fun τ => ContinuousLinearMap.adjoint (Bϕ τ))

end fields

section SK

variable {n d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Definition 3.2 (p. 7): `ϕ ∈ S_K` iff
`ϕ = Ω_1 U_{A_1}(t_1,s_1) Ω_2 U_{A_2}(t_2,s_2) ⋯ Ω_M U_{A_M}(t_M,s_M) (σ_S ⊗ |vac⟩⟨vac|)` (products of
super-operators, `U_A(t,s)` acting by conjugation, `Ω_i` linear system super-operators with
`‖Ω_i‖_◇ ≤ 1` acting as `Ω_i ⊗ id_E`, `‖σ_S‖₁ ≤ 1`) and every `τ ∈ ℝ` lies in at most `K` of the
open intervals `(t_i, s_i)_ord`. -/
def InSK (e : TestFn (Field n d) → F)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (K : ℕ) (ϕ : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F) : Prop :=
  ∃ (M : ℕ) (A : Fin M → Finset (Fin n)) (t s : Fin M → ℝ)
    (Ω : Fin M → Op (Sys (n + 1) d) → Op (Sys (n + 1) d)) (σ : Op (Sys (n + 1) d)),
    (∀ i, IsLinearMap ℂ (Ω i)) ∧
    (∀ i, RandomDimReduction.Channel.diamond (Ω i) ≤ 1) ∧
    QAlgorithms.traceNorm σ ≤ 1 ∧
    (∀ τ : ℝ, (Finset.univ.filter fun i => min (t i) (s i) < τ ∧ τ < max (t i) (s i)).card ≤ K) ∧
    ϕ = (List.ofFn fun i : Fin M => fun Y : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F =>
          superExt (Ω i) (adOp (U (A i) (t i) (s i)) Y)).foldr (· ∘ ·) id (vacState (e 0) σ)

end SK

section smeared

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S F : Type} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `φ = a_j(f) ψ` (smeared annihilator, `a_j(f) = ∫ conj(f(τ)) a_j(τ) dτ`), tested on exponential
vectors: `⟨w ⊗ e(k), φ⟩ = d/dε ⟨w ⊗ e(k + ε f δ_j), ψ⟩ |_{ε=0}`. -/
def IsAnnSm (e : TestFn ι → F) (j : ι) (f : Lp ℂ 2 (volume : Measure ℝ)) (ψ φ : JS S F) : Prop :=
  ∀ (w : S → ℂ) (k : TestFn ι),
    HasDerivAt (fun ε : ℝ => ⟪prodVec w (e (k + (ε : ℂ) • (Pi.single j f : TestFn ι))), ψ⟫_ℂ)
      ⟪prodVec w (e k), φ⟫_ℂ 0

/-- `φ = a_j†(f) ψ` (smeared creator): `⟨w ⊗ e(k), φ⟩ = conj⟨f, k_j⟩ ⟨w ⊗ e(k), ψ⟩`. -/
def IsCreSm (e : TestFn ι → F) (j : ι) (f : Lp ℂ 2 (volume : Measure ℝ)) (ψ φ : JS S F) : Prop :=
  ∀ (w : S → ℂ) (k : TestFn ι),
    ⟪prodVec w (e k), φ⟫_ℂ = conj ⟪f, k j⟫_ℂ * ⟪prodVec w (e k), ψ⟫_ℂ

/-- `a_j(f) ψ` (the vector of `IsAnnSm`, unique by totality of the exponential vectors; `0` if `ψ` is
not in the domain). -/
def annV (e : TestFn ι → F) (j : ι) (f : Lp ℂ 2 (volume : Measure ℝ)) (ψ : JS S F) : JS S F :=
  if h : ∃ φ, IsAnnSm e j f ψ φ then h.choose else 0

/-- `a_j†(f) ψ` (the vector of `IsCreSm`; `0` if `ψ` is not in the domain). -/
def creV (e : TestFn ι → F) (j : ι) (f : Lp ℂ 2 (volume : Measure ℝ)) (ψ : JS S F) : JS S F :=
  if h : ∃ φ, IsCreSm e j f ψ φ then h.choose else 0

end smeared

/-- The symmetric box `(2η)⁻¹ 1_{[τ−η, τ+η]}`; smearing a field against it and letting `η → 0⁺`
realizes the symmetric δ-function of Eq. (6). -/
def boxFn (τ η : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := τ - η) (b := τ + η)) measure_Icc_lt_top.ne
    ((2 * (η : ℂ))⁻¹)

/-- The edges with both endpoints in the site set `X` (Eq. (10)). -/
def edgesOf {n : ℕ} (X : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.castSucc ∈ X ∧ x.succ ∈ X

/-- The boundary edges of `X ∪ Y`: `H^(∂)_{X,Y} = H_{X∪Y} − H_X − H_Y` is the sum over these edges. -/
def boundaryEdges {n : ℕ} (X Y : Finset (Fin (n + 1))) : Finset (Fin n) :=
  edgesOf (X ∪ Y) \ (edgesOf X ∪ edgesOf Y)

/-- `d(e, f)`: the distance between the site sets of the edges `x`, `y` (`|x − y| − 1` for `x ≠ y`). -/
def edgeDist {n : ℕ} (x y : Fin n) : ℝ := |(x : ℝ) - y| - 1

section smearedH

variable {n d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `H_A(τ) = ∑_{x ∈ A} (h_x + ∑_α (L_{α,x} a†_{α,x}(τ) + L†_{α,x} a_{α,x}(τ)))` (Eqs. (8), (10)) with the
fields smeared against the box `boxFn τ η`, applied to a vector. -/
def fieldH (D : LindbladData n d) (e : TestFn (Field n d) → F) (A : Finset (Fin n)) (τ η : ℝ)
    (ψ : JS (Sys (n + 1) d) F) : JS (Sys (n + 1) d) F :=
  ∑ x ∈ A, (sysOp (embedEdge x (D.h x)) ψ +
    ∑ α, (sysOp (embedEdge x (D.L x α)) (creV e (x, α) (boxFn τ η) ψ) +
      sysOp (embedEdge x (D.L x α))ᴴ (annV e (x, α) (boxFn τ η) ψ)))

end smearedH

/-- Finite sums `∑ |A⟩⟨B|` of rank-one operators on `H_S ⊗ F`, as lists of pairs. -/
abbrev RankOnes (S F : Type) [Fintype S] [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  List (JS S F × JS S F)

namespace RankOnes

variable {S F : Type} [Fintype S] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `ρ ↦ U ρ U†`. -/
def ad (U : JS S F →L[ℂ] JS S F) (l : RankOnes S F) : RankOnes S F := l.map fun p => (U p.1, U p.2)

/-- `ρ ↦ [H, ρ]` for a symmetric `H`: `[H, |A⟩⟨B|] = |HA⟩⟨B| − |A⟩⟨HB|`. -/
def comm (H : JS S F → JS S F) (l : RankOnes S F) : RankOnes S F :=
  l.map (fun p => (H p.1, p.2)) ++ l.map (fun p => (-p.1, H p.2))

/-- `ρ ↦ −ρ`. -/
def neg (l : RankOnes S F) : RankOnes S F := l.map fun p => (-p.1, p.2)

/-- `⟨χ₁, ρ χ₂⟩`. -/
def pair (l : RankOnes S F) (χ₁ χ₂ : JS S F) : ℂ := (l.map fun p => ⟪χ₁, p.1⟫_ℂ * ⟪p.2, χ₂⟫_ℂ).sum

/-- `tr_E ρ`: `(tr_E |A⟩⟨B|)_{ij} = ⟨B_j, A_i⟩_F`. -/
def trE (l : RankOnes S F) : Op S := fun i j => (l.map fun p => ⟪p.2 j, p.1 i⟫_ℂ).sum

/-- The super-operator `[𝓗₁, 𝓤 𝓗₂ 𝓤†]` (`𝓗 = [H, ·]`, `𝓤 = U·U†`, `𝓤† = U'·U'†`) applied to `ρ`. -/
def nested (H₁ : JS S F → JS S F) (U U' : JS S F →L[ℂ] JS S F) (H₂ : JS S F → JS S F)
    (l : RankOnes S F) : RankOnes S F :=
  comm H₁ (ad U (comm H₂ (ad U' l))) ++ neg (ad U (comm H₂ (ad U' (comm H₁ l))))

end RankOnes

section trace

variable {S F : Type} [Fintype S] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A fixed Hilbert basis of `H_S ⊗ F`. -/
def jsBasisSet : Set (JS S F) := (exists_hilbertBasis ℂ (JS S F)).choose

/-- The Hilbert basis indexed by `jsBasisSet`. -/
def jsBasis : HilbertBasis (jsBasisSet (S := S) (F := F)) ℂ (JS S F) :=
  (exists_hilbertBasis ℂ (JS S F)).choose_spec.choose

/-- `tr(X ϕ) = ∑_i ⟨b_i, X(ϕ b_i)⟩` over the Hilbert basis (absolutely summable for finite-rank `ϕ`
whose range lies in the domain of `X`). -/
def trPair (X : JS S F → JS S F) (ϕ : JS S F →L[ℂ] JS S F) : ℂ :=
  ∑' i, ⟪(jsBasis (S := S) (F := F)) i, X (ϕ ((jsBasis (S := S) (F := F)) i))⟫_ℂ

end trace

end LatticeLindbladSim


