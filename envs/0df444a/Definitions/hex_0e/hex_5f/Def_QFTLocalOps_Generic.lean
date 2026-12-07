-- Prove2me | Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic
-- name    : QFTLocalOps_Generic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:15.584549+00:00
-- url     : https://prove2.me/theorems/0e5f2155-1c04-510e-9e4c-3b25869d9488
-- title:
--   (Null) generic test functions and QFTs, two-site genericity, conditions (G1)-(G4)
-- statement:
--   Test functions $f_j\in C_0^\infty(K_j)$ are **generic** with respect to regular compacts $(K_j)_j$ if $\{Ef_j|_V\}_j$ is linearly independent for every open $V$ with $V\cap J(K_j)\ne\emptyset$ for all $j$ (Definition 18; **null-generic**: $N(K_j)$ instead of $J(K_j)$). A QFT is (null) generic if such functions exist for every finite family of regular compacts, and (null) **two-site generic** if for every $n$, regular compact $K$ and open $V$ meeting $J(K)$ ($N(K)$) some $f_1,\dots,f_n\in C_0^\infty(K)$ have linearly independent $Ef_j|_V$ (Definition 55). The set $T^V_K$ (G7); density in $C_0^\infty(K_1)\times\dots\times C_0^\infty(K_m)$.
--
--   Conditions on the commutator function: (G1)-(G2) $E(x,y)=\tilde E(x,y)I(x,y)+H(x,y)$ with $I=\pm1$ on $J^\pm(y)\setminus\{y\}$ and $H$ vanishing off $\{x\in N(y)\}$; entire functions; (G3) infinite-dimensional $\operatorname{span}\{\tilde E(\bullet,y):y\in Y\}$ for nonempty open $Y$; (G4) $WF(E)\supset(N^+\times N^-)_r\cup(N^-\times N^+)_r$, the right side nonempty.
--
--   **Formalization Note** The wave front set is computed in the product of the preferred charts.
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 18, 51-54, Definition 18, Appendix G, Definition 55, eqs. (G1)-(G7)

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-! # Generic test functions and generic QFTs
(arXiv:2607.12976v2, Definition 18, p. 18; Appendix G, pp. 51-54)

`ξ_V(f) = Ef|_V` (G5). Test functions `(f_j ∈ C₀^∞(K_j))_j` are generic with respect to regular
compacts `(K_j)_j` if `{Ef_j|_V}_j` is linearly independent for every open `V` meeting every
`J(K_j)` (null-generic: every `N(K_j)`); a QFT is (null) generic if such functions exist for
every finite family of regular compacts; (null) two-site generic (Definition 55) if for every
`n`, regular compact `K` and open `V` meeting `J(K)` (`N(K)`) there are `f_1, …, f_n ∈ C₀^∞(K)`
with `{ξ_V(f_j)}` linearly independent. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- `(f_j)_j` are test functions with `supp f_j ⊂ K_j`. -/
def SupportedIn (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {m : ℕ} (K : Fin m → Set M) (f : Fin m → M → ℝ) : Prop :=
  ∀ j, f j ∈ testFun E M ∧ tsupport (f j) ⊆ K j

namespace FreeScalarQFT

variable {st : Spacetime E M} (Φ : FreeScalarQFT st)

/-- `{ξ_V(f_j)}_j = {Ef_j|_V}_j` is linearly independent. -/
def LinIndepOn {m : ℕ} (V : Set M) (f : Fin m → M → ℝ) : Prop :=
  LinearIndependent ℝ (fun j (x : V) => Φ.Ecomm (f j) (x : M))

/-- Definition 18: `(f_j)_j` are generic test functions with respect to `(K_j)_j`. -/
def IsGenericFor {m : ℕ} (K : Fin m → Set M) (f : Fin m → M → ℝ) : Prop :=
  SupportedIn E K f ∧ ∀ V : Set M, IsOpen V → (∀ j, (V ∩ st.J (K j)).Nonempty) → Φ.LinIndepOn V f

/-- Definition 18: `(f_j)_j` are null-generic test functions with respect to `(K_j)_j`. -/
def IsNullGenericFor {m : ℕ} (K : Fin m → Set M) (f : Fin m → M → ℝ) : Prop :=
  SupportedIn E K f ∧ ∀ V : Set M, IsOpen V → (∀ j, (V ∩ st.N (K j)).Nonempty) → Φ.LinIndepOn V f

/-- Definition 18: the QFT is generic. -/
def IsGeneric : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) → ∃ f, Φ.IsGenericFor K f

/-- Definition 18: the QFT is null-generic. -/
def IsNullGeneric : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) → ∃ f, Φ.IsNullGenericFor K f

/-- Definition 55: the QFT is two-site generic. -/
def IsTwoSiteGeneric : Prop :=
  ∀ (n : ℕ) (K : Set M), IsRegularCompact K → ∀ V : Set M, IsOpen V → (V ∩ st.J K).Nonempty →
    ∃ f : Fin n → M → ℝ, SupportedIn E (fun _ => K) f ∧ Φ.LinIndepOn V f

/-- Definition 55: the QFT is two-site null-generic. -/
def IsTwoSiteNullGeneric : Prop :=
  ∀ (n : ℕ) (K : Set M), IsRegularCompact K → ∀ V : Set M, IsOpen V → (V ∩ st.N K).Nonempty →
    ∃ f : Fin n → M → ℝ, SupportedIn E (fun _ => K) f ∧ Φ.LinIndepOn V f

/-- The set `T^V_K` of eq. (G7). -/
def TVK {m : ℕ} (V : Set M) (K : Fin m → Set M) : Set (Fin m → M → ℝ) :=
  {f | SupportedIn E K f ∧ Φ.LinIndepOn V f}

end FreeScalarQFT

variable (E) in
/-- `S` is dense in `C₀^∞(K_1) × … × C₀^∞(K_m)` (with the test-function topology, which is
metrizable on each `C₀^∞(K_j)`, so density is sequential density): every tuple of test
functions supported in the `K_j` is a limit of a sequence in `S`. -/
def IsDenseInTestProduct {m : ℕ} (K : Fin m → Set M) (S : Set (Fin m → M → ℝ)) : Prop :=
  ∀ g : Fin m → M → ℝ, (∀ j, g j ∈ testFun E M ∧ tsupport (g j) ⊆ K j) →
    ∃ u : ℕ → Fin m → M → ℝ, (∀ n, u n ∈ S) ∧ ∀ j, TestTendsto E atTop (fun n => u n j) (g j)

/-! ## Conditions (G1)-(G4) on the commutator function -/

/-- The indicator function of eq. (G2): `I(x,y) = ±1` for `x ∈ J^±(y)`, `x ≠ y`, and `0`
otherwise. -/
noncomputable def causalSign (st : Spacetime E M) (x y : M) : ℝ := by
  classical exact
    if x ≠ y ∧ x ∈ st.Jp {y} then 1 else if x ≠ y ∧ x ∈ st.Jm {y} then -1 else 0

/-- Condition (G1) with (G2): the commutator function has the form
`E(x,y) = Ẽ(x,y) I(x,y) + H(x,y)` as a distribution kernel, i.e. for test functions `h, f`,
`⟨h, E f⟩ = ∫∫ h(x) Ẽ(x,y) I(x,y) f(y) dy dx + H(h ⊗ f)`, where the distribution `H` vanishes
off `{(x,y) : x ∈ N(y)}` (it is zero on test functions whose supports are disjoint from the
closure of that set). Entireness of `Ẽ(•, y)` is required separately. -/
def FreeScalarQFT.HasKernelForm {st : Spacetime E M} (Φ : FreeScalarQFT st)
    (Et : M → M → ℝ) (Hd : (M → ℝ) → (M → ℝ) → ℝ) : Prop :=
  (∀ h ∈ testFun E M, ∀ f ∈ testFun E M,
    Φ.symp h f = (∫ x, ∫ y, h x * Et x y * causalSign st x y * f y ∂Φ.vol ∂Φ.vol) + Hd h f) ∧
  ∀ h ∈ testFun E M, ∀ f ∈ testFun E M,
    Disjoint (tsupport h ×ˢ tsupport f) (closure {z : M × M | z.1 ∈ st.N {z.2}}) → Hd h f = 0

/-- A real function on the finite-dimensional real vector space `E` is entire: its Taylor series
at `0` converges to it on all of `E` (equivalently, it extends to an entire function on the
complexification). -/
def IsEntire (F : E → ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ E ℝ, HasFPowerSeriesOnBall F p 0 ⊤

/-- Condition (G3): for every nonempty open `Y`, `span{Ẽ(•, y) : y ∈ Y}` is infinite-dimensional. -/
def HasG3 {X : Type*} [TopologicalSpace X] (Et : X → X → ℝ) : Prop :=
  ∀ Y : Set X, IsOpen Y → Y.Nonempty →
    ¬ FiniteDimensional ℝ (Submodule.span ℝ ((fun y x => Et x y) '' Y))

/-- `f : ℝ → ℝ` is a finite sum of products of (complex) exponentials and polynomials. -/
def IsExpPoly (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Polynomial ℂ) (c : Fin n → ℂ),
    ∀ s : ℝ, (f s : ℂ) = ∑ i, (p i).eval (s : ℂ) * Complex.exp (c i * s)

/-- Covectors at a point, in the coordinates of the preferred chart (`T_x^*M ≅ E^*`). -/
abbrev Cov (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ := E →L[ℝ] ℝ

namespace FreeScalarQFT

variable {st : Spacetime E M} (Φ : FreeScalarQFT st)

/-- The distribution kernel of `E` on `M × M`: `F ↦ ∫∫ E(x,y) F(x,y) dy dx = ∫ (E F(x,•))(x) dx`. -/
noncomputable def kernel (F : M × M → ℝ) : ℝ := ∫ x, Φ.Ecomm (fun y => F (x, y)) x ∂Φ.vol

/-- The complex-linear extension of the kernel. -/
noncomputable def kernelC (F : M × M → ℂ) : ℂ :=
  (Φ.kernel (fun z => (F z).re) : ℂ) + Complex.I * (Φ.kernel (fun z => (F z).im) : ℂ)

/-- `(x, ξ; y, η)` is not in the wave front set of the kernel of `E`: in the product of the
preferred charts at `x` and `y`, for some cut-off `χ` with `χ(x, y) ≠ 0` and some open cone `Γ`
containing `(ξ, η)`, the Fourier transform of `χ E` decays rapidly in `Γ`. -/
def NotInWF (x : M) (ξ : Cov E) (y : M) (η : Cov E) : Prop :=
  ∃ (χ : E × E → ℝ) (Γ : Set (Cov E × Cov E)),
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x).target ×ˢ (extChartAt 𝓘(ℝ, E) y).target ∧
    χ (extChartAt 𝓘(ℝ, E) x x, extChartAt 𝓘(ℝ, E) y y) ≠ 0 ∧
    IsOpen Γ ∧ (ξ, η) ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ ζ ∈ Γ,
      ‖Φ.kernelC (fun z : M × M => by
        classical exact
          if z.1 ∈ (extChartAt 𝓘(ℝ, E) x).source ∧ z.2 ∈ (extChartAt 𝓘(ℝ, E) y).source then
            (χ (extChartAt 𝓘(ℝ, E) x z.1, extChartAt 𝓘(ℝ, E) y z.2) : ℂ) *
              Complex.exp (-(Complex.I * ((ζ.1 (extChartAt 𝓘(ℝ, E) x z.1) +
                ζ.2 (extChartAt 𝓘(ℝ, E) y z.2) : ℝ) : ℂ)))
          else 0)‖ ≤ C * ((1 + ‖ζ‖) ^ n)⁻¹

/-- The wave front set `WF(E)` of the commutator function (as a distribution on `M × M`). -/
def WF : Set (M × Cov E × M × Cov E) :=
  {z | (z.2.1, z.2.2.2) ≠ 0 ∧ ¬ Φ.NotInWF z.1 z.2.1 z.2.2.1 z.2.2.2}

end FreeScalarQFT

/-- The set `(N⁺ × N⁻)_r ∪ (N⁻ × N⁺)_r` of eq. (G4): the points `(x, k_x; y, -k_y)` with `x, y`
joined by a null geodesic segment `γ` (`x = γ(s₁)`, `y = γ(s₂)`, `s₁ ≠ s₂`), `k_x` a non-zero
null covector tangent to `γ` at `x` and `k_y` its parallel transport (the covector of the same
multiple of `γ'`) at `y`. -/
def nullRelated (st : Spacetime E M) : Set (M × Cov E × M × Cov E) :=
  {z | ∃ (γ : ℝ → M) (a b s₁ s₂ lam : ℝ), s₁ ∈ Ioo a b ∧ s₂ ∈ Ioo a b ∧ s₁ ≠ s₂ ∧ lam ≠ 0 ∧
    st.metric.IsGeodesicOn γ (Ioo a b) ∧
    (∀ t ∈ Ioo a b,
      st.metric.g (γ t) (WallGSL.LorentzianMetric.velocity (E := E) γ t)
          (WallGSL.LorentzianMetric.velocity (E := E) γ t) = 0 ∧
        WallGSL.LorentzianMetric.velocity (E := E) γ t ≠ 0) ∧
    z = (γ s₁, lam • st.metric.g (γ s₁) (WallGSL.LorentzianMetric.velocity (E := E) γ s₁),
      γ s₂, -(lam • st.metric.g (γ s₂) (WallGSL.LorentzianMetric.velocity (E := E) γ s₂)))}

/-- Condition (G4): the commutator function is singular along null directions,
`WF(E) ⊃ (N⁺ × N⁻)_r ∪ (N⁻ × N⁺)_r`, the right-hand side being nonempty. -/
def FreeScalarQFT.IsSingularAlongNull {st : Spacetime E M} (Φ : FreeScalarQFT st) : Prop :=
  (nullRelated st).Nonempty ∧ nullRelated st ⊆ Φ.WF

end QFTLocalOps


