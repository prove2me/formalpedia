-- Prove2me | Definitions.hex_9c.hex_57.Def_QFTLocalOps_FV
-- name    : QFTLocalOps_FV
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:39.198482+00:00
-- url     : https://prove2.me/theorems/9c57bafe-cbda-5b19-bfcb-8c37979b6d6c
-- title:
--   Fewster-Verch schemes, (asymptotic) FV-realizability, networks of FV schemes, (ϵ-)implementability, FV-friendly box channels
-- statement:
--   Representation-level model of the FV framework for the free field $\Phi$ in a representation $\pi$ on $H$. Tools: a Hilbert tensor product characterised by product vectors, normal states, partial expectations $\eta_\sigma$, type-I factors, channels (unital completely positive maps). The **split property** of $(\Phi,\pi)$: a type-I factor between $A(R)$ and $A(S)$ when $\overline R\subset S$ (3). Quasi-free states (79) and GNS triples.
--
--   An **FV scheme**: a free scalar probe field (Section V) represented on $\ell^2$, the composite $H\otimes\ell^2$, a compact coupling zone $K$, a coupled theory coinciding with the uncoupled one in $K^+$ and, through the scattering morphism $\Theta=V^*\bullet V$, in $K^-$, a normal probe state $\sigma$ and a probe POVM; the induced instrument is $\Omega_a(X)=\eta_\sigma(\Theta(X\otimes M_a))$ (22). Asymptotic FV-realizability (24).
--
--   A **network of FV schemes** (Section V C 1, Appendix K): probes and ancillas with the split property, nodes with zones $O_1\prec\dots\prec O_n$, couplings or Lüders measurements (K1) with feed-forward to $\wedge j$, effective instrument (K6), trace-out of probes and ancillas. A channel is **implementable** in $O$ if it is the limit (151) of channels realized by networks with total interaction zone in $O$ (Definition 35), and **$\epsilon$-implementable** if it is within $\epsilon$ of an implementable channel on all normal states and all $X\in\pi(\hat{\mathcal W})$, $\|X\|\le1$ (Definition 36, (152)). The FV-friendliness condition (153) (Definition 38); the represented box channel; the operators (K8) of the backward recursion.
--
--   **Formalization Note** The split property requires $\overline R\subset S$ (the printed $R\subset S$ would force type-I local algebras).
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 5, 9-10, 20, 33-34, 61-62, eq. (3), Section II F, eqs. (20)-(24), Section V C 1, Definitions 35, 36, 38, eq. (153), Appendix K

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell
import Definitions.hex_d2.hex_43.Def_QFTLocalOps_Box
import Definitions.hex_44.hex_e0.Def_QFTLocalOps_Causal

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-! # The Fewster-Verch framework, networks of FV schemes and implementability
(arXiv:2607.12976v2, Section II F, pp. 9-10; Section V, p. 20; Section V C 1, p. 33,
Definitions 35, 36; Appendix K, pp. 61-62; Section II B, eq. (3))

Representation-level model. The target is the free field `Φ` in a representation `π` on a Hilbert
space `H` (its represented local algebras are `A(O) = π(Ŵ(O))''`). Probes and ancillas are free
scalar fields on the same spacetime (standing assumption of Section V, p. 20), represented on the
separable infinite-dimensional Hilbert space `ℓ²(ℕ)`; the composite `H ⊗ ℓ²` is a Hilbert space
with a bilinear map `x ⊗ y` preserving inner products and with dense span (which determines it
up to unitary equivalence). A coupling with coupling zone `K` is a coupled AQFT on the composite
which coincides with the uncoupled one in the out-region `K⁺` and, through the scattering
morphism `Θ`, in the in-region `K⁻`; the scattering morphism is implemented by a unitary
(`Θ(Y) = V^* Y V`). Normal states are countable convex combinations of vector states. -/

/-- The separable infinite-dimensional Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

section Hilbert

variable {H₁ H₂ H : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H₁ H₂ H) in
/-- `H` is (a realisation of) the Hilbert tensor product `H₁ ⊗ H₂`: a bounded bilinear map
`(x, y) ↦ x ⊗ y` with `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨x, x'⟩⟨y, y'⟩` whose range spans a dense subspace. -/
structure TensorStr where
  tmul : H₁ →L[ℂ] H₂ →L[ℂ] H
  inner_tmul : ∀ x y x' y', inner ℂ (tmul x y) (tmul x' y') = inner ℂ x x' * inner ℂ y y'
  dense : Dense (Submodule.span ℂ (Set.range fun p : H₁ × H₂ => tmul p.1 p.2) : Set H)

/-- `Y = A ⊗ B` on `H₁ ⊗ H₂`. -/
def TensorStr.IsTensorOp (T : TensorStr H₁ H₂ H) (Y : H →L[ℂ] H) (A : H₁ →L[ℂ] H₁)
    (B : H₂ →L[ℂ] H₂) : Prop :=
  ∀ x y, Y (T.tmul x y) = T.tmul (A x) (B y)

variable (H) in
/-- A normal state on `B(H)`, `X ↦ Σ_k p_k ⟨v_k, X v_k⟩`: a countable convex combination of
vector states. -/
structure NormalState where
  p : ℕ → ℝ
  v : ℕ → H
  p_nonneg : ∀ k, 0 ≤ p k
  p_sum : HasSum p 1
  v_norm : ∀ k, ‖v k‖ = 1

/-- The value `ρ(X)` of a normal state. -/
noncomputable def NormalState.eval (ρ : NormalState H) (X : H →L[ℂ] H) : ℂ :=
  ∑' k, (ρ.p k : ℂ) * inner ℂ (ρ.v k) (X (ρ.v k))

/-- `X = (id ⊗ ρ)(Y)` (partial expectation in the normal state `ρ` of the second factor,
`η_ρ(A ⊗ B) = ρ(B) A`): `⟨x, X x'⟩ = Σ_k p_k ⟨x ⊗ v_k, Y (x' ⊗ v_k)⟩`. -/
def TensorStr.IsPartialExpect (T : TensorStr H₁ H₂ H) (ρ : NormalState H₂) (Y : H →L[ℂ] H)
    (X : H₁ →L[ℂ] H₁) : Prop :=
  ∀ x x', inner ℂ x (X x') = ∑' k, (ρ.p k : ℂ) * inner ℂ (T.tmul x (ρ.v k)) (Y (T.tmul x' (ρ.v k)))

/-- `C ⊂ B(H)` is a type-I factor: a von Neumann algebra (`C = C''`, `*`-closed) with trivial
center which contains a minimal non-zero projection. -/
def IsTypeIFactor (C : Set (H →L[ℂ] H)) : Prop :=
  Set.centralizer (Set.centralizer C) = C ∧ (∀ X ∈ C, star X ∈ C) ∧
  (∀ X ∈ C, X ∈ Set.centralizer C → ∃ c : ℂ, X = c • 1) ∧
  ∃ P ∈ C, IsStarProjection P ∧ P ≠ 0 ∧
    ∀ Q ∈ C, IsStarProjection Q → Q * P = Q → Q = 0 ∨ Q = P

/-- `Ω` is a channel on `B(H)`: a unital completely positive map. -/
def IsChannel (Ω : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ Φc : CompletelyPositiveMap (H →L[ℂ] H) (H →L[ℂ] H), ⇑Φc = Ω ∧ Ω 1 = 1

/-- The scattering morphism `Θ(Y) = V^* Y V` implemented by a unitary `V`. -/
noncomputable def unitaryConj (V : H ≃ₗᵢ[ℂ] H) (Y : H →L[ℂ] H) : H →L[ℂ] H :=
  V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Y ∘L
    V.toContinuousLinearEquiv.toContinuousLinearMap

end Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

namespace FreeScalarQFT

variable {st : Spacetime E M} (Φ : FreeScalarQFT st) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The represented local von Neumann algebra `A(O) = π(Ŵ(O))''`. -/
def locVN (π : WeylRep H Φ.σ) (O : Set M) : Set (H →L[ℂ] H) :=
  Set.centralizer (Set.centralizer (π.toLin '' (Φ.Wloc O : Set Φ.Alg)))

/-- The split property (eq. (3)) of the represented free field: for a bounded region `R` and a
region `S` with `closure R ⊂ S` there is a type-I factor `C` with `A(R) ⊂ C ⊂ A(S)`. -/
def HasSplit (π : WeylRep H Φ.σ) : Prop :=
  ∀ R S : Set M, st.IsBoundedRegion R → st.IsRegion S → closure R ⊆ S →
    ∃ C : Set (H →L[ℂ] H), IsTypeIFactor C ∧ Φ.locVN π R ⊆ C ∧ C ⊆ Φ.locVN π S

/-- `ω` is a quasi-free state with distributional covariance: `ω(e^{iΦ(f)}) = e^{-Γ(f,f)/4}`
(eq. (79)) for a symmetric bilinear form `Γ` on test functions which is separately sequentially
continuous in the test-function topology. -/
def IsQuasiFreeState (ωs : Φ.Alg →ₗ[ℂ] ℂ) : Prop :=
  IsWeylState Φ.σ ωs ∧ ∃ Γ : (M → ℝ) → (M → ℝ) → ℝ,
    (∀ f ∈ testFun E M, ∀ g ∈ testFun E M, Γ f g = Γ g f) ∧
    (∀ f ∈ testFun E M, ∀ g ∈ testFun E M, ∀ h ∈ testFun E M, ∀ c : ℝ,
      Γ (c • f + g) h = c * Γ f h + Γ g h) ∧
    (∀ (u : ℕ → M → ℝ) (f : M → ℝ), (∀ n, u n ∈ testFun E M) → f ∈ testFun E M →
      TestTendsto E atTop u f → ∀ g ∈ testFun E M, Tendsto (fun n => Γ (u n) g) atTop (𝓝 (Γ f g))) ∧
    ∀ f : testFun E M, ωs (Φ.weyl f) = Complex.exp (-(Γ f f : ℂ) / 4)

/-- `(H, π, v)` is a GNS triple of the state `ω`: `ω(w) = ⟨v, π(w) v⟩` and `v` is cyclic. -/
def IsGNS (ωs : Φ.Alg →ₗ[ℂ] ℂ) (π : WeylRep H Φ.σ) (v : H) : Prop :=
  (∀ w, inner ℂ v (π.toLin w v) = ωs w) ∧ Dense (Set.range fun w => π.toLin w v)

/-- A map `Λ` on `B(H)` is local to `U` (eq. (18), represented net): it acts trivially on
`A(U^⊥)`. -/
def IsLocalToRep (π : WeylRep H Φ.σ) (U : Set M) (Λ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ X ∈ Φ.locVN π (st.perp U), Λ X = X

/-- The represented box channel `Ω^π` on `B(H)` (Definition 25, eq. (128)), whose Kraus operators
are the images under `π` of those of the box channel on `Ŵ`. -/
noncomputable def boxChannelRep (π : WeylRep H Φ.σ) (S : BoxSetup E M) {Mo N : ℕ}
    (P : Behavior Mo N) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ a : Fin Mo, ∑ b : Fin Mo, ∑ α : Fin N, ∑ β : Fin N, (P a b α β : ℂ) •
    (star (π.toLin (Φ.Lam S.gA N α)) * star (π.toLin (Φ.Lam S.gB N β)) *
      π.toLin (Φ.weyl ((a : ℝ) • S.fA)) * π.toLin (Φ.weyl ((b : ℝ) • S.fB)) * X *
      π.toLin (Φ.weyl (-((b : ℝ) • S.fB))) * π.toLin (Φ.weyl (-((a : ℝ) • S.fA))) *
      π.toLin (Φ.Lam S.gB N β) * π.toLin (Φ.Lam S.gA N α))

end FreeScalarQFT

/-! ## FV schemes -/

namespace FreeScalarQFT

variable {st : Spacetime E M} (Φ : FreeScalarQFT st) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The uncoupled local algebra `U(R) = (A(R) ⊗ B(R))''` of target `Φ` (on `H`) and probe `Ψ`
(on `ℓ²`) on the composite `H ⊗ ℓ²`. -/
def uncoupledVN (π : WeylRep H Φ.σ) (Ψ : FreeScalarQFT st) (πP : WeylRep L2 Ψ.σ)
    (T : TensorStr H L2 L2) (R : Set M) : Set (L2 →L[ℂ] L2) :=
  Set.centralizer (Set.centralizer {Y | ∃ s t, Φ.Localizable s R ∧ Ψ.Localizable t R ∧
    T.IsTensorOp Y (π.toLin (W s)) (πP.toLin (W t))})

/-- `C` is a coupled AQFT on the composite space, coinciding with the uncoupled theory `U` in the
out-region `K⁺` and, via the scattering morphism `Θ = V^* • V` (i.e. `C(R) = Θ⁻¹(U(R))`), in the
in-region `K⁻` (Section II F): a net of von Neumann algebras over bounded regions with isotony,
microcausality and the timeslice property. The response maps agree on regions causally disjoint
from `K`, so the scattering morphism acts trivially on `U(L)` for `L ⊂ K^⊥` (p. 9, [5, Prop. 3.1]:
"Θ is local to K"). -/
def _root_.QFTLocalOps.Spacetime.IsCoupledTheory (st : Spacetime E M) (U : Set M → Set (L2 →L[ℂ] L2)) (K : Set M) (V : L2 ≃ₗᵢ[ℂ] L2)
    (C : Set M → Set (L2 →L[ℂ] L2)) : Prop :=
  (∀ R, st.IsBoundedRegion R → Set.centralizer (Set.centralizer (C R)) = C R ∧
    ∀ X ∈ C R, star X ∈ C R) ∧
  (∀ R T : Set M, st.IsBoundedRegion R → st.IsBoundedRegion T → R ⊆ T → C R ⊆ C T) ∧
  (∀ R T : Set M, st.IsBoundedRegion R → st.IsBoundedRegion T → st.Disj R T →
    ∀ a ∈ C R, ∀ b ∈ C T, a * b = b * a) ∧
  (∀ R : Set M, st.IsBoundedRegion R → ∀ T : Set M, st.IsBoundedRegion T → T ⊆ st.D R →
    C T ⊆ C R) ∧
  (∀ R, st.IsBoundedRegion R → R ⊆ st.outR K → C R = U R) ∧
  (∀ R, st.IsBoundedRegion R → R ⊆ st.inR K →
    C R = (fun Y => unitaryConj V.symm Y) '' U R) ∧
  (∀ R, st.IsBoundedRegion R → R ⊆ st.perp K → ∀ Y ∈ U R, unitaryConj V Y = Y)

/-- An FV scheme for the target `Φ` in the representation `π` with `A` outcomes (Section II F):
a free scalar probe field `Ψ` (Section V standing assumption) represented on `ℓ²`, the composite
`H ⊗ ℓ²`, a compact coupling zone `K`, a coupled theory with unitarily implemented scattering
morphism `Θ(Y) = V^* Y V`, a normal probe state `σ` and a probe POVM `(M_a)_a`. -/
structure FVScheme (π : WeylRep H Φ.σ) (A : ℕ) where
  Ψ : FreeScalarQFT st
  πP : WeylRep L2 Ψ.σ
  T : TensorStr H L2 L2
  K : Set M
  K_compact : IsCompact K
  V : L2 ≃ₗᵢ[ℂ] L2
  C : Set M → Set (L2 →L[ℂ] L2)
  coupled : st.IsCoupledTheory (Φ.uncoupledVN π Ψ πP T) K V C
  σP : NormalState L2
  Mp : Fin A → L2 →L[ℂ] L2
  Mp_povm : IsPOVM Mp

variable {Φ} in
/-- The scattering morphism `Θ(Y) = V^* Y V` of an FV scheme. -/
noncomputable def FVScheme.Θ {π : WeylRep H Φ.σ} {A : ℕ} (S : Φ.FVScheme π A)
    (Y : L2 →L[ℂ] L2) : L2 →L[ℂ] L2 :=
  unitaryConj S.V Y

variable {Φ} in
/-- `Ω` is the instrument induced by the FV scheme `S` (eq. (22)):
`Ω_a(X) = η_σ(Θ(X ⊗ M_a))`. -/
def FVScheme.Induces {π : WeylRep H Φ.σ} {A : ℕ} (S : Φ.FVScheme π A)
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ a (X : H →L[ℂ] H) (Y : L2 →L[ℂ] L2), S.T.IsTensorOp Y X (S.Mp a) →
    S.T.IsPartialExpect S.σP (S.Θ Y) (Ω a X)

/-- `Ω` admits an FV realization with coupling zone inside `O`. -/
def IsFVRealizableIn (π : WeylRep H Φ.σ) (O : Set M) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ S : Φ.FVScheme π A, S.K ⊆ O ∧ S.Induces Ω

/-- `Ω` is asymptotically FV-realizable in the representation `π` with coupling zones inside `O`
(eq. (24)): there is a net of FV schemes whose induced instruments `Ω^n` satisfy
`ω(Ω^n_a(X)) → ω(Ω_a(X))` for every `X ∈ π(Ŵ)` and every normal state `ω` (the folium of the GNS
state of `π`). Take `O = M` for no restriction on the coupling zones. -/
def IsAsympFVRealizableIn (π : WeylRep H Φ.σ) (O : Set M) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (S : ι → Φ.FVScheme π A)
    (Ωn : ι → Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)),
    (∀ i, (S i).K ⊆ O ∧ (S i).Induces (Ωn i)) ∧
    ∀ (ρ : NormalState H) (w : Φ.Alg) (a : Fin A),
      Tendsto (fun i => ρ.eval (Ωn i a (π.toLin w))) l (𝓝 (ρ.eval (Ω a (π.toLin w))))

/-! ## Networks of FV schemes and implementability (Section V C 1, Appendix K) -/

/-- A network of FV schemes (Section V C 1, Appendix K) acting on the target `Φ` (on `H`) and on
`m` probe and ancillary free fields `Ψ_i`, jointly represented by commuting representations on
`ℓ²` and initially in the normal state `φ`. There are `n` nodes with compact interaction zones
`O_1 ≺ … ≺ O_n`; node `j` has `A_j` outcomes and is, for every value of the outcomes `c(∧j)`
accessible to it (`∧j = {l : O_j ⊂ O_l^∨}`), either a coupling (one outcome; the scattering
morphism of a coupled theory of all fields that coincides with the uncoupled one outside `O_j`)
or a measurement of a POVM of the probes/ancillas localized in `O_j`, with Lüders update
`√N_c • √N_c` (eq. (K1); `√N_c` the positive square root of `1 ⊗ N_c`). As in Appendix K, a
measured field is one on which every later node acts trivially (each probe is measured once, after
its coupling; ancillas are measured through further FV schemes or at the end). Probes and ancillas
satisfy the split property. -/
structure FVNetwork (π : WeylRep H Φ.σ) where
  m : ℕ
  Ψ : Fin m → FreeScalarQFT st
  πE : (i : Fin m) → WeylRep L2 (Ψ i).σ
  πE_comm : ∀ i j, i ≠ j → ∀ w w', (πE i).toLin w * (πE j).toLin w' = (πE j).toLin w' * (πE i).toLin w
  split : ∀ i, (Ψ i).HasSplit (πE i)
  T : TensorStr H L2 L2
  φ : NormalState L2
  n : ℕ
  O : Fin n → Set M
  O_compact : ∀ j, IsCompact (O j)
  O_order : ∀ j k, j < k → st.Prec (O j) (O k)
  A : Fin n → ℕ
  node : (j : Fin n) → ((l : Fin n) → Fin (A l)) → Fin (A j) → (L2 →L[ℂ] L2) → (L2 →L[ℂ] L2)
  node_dep : ∀ j c c', (∀ l ∈ st.accessible O j, c l = c' l) → node j c = node j c'
  node_kind : ∀ j c,
    (A j = 1 ∧ ∃ (V : L2 ≃ₗᵢ[ℂ] L2) (C : Set M → Set (L2 →L[ℂ] L2)),
      st.IsCoupledTheory (fun R => Set.centralizer (Set.centralizer
        ({Y | ∃ s, Φ.Localizable s R ∧ T.IsTensorOp Y (π.toLin (W s)) 1} ∪
         {Y | ∃ i t, (Ψ i).Localizable t R ∧ T.IsTensorOp Y 1 ((πE i).toLin (W t))}))) (O j) V C ∧
      ∀ a, node j c a = unitaryConj V) ∨
    (∃ (I : Set (Fin m)) (N : Fin (A j) → L2 →L[ℂ] L2), IsPOVM N ∧
      (∀ a, N a ∈ Set.centralizer (Set.centralizer
        (⋃ i ∈ I, (πE i).toLin '' ((Ψ i).Wloc (O j) : Set (Ψ i).Alg)))) ∧
      (∀ k, j < k → ∀ i ∈ I, ∀ c' a' (Y Z : L2 →L[ℂ] L2), (∃ w, T.IsTensorOp Z 1 ((πE i).toLin w)) →
        node k c' a' (Y * Z) = node k c' a' Y * Z) ∧
      ∀ a, ∃ Ya Sa : L2 →L[ℂ] L2, T.IsTensorOp Ya 1 (N a) ∧ Sa.IsPositive ∧ Sa * Sa = Ya ∧
        ∀ Y, node j c a Y = Sa * Y * Sa)

variable {Φ} in
/-- The effective instrument of the network on target, probes and ancillas (eq. (K6)):
`Ω̂_c = Ω̂^{1,c(∧1)}_{c_1} ∘ … ∘ Ω̂^{n,c(∧n)}_{c_n}`. -/
noncomputable def FVNetwork.effInstr {π : WeylRep H Φ.σ} (N : Φ.FVNetwork π)
    (c : (l : Fin N.n) → Fin (N.A l)) : (L2 →L[ℂ] L2) → (L2 →L[ℂ] L2) :=
  (List.finRange N.n).foldr (fun j g => N.node j c (c j) ∘ g) id

variable {Φ} in
/-- `Ω` is the effective channel induced on the target by the network, after tracing out probes
and ancillas in their initial state: `Ω(X) = η_φ(Σ_c Ω̂_c(X ⊗ 1))`. -/
def FVNetwork.Induces {π : WeylRep H Φ.σ} (N : Φ.FVNetwork π)
    (Ω : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ (X : H →L[ℂ] H) (Y : L2 →L[ℂ] L2), N.T.IsTensorOp Y X 1 →
    N.T.IsPartialExpect N.φ (∑ c, N.effInstr c Y) (Ω X)

/-- Definition 35: the channel `Ω` on `B(H)` is implementable in the interaction zone `O`: it is
the limit (eq. (151)), on all normal states `ω` and all `X ∈ π(Ŵ)`, of a sequence of channels
`Ω_j` realized by networks of FV schemes with total interaction zone in `O`. -/
def IsImplementable (π : WeylRep H Φ.σ) (O : Set M) (Ω : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  IsChannel Ω ∧ ∃ (Nw : ℕ → Φ.FVNetwork π) (Ωj : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)),
    (∀ j, (∀ k, (Nw j).O k ⊆ O) ∧ (Nw j).Induces (Ωj j)) ∧
    ∀ (ρ : NormalState H) (w : Φ.Alg),
      Tendsto (fun j => ρ.eval (Ωj j (π.toLin w))) atTop (𝓝 (ρ.eval (Ω (π.toLin w))))

/-- Definition 36: `Ω` is `ϵ`-implementable in `O`: some channel `Ω̃` implementable in `O` satisfies
`|ω(Ω(X)) - ω(Ω̃(X))| ≤ ϵ` for all normal states `ω` and all `X ∈ π(Ŵ)` with `‖X‖ ≤ 1`
(eq. (152)). -/
def IsEpsImplementable (π : WeylRep H Φ.σ) (O : Set M) (ϵ : ℝ)
    (Ω : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ Ωt : (H →L[ℂ] H) → (H →L[ℂ] H), Φ.IsImplementable π O Ωt ∧
    ∀ (ρ : NormalState H) (w : Φ.Alg), ‖π.toLin w‖ ≤ 1 →
      ‖ρ.eval (Ω (π.toLin w)) - ρ.eval (Ωt (π.toLin w))‖ ≤ ϵ

end FreeScalarQFT

/-! ## FV-friendly box channels (eq. (153), Definition 38) -/

/-- Condition (153) inside `O`: compacts `Q^X, Q̃^X, T̃^X ⊂ O` with `T̃^X = closure T̃^X_0`,
`Q̃^X = closure Q̃^X_0` for regions `T̃^X_0, Q̃^X_0`, `T^X ⊂ D⁺(T̃^X_0) ∩ (T̃^X_0)⁺`,
`Q̃^X ⊂ (T^X)^∨`, `Q^X ⊂ D⁺(Q̃^X_0) ∩ (Q̃^X_0)⁺`, `S^X ⊂ (Q^X)^∨` (`X = A, B`). -/
def Spacetime.IsFVFriendly (st : Spacetime E M) (Z : Spacetime.BoxZones M) (O : Set M) : Prop :=
  ∀ X : Bool, ∃ Q Qt Tt Qt0 Tt0 : Set M,
    IsCompact Q ∧ IsCompact Qt ∧ IsCompact Tt ∧ Q ⊆ O ∧ Qt ⊆ O ∧ Tt ⊆ O ∧
    st.IsRegion Tt0 ∧ st.IsRegion Qt0 ∧ Tt = closure Tt0 ∧ Qt = closure Qt0 ∧
    (if X then Z.TA else Z.TB) ⊆ st.Dp Tt0 ∩ st.outR Tt0 ∧
    Qt ⊆ st.totalFuture (if X then Z.TA else Z.TB) ∧
    Q ⊆ st.Dp Qt0 ∩ st.outR Qt0 ∧
    (if X then Z.SA else Z.SB) ⊆ st.totalFuture Q

namespace FreeScalarQFT

variable {st : Spacetime E M} {Φ : FreeScalarQFT st} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : WeylRep H Φ.σ}

/-- The operators of eq. (K8): `backward Y 0 = O_n = Y` and
`backward Y (m+1) = O_{n-m-1} = Σ_{c_j} Ω̂^{j,c(∧j)}_{c_j}(O_j)` with `j = n - m` (1-based; node
`Fin` index `n - m - 1`), each `O_j` a function of the outcome vector `c` (depending on `c_1, …, c_j`
only). -/
noncomputable def FVNetwork.backward (N : Φ.FVNetwork π) (Y : L2 →L[ℂ] L2) :
    ℕ → ((l : Fin N.n) → Fin (N.A l)) → (L2 →L[ℂ] L2)
  | 0 => fun _ => Y
  | m + 1 => fun c =>
      if h : m < N.n then
        let j : Fin N.n := ⟨N.n - 1 - m, by omega⟩
        ∑ a : Fin (N.A j), N.node j (Function.update c j a) a
          (FVNetwork.backward N Y m (Function.update c j a))
      else FVNetwork.backward N Y m c

/-- The composite operators of environment field `i` (`1 ⊗ π_i(w)`). -/
def FVNetwork.envOps (N : Φ.FVNetwork π) (i : Fin N.m) : Set (L2 →L[ℂ] L2) :=
  {Y | ∃ w, N.T.IsTensorOp Y 1 ((N.πE i).toLin w)}

/-- Node `k` acts trivially on environment field `i`: every outcome map of the node commutes with
right multiplication by the operators of field `i`. -/
def FVNetwork.NodeTrivialOn (N : Φ.FVNetwork π) (k : Fin N.n) (i : Fin N.m) : Prop :=
  ∀ c a (Y Z : L2 →L[ℂ] L2), Z ∈ N.envOps i → N.node k c a (Y * Z) = N.node k c a Y * Z

/-- The composite local algebra `U(R)` of target, probes and ancillas of the network. -/
def FVNetwork.compositeVN (N : Φ.FVNetwork π) (R : Set M) : Set (L2 →L[ℂ] L2) :=
  Set.centralizer (Set.centralizer
    ({Y | ∃ s, Φ.Localizable s R ∧ N.T.IsTensorOp Y (π.toLin (W s)) 1} ∪
     {Y | ∃ i t, (N.Ψ i).Localizable t R ∧ N.T.IsTensorOp Y 1 ((N.πE i).toLin (W t))}))

end FreeScalarQFT

end QFTLocalOps


