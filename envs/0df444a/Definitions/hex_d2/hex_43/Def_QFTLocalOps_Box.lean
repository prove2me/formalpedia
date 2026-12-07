-- Prove2me | Definitions.hex_d2.hex_43.Def_QFTLocalOps_Box
-- name    : QFTLocalOps_Box
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:28.245857+00:00
-- url     : https://prove2.me/theorems/d243f0f0-6288-5f31-8abc-f9eec490c5f7
-- title:
--   Bell setups, box setups, box channels, compatibility, U property; index sets of Appendix K
-- statement:
--   **Bell setup** around $O$ (Definition 22): regions $R^X_\pm\subset O^\pm$, $U^X$ ($X=A,B$) with $R^X_+\subset D^+(R^X_-)$, $U^X\subset R^X_-$, $R^A_+\perp R^B_+$, $U^A\perp R^B_-$, $U^B\perp R^A_-$ (104); spacelike if also $R^A_-\perp R^B_-$ (105).
--
--   **Box setup** (Definition 24): compacts $S^X,T^X$ and test functions $f^X,g^X$ with $\operatorname{supp}f^X\subset S^X$, $\operatorname{supp}g^X\subset T^X$, $S^X\subset(T^X)^\vee$, $S^A\perp S^B$, $T^A\perp T^B$ (126); spacelike if also $T^A\perp S^B$, $T^B\perp S^A$ (127).
--
--   **Box channel** with distribution $P$ (Definition 25):
--   $$\Omega=\sum_{a,b,\alpha,\beta}P(a,b|\alpha,\beta)\,\Omega^A_\alpha\circ\Omega^B_\beta\circ D_{af^A}\circ D_{bf^B},$$
--   with $D_f=e^{i\Phi(f)}\bullet e^{-i\Phi(f)}$, $\Omega^{f,n}_\gamma=(\Lambda^{f,n}_\gamma)^*\bullet\Lambda^{f,n}_\gamma$, $\Lambda^{f,n}_\gamma=\frac1n\sum_{k<n}e^{i2\pi k(\gamma-\Phi(f))/n}$ (114)-(115), $\Omega^X=\Omega^{g^X,N}$. **Compatibility** (Definition 28, (135)) and the **U property** (Definition 30). Index sets $X_j$ of (K4)-(K5).
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 25-31, 61-62, Definitions 22, 24, 25, 28, 30, eqs. (104), (105), (114), (115), (126)-(128), (135), (K4)-(K5)

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-! # Bell setups, box setups and box channels
(arXiv:2607.12976v2, Section V B, pp. 25-31: Definitions 22, 24, 25, 28, 30, eqs. (114)-(115))
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

namespace Spacetime

variable (st : Spacetime E M)

/-- Regions `R^A_±, R^B_±, U^A, U^B` (Alice's and Bob's) used in a Bell experiment. -/
structure BellRegions (M : Type*) where
  RAp : Set M
  RAm : Set M
  RBp : Set M
  RBm : Set M
  UA : Set M
  UB : Set M

/-- Definition 22 (Bell setup around `O`), eq. (104): `R^X_± ⊂ O^±`, `R^X_+ ⊂ D⁺(R^X_-)`,
`U^X ⊂ R^X_-` (`X = A, B`), `R^A_+ ⊥ R^B_+`, `U^A ⊥ R^B_-`, `U^B ⊥ R^A_-`; all six sets are
regions. -/
def IsBellSetup (O : Set M) (B : BellRegions M) : Prop :=
  st.IsRegion B.RAp ∧ st.IsRegion B.RAm ∧ st.IsRegion B.RBp ∧ st.IsRegion B.RBm ∧
  st.IsRegion B.UA ∧ st.IsRegion B.UB ∧
  B.RAp ⊆ st.outR O ∧ B.RAm ⊆ st.inR O ∧ B.RBp ⊆ st.outR O ∧ B.RBm ⊆ st.inR O ∧
  B.RAp ⊆ st.Dp B.RAm ∧ B.RBp ⊆ st.Dp B.RBm ∧ B.UA ⊆ B.RAm ∧ B.UB ⊆ B.RBm ∧
  st.Disj B.RAp B.RBp ∧ st.Disj B.UA B.RBm ∧ st.Disj B.UB B.RAm

/-- Definition 22: a spacelike Bell setup around `O`: in addition `R^A_- ⊥ R^B_-` (eq. (105)). -/
def IsSpacelikeBellSetup (O : Set M) (B : BellRegions M) : Prop :=
  st.IsBellSetup O B ∧ st.Disj B.RAm B.RBm

/-- The zones `S^A, S^B, T^A, T^B` of a box setup. -/
structure BoxZones (M : Type*) where
  SA : Set M
  SB : Set M
  TA : Set M
  TB : Set M

/-- The geometric conditions of Definition 24 (eq. (126)) on the zones: compact,
`S^X ⊂ (T^X)^∨`, `S^A ⊥ S^B`, `T^A ⊥ T^B`. -/
def IsBoxZones (Z : BoxZones M) : Prop :=
  IsCompact Z.SA ∧ IsCompact Z.SB ∧ IsCompact Z.TA ∧ IsCompact Z.TB ∧
  Z.SA ⊆ st.totalFuture Z.TA ∧ Z.SB ⊆ st.totalFuture Z.TB ∧
  st.Disj Z.SA Z.SB ∧ st.Disj Z.TA Z.TB

/-- Spacelike zones (eq. (127)): in addition `T^A ⊥ S^B`, `T^B ⊥ S^A`. -/
def IsSpacelikeBoxZones (Z : BoxZones M) : Prop :=
  st.IsBoxZones Z ∧ st.Disj Z.TA Z.SB ∧ st.Disj Z.TB Z.SA

/-- `⋃_X S^X ∪ T^X`. -/
def BoxZones.union (Z : BoxZones M) : Set M := Z.SA ∪ Z.SB ∪ Z.TA ∪ Z.TB

end Spacetime

/-- A box setup (Definition 24): zones `S^X, T^X` and test functions `f^X, g^X`. -/
structure BoxSetup (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  Z : Spacetime.BoxZones M
  fA : testFun E M
  fB : testFun E M
  gA : testFun E M
  gB : testFun E M

namespace Spacetime

variable (st : Spacetime E M)

/-- Definition 24, eq. (126): `supp f^X ⊂ S^X`, `supp g^X ⊂ T^X`, and the zone conditions. -/
def IsBoxSetup (S : BoxSetup E M) : Prop :=
  st.IsBoxZones S.Z ∧ tsupport (S.fA : M → ℝ) ⊆ S.Z.SA ∧ tsupport (S.fB : M → ℝ) ⊆ S.Z.SB ∧
  tsupport (S.gA : M → ℝ) ⊆ S.Z.TA ∧ tsupport (S.gB : M → ℝ) ⊆ S.Z.TB

/-- Definition 24: a spacelike box setup (eq. (127)). -/
def IsSpacelikeBoxSetup (S : BoxSetup E M) : Prop :=
  st.IsBoxSetup S ∧ st.Disj S.Z.TA S.Z.SB ∧ st.Disj S.Z.TB S.Z.SA

end Spacetime

namespace FreeScalarQFT

variable {st : Spacetime E M} (Φ : FreeScalarQFT st)

/-- The displacement channel `D_f(•) = e^{iΦ(f)} • e^{-iΦ(f)}` (eq. (114)). -/
noncomputable def disp (f : testFun E M) (w : Φ.Alg) : Φ.Alg :=
  Φ.mul (Φ.mul (Φ.weyl f) w) (Φ.weyl (-f))

/-- `Λ^{f,n}_γ = (1/n) Σ_{k=0}^{n-1} e^{i 2πk(γ - Φ(f))/n}` (eq. (115)). -/
noncomputable def Lam (f : testFun E M) (n : ℕ) (γ : ℕ) : Φ.Alg :=
  ∑ k : Fin n, ((1 / (n : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * k * γ / n : ℝ))) •
    Φ.weyl ((-(2 * Real.pi * k / n : ℝ)) • f)

/-- The Weyl instrument `Ω^{f,n}_γ(•) = (Λ^{f,n}_γ)^* • Λ^{f,n}_γ`, `γ = 0, …, n-1` (eq. (114)). -/
noncomputable def OmFN (f : testFun E M) (n : ℕ) (γ : ℕ) (w : Φ.Alg) : Φ.Alg :=
  Φ.mul (Φ.mul (wstar (Φ.Lam f n γ)) w) (Φ.Lam f n γ)

/-- The box channel with distribution `P` (Definition 25, eq. (128)):
`Ω = Σ_{a,b,α,β} P(a,b|α,β) Ω^A_α ∘ Ω^B_β ∘ D_{a f^A} ∘ D_{b f^B}`, with
`Ω^A = Ω^{g^A,N}`, `Ω^B = Ω^{g^B,N}`. -/
noncomputable def boxChannel (S : BoxSetup E M) {Mo N : ℕ} (P : Behavior Mo N) (w : Φ.Alg) :
    Φ.Alg :=
  ∑ a : Fin Mo, ∑ b : Fin Mo, ∑ α : Fin N, ∑ β : Fin N, (P a b α β : ℂ) •
    Φ.OmFN S.gA N α (Φ.OmFN S.gB N β
      (Φ.disp ((a : ℝ) • S.fA) (Φ.disp ((b : ℝ) • S.fB) w)))

/-- Definition 28 (Bell-box compatibility), eq. (135): there are `f̂^X ∈ C₀^∞(R^X_+)`,
`ĝ^X ∈ C₀^∞(U^X)` with `⟨f̂^X, E f^X⟩ = ⟨g^X, E ĝ^X⟩ = 1`, `⟨f̂^X, E g^X⟩ = ⟨f̂^X, E ĝ^X⟩ = 0`, and
`⟨s^A, E t^B⟩ = 0` for `s, t ∈ {f, f̂, g, ĝ}`. -/
def IsCompatible (B : Spacetime.BellRegions M) (S : BoxSetup E M) : Prop :=
  ∃ fhA fhB ghA ghB : testFun E M,
    tsupport (fhA : M → ℝ) ⊆ B.RAp ∧ tsupport (fhB : M → ℝ) ⊆ B.RBp ∧
    tsupport (ghA : M → ℝ) ⊆ B.UA ∧ tsupport (ghB : M → ℝ) ⊆ B.UB ∧
    Φ.symp fhA S.fA = 1 ∧ Φ.symp S.gA ghA = 1 ∧ Φ.symp fhA S.gA = 0 ∧ Φ.symp fhA ghA = 0 ∧
    Φ.symp fhB S.fB = 1 ∧ Φ.symp S.gB ghB = 1 ∧ Φ.symp fhB S.gB = 0 ∧ Φ.symp fhB ghB = 0 ∧
    ∀ s ∈ ({(S.fA : M → ℝ), (fhA : M → ℝ), (S.gA : M → ℝ), (ghA : M → ℝ)} : Set (M → ℝ)),
      ∀ t ∈ ({(S.fB : M → ℝ), (fhB : M → ℝ), (S.gB : M → ℝ), (ghB : M → ℝ)} : Set (M → ℝ)), Φ.symp s t = 0

/-- Definition 30 (U property): there is a spacelike box setup such that for every compact
`O ⊃ ⋃_X S^X ∪ T^X` there is a Bell setup around `O` compatible with it. -/
def HasUProperty : Prop :=
  ∃ S : BoxSetup E M, st.IsSpacelikeBoxSetup S ∧
    ∀ O : Set M, IsCompact O → S.Z.union ⊆ O →
      ∃ B : Spacetime.BellRegions M, st.IsBellSetup O B ∧ Φ.IsCompatible B S

end FreeScalarQFT

namespace Spacetime

variable (st : Spacetime E M)

/-! ## Index sets of Appendix K (eqs. (K4)-(K5)); network nodes are labelled `1, …, n`. -/

/-- `∧j = {l ∈ {1, …, n} : O_j ⊂ O_l^∨}`. -/
def accSet (O : ℕ → Set M) (n j : ℕ) : Set ℕ := {l | 1 ≤ l ∧ l ≤ n ∧ O j ⊆ st.totalFuture (O l)}

open Classical in
/-- One step of (K4)-(K5): `X_{j-1} = (X_j ∪ ∧j) ∖ {j}` if `O_j` is not causally disconnected from
`R^{X,j}_+`, and `X_j ∖ {j}` otherwise. -/
noncomputable def idxStep (O Rp : ℕ → Set M) (n j : ℕ) (S : Set ℕ) : Set ℕ :=
  if st.Disj (O j) (Rp j) then S \ {j} else (S ∪ st.accSet O n j) \ {j}

/-- `idxSeq m = X_{n-m}`, computed downwards from `X_n = ∅`. -/
noncomputable def idxSeq (O Rp : ℕ → Set M) (n : ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | m + 1 => st.idxStep O Rp n (n - m) (idxSeq O Rp n m)

/-- The index set `X_j` of (K4)-(K5) (with `X_n = ∅`) for the regions `R^{X,j}_+ = Rp j`. -/
noncomputable def idxSet (O Rp : ℕ → Set M) (n j : ℕ) : Set ℕ := st.idxSeq O Rp n (n - j)

end Spacetime

end QFTLocalOps


