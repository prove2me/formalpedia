-- Prove2me | Definitions.hex_21.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_AgreementOnBase
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_AgreementOnBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:31:57.876304+00:00
-- url     : https://prove2.me/theorems/216d16ec-0697-5293-9d7e-30fa1a094f39
-- title:
--   Agreement On Base
-- statement:
--   Definitions and structural lemmas for Agreement On Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/AgreementOnBase.lean

import Mathlib
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Theorems.hex_4d.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_isBlockMap_xV_ec1061a06ffa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
section Objects
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K]
  {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type}
  [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E}
def regularizedFlagPullbackLine (Pl : PlueckerData D) (H : HodgeData D) {M : XModel D} (S : LogLogRegularisationSetting M D.Xo (muLine H)) (B : ℕ)
    (t : ℝ) : HermLine Pl.ιY :=
  IndefiniteRowSideFullHecke.Inter.pullHerm Pl.isBlockMap_xV (muReg H S B t)
def flagFun (Pl : PlueckerData D) (H : HodgeData D) (Ba : AdaptedBasis H) {M : XModel D}
    (S : LogLogRegularisationSetting M D.Xo (muLine H)) (B : ℕ) {r : ℕ} (c : Fin r → ℝ)
    (N : Fin r → Fin D.flagDim0 → HermLine Pl.ιY) (t : ℝ) : ℝ :=
  ∑ m, c m * II _ Pl.ιY (Pl.flagPrime Ba) (D.n + 1 + D.flagDim0)
    (Fin.append (fun _ : Fin (D.n + 1) => regularizedFlagPullbackLine Pl H S B t) (N m))
def PPmuFib (Pl : PlueckerData D) (H : HodgeData D) (Ba : AdaptedBasis H) {M : XModel D}
    (S : LogLogRegularisationSetting M D.Xo (muLine H)) (B : ℕ) {r : ℕ} (c : Fin r → ℝ)
    (N : Fin r → Fin D.flagDim0 → HermLine Pl.ιY) : ℝ :=
  limUnder (𝓝[>] 0) (flagFun Pl H Ba S B c N)
def fibNum {Pl : PlueckerData D} {H : HodgeData D} {Ba : AdaptedBasis H} (G : GenFibre Pl.xV (Pl.flagPrime Ba))
    (J : IFamily G.Φ (fibreIdx Pl.ιY (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))))) {r : ℕ} (c : Fin r → ℝ)
    (N : Fin r → Fin D.flagDim0 → HermLine Pl.ιY) : ℝ :=
  ∑ m, c m * (J (fibreIdeal Sum.inl G) D.flagDim0 (fun j => fibreDeg Sum.inl (N m j).a) : ℝ)
end Objects
def AgreementOnBase.Statement : Prop :=
  ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
    (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D) (H : HodgeData D) (Ba : AdaptedBasis H)
    (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine H)) (B : ℕ) (G : GenFibre Pl.xV (Pl.flagPrime Ba))
    (J : IFamily G.Φ (fibreIdx Pl.ιY (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))))) (r : ℕ) (c : Fin r → ℝ)
    (N : Fin r → Fin D.flagDim0 → HermLine Pl.ιY),
    IsFieldIntersection J → (∀ m j, IsSmoothHerm (N m j)) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), IsSmoothHerm (muReg H S B t)) → ArLimExists H S B →
    Tendsto (flagFun Pl H Ba S B c N) (𝓝[>] 0) (𝓝 (fibNum G J c N * arLim H S B)) ∧
      PPmuFib Pl H Ba S B c N = fibNum G J c N * arLim H S B
section Inhabitants
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
open Line
abbrev lineS : LogLogRegularisationSetting lineModel (lineData zeroSystem zero_hII).Xo (muLine (lineHodge zeroSystem zero_hII)) :=
  lineRegT zeroSystem zero_hII
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit
end


