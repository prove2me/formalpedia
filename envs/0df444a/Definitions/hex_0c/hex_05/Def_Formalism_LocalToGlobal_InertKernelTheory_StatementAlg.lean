-- Prove2me | Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
-- name    : Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:30.457152+00:00
-- url     : https://prove2.me/theorems/0c05b4c3-be7d-5fd6-82f8-61895db0b135
-- title:
--   Statement Alg
-- statement:
--   Definitions and structural lemmas for Statement Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/StatementAlg.lean

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_e7.hex_1b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_TaylorMvLinear
import Definitions.hex_1a.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EndoZInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
def CoefIn1 (f : ℂ → ℂ) (M : IntermediateField ℚ ℂ) : Prop :=
  ∀ k : ℕ, PowerSeries.coeff k (Formalism.L2.Th1.F.taylor0 f) ∈ M
def CoefInMv {n : Type} [Fintype n] [DecidableEq n] (F : (n → ℂ) → ℂ) (M : IntermediateField ℚ ℂ) : Prop :=
  ∀ ν : n →₀ ℕ, MvPowerSeries.coeff ν (taylorMv F) ∈ M
def AlgMv {n : Type} [Fintype n] [DecidableEq n] (F : (n → ℂ) → ℂ) : Prop :=
  ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ CoefInMv F M
def ThetaConstantTermCoefficient : Prop :=
  ∀ (L : PeriodPair) (ω₀ : ℂ), ω₀ ∈ L.lattice → ω₀ / 2 ∉ L.lattice →
    ∀ M : IntermediateField ℚ ℂ, L.g₂ ∈ M → L.g₃ ∈ M → Formalism.L2.Th1.F.s2 L ∈ M → L.weierstrassP (ω₀ / 2) ∈ M →
      CoefIn1 (Formalism.L2.Th1.F.th0 L (ω₀ / 2)) M
def Tens4Alg : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (θ : (n → ℂ) → ℂ), AnalyticOnNhd ℂ θ Set.univ → θ ≠ 0 →
    AlgMv (tens4 θ) → AlgMv θ
section Data
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
def kerB (B : Ker.Base D cc δ) : (Fin 4 × D.what₂.Tau → ℂ) → ℂ :=
  kernel4 B.L B.ω₀ B.lamM (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) B.gC
def KapAlg (B : Ker.Base D cc δ) : Prop := IsAlgebraic ℚ B.kappa
def KerAlg (B : Ker.Base D cc δ) : Prop := AlgMv (kerB B)
def IsTors (B : Ker.Base D cc δ) (x : D.what₂.Tau → ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℂ) • x ∈ B.lamM
def trM (B : Ker.Base D cc δ) (x : D.what₂.Tau → ℂ) (θ : (D.what₂.Tau → ℂ) → ℂ) : (D.what₂.Tau → ℂ) → ℂ :=
  Formalism.L2.Th1.H.opU (matH (Ker.hOne B.L D.what₂.Tau)) x θ
def diag4 (x : D.what₂.Tau → ℂ) : Fin 4 × D.what₂.Tau → ℂ := fun w => x w.2
def KerTransAlg (B : Ker.Base D cc δ) : Prop :=
  ∀ x, IsTors B x →
    AlgMv (Formalism.L2.Th1.H.opU (stdH B.L (Fin 4 × D.what₂.Tau)) (diag4 x) (kerB B))
end Data
def ThMMAlg : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Ker.Base D cc δ), B.StdOK → KapAlg B → KerAlg B → AlgMv B.thMM
def ThMMTransAlg : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Ker.Base D cc δ), B.StdOK → KapAlg B → KerTransAlg B →
    ∀ x, IsTors B x → AlgMv (trM B x B.thMM)
end Formalism.L2.KerInert


