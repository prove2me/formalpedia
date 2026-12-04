-- Prove2me | Definitions.hex_4e.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:56.44365+00:00
-- url     : https://prove2.me/theorems/4e78777b-48ae-5cfb-9c9d-723451eba09f
-- title:
--   TWeyl Of
-- statement:
--   Definitions and structural lemmas for TWeyl Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeylTheta/TWeylOf.lean

import Definitions.hex_91.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_THeis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.TW
def Uniq : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : SD σ), ∀ ν : Measure (Mx F E d.m d.n), ν.IsAddHaarMeasure →
  ∀ Λ : d.Fn →ₗ[ℂ] ℂ, Λ ∈ (adeleClass F).adm d.κ →
    (∀ Z : Mx F E d.m d.n, ∀ Φ ∈ d.sch, Λ (d.dd.rho d.B.ψ (Z * (incM F d.b.1.toCols₂)ᵀ) Φ) = Λ Φ) →
    ∃ C : ℂ, ∀ Φ ∈ d.sch, Λ Φ = C * ∫ Z, d.T Φ Z ∂ν
def UpTo : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : SD σ), ∀ ν : Measure (Mx F E d.m d.n), ν.IsAddHaarMeasure → ∀ ε w, d.IsW ε w → ∃ C : ℂ, ∀ Φ ∈ d.sch,
  ∀ X, d.T (d.om w Φ) X = C * ∫ Z, d.B.ψ (((ε : ℤ) : AF F) * d.tt (d.gram X Z)) * d.T Φ Z ∂ν
def Poisson : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : SD σ), ∀ ν, d.IsCov ν → ∀ ε : ℤˣ, ∀ f ∈ d.schM,
  ∑' X : Matrix (Fin d.m) (Fin d.n) E, ∫ Z, d.B.ψ (((ε : ℤ) : AF F) * d.tt (d.gram (incM F X) Z)) * f Z ∂ν =
    ∑' X : Matrix (Fin d.m) (Fin d.n) E, f (incM F X)
def ThetaW : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : SD σ), (∀ ε w, d.IsW ε w → ∀ Φ ∈ d.sch, d.om w Φ ∈ d.sch ∧ thetaSum F (d.om w Φ) = thetaSum F Φ) ∧
  ∃ Φ ∈ d.sch, thetaSum F Φ ≠ 0
end PositivityTheory.SiegelWeilFormula.TW
end


