-- Prove2me | Definitions.hex_1e.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKdilSteps
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKdilSteps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:29.793205+00:00
-- url     : https://prove2.me/theorems/1e262e89-7bac-5b78-bea0-0630b627c5e8
-- title:
--   Siegel Weil Kdil Steps
-- statement:
--   Definitions and structural lemmas for Siegel Weil Kdil Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKdilSteps.lean

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.SiegelWeilFormula.Kdil
def ThetaPt_k : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ), ∀ Φ ∈ d.sch, ∀ (x : d.G) (h : UA σ d.A.J),
  thetaSum F (d.om x (d.S h Φ)) = ∑' X : Matrix (Fin d.m) (Fin d.n) E, d.T (d.om x Φ) (mat h⁻¹ * incM F X)
def SplitDom_k : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d), ∀ w L, R.IsLocOp w L → ∀ Ψ ∈ R.away w, ∀ g : d.G,
  ∃ (y₀ : GR d.n) (Ψ' : Mx F E d.m d.n → ℂ),
    (∀ Φ ∈ d.sch, ∀ f, IsSw f → d.T Φ = R.tens w f Ψ → ∀ y, d.T (d.om (g * R.ι w y) Φ) = R.tens w (L (y₀ * y) f) Ψ') ∧
    ∀ δ : ℝ, 0 < δ → R.tens w (fun u => (Real.exp (-δ * sq u) : ℂ)) Ψ' ∈ d.schM
def DecompW_k : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d), ∀ w (g : d.G),
  ∃ (x : d.G) (y₀ : GR d.n), g = x * R.ι w y₀ ∧ d.cw w (inFrame d.b x) = 1
def ThetaBdd_k : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ), ∀ Fn ∈ d.schM, ∃ K : ℝ, ∀ h : UA σ d.A.J,
  Summable (fun X : Matrix (Fin d.m) (Fin d.n) E => ‖Fn (mat h⁻¹ * incM F X)‖) ∧
    ∑' X : Matrix (Fin d.m) (Fin d.n) E, ‖Fn (mat h⁻¹ * incM F X)‖ ≤ K
def LocFamG_k : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d), ∀ w L, R.IsLocOp w L →
  ∀ (X : Fin d.n → ℝ) (a : ℝ → GR d.n), (∀ t, IsDil X t (a t)) →
    ∃ Gf : GR d.n → ℂ → (Fin d.m → Fin d.n → ℂ) → ℂ, (∀ (y : GR d.n) (t : ℝ), Gf y t = L (y * a t) (fP 1)) ∧
    (∀ y u, DifferentiableOn ℂ (fun z => Gf y z u) (strip X)) ∧
    (∀ u, ContinuousOn (fun q : GR d.n × ℂ => Gf q.1 q.2 u) (Set.univ ×ˢ strip X)) ∧
    (∀ q ∈ (Set.univ : Set (GR d.n)) ×ˢ strip X, ∃ N ∈ 𝓝 q, ∃ C δ : ℝ, 0 < δ ∧ ∀ q' ∈ N, q'.2 ∈ strip X → ∀ u,
      ‖Gf q'.1 q'.2 u‖ ≤ C * Real.exp (-δ * sq u)) ∧
    ∀ y : GR d.n, ((mR y).toBlocks₂₂).det ≠ 0 → ∀ (r : ℕ) u,
      iteratedDeriv r (fun z => Gf y z u) 0 = L y (fP ((dil (2 * Real.pi) X ^ r) 1)) u
end PositivityTheory.SiegelWeilFormula.Kdil
end
end


