-- Prove2me | Definitions.hex_fa.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_WeightFactorEqAutomorphy
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_WeightFactorEqAutomorphy
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:04:41.26771+00:00
-- url     : https://prove2.me/theorems/fa4816fd-ab32-548e-95cd-0ee52683b283
-- title:
--   Weight Factor Eq Automorphy
-- statement:
--   Definitions and structural lemmas for Weight Factor Eq Automorphy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/WeightFactorEqAutomorphy.lean

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
import Definitions.hex_71.hex_ed.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocForm
import Definitions.hex_75.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SmulOneConj
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.SiegelWeilFormula.Kdil
open PositivityTheory.Rg.Sw.Glob (aC ptZ jC gC actZ jF IsSiegel gZf)
open Matrix
variable {n : ℕ}
def Gf (e : ℤ) (p q : ℕ) (t : ℝ) {m : ℕ} (X : Fin n → ℝ) (y : GR n) (z : ℂ) (u : Fin m → Fin n → ℂ) : ℂ :=
  jC e p q y X z * gC (fun _ : Fin m => true) t (2 * Real.pi) (ptZ y X z Complex.I) (ptZ y X z (-Complex.I)) u
def GfBound : Prop := ∀ (m n : ℕ) (e : ℤ) (p q : ℕ) (t : ℝ) (X : Fin n → ℝ), |t| = 2 * Real.pi →
  (∀ (y : GR n) u, DifferentiableOn ℂ (fun z => Gf e p q t (m := m) X y z u) (strip X)) ∧
  ContinuousOn (fun p' : GR n × ℂ × (Fin m → Fin n → ℂ) => Gf e p q t X p'.1 p'.2.1 p'.2.2)
    (Set.univ ×ˢ (strip X ×ˢ Set.univ)) ∧
  ∀ (y₀ : GR n) (z₀ : ℂ), z₀ ∈ strip X → ∃ (N : Set (GR n × ℂ)) (δ C : ℝ), N ∈ 𝓝 (y₀, z₀) ∧ 0 < δ ∧
    ∀ p' ∈ N, p'.2 ∈ strip X → ∀ u : Fin m → Fin n → ℂ,
      ‖Gf e p q t X p'.1 p'.2 u‖ ≤ C * Real.exp (-(δ * ∑ a, ∑ j, ‖u a j‖ ^ 2))
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.SiegelWeilFormula.Kdil
end


