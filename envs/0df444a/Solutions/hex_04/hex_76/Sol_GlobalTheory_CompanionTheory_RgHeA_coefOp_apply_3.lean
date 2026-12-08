-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RgHeA.coefOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:55:23.8728+00:00
-- url     : https://prove2.me/submissions/5cfad2c3-4b41-4600-8749-c3b9b84edcc7

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution (ν : Measure Γ) (τ : Γ → (H →L[ℂ] H)) (hτ : IsU τ) (f : Γ → ℂ) (hf : Integrable f ν) (b : H) :
    coefOp ν τ hτ f hf b = ∫ g, f g • τ g b ∂ν := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coefOp; first | rfl | simp_all | ring | omega | grind | aesop)
