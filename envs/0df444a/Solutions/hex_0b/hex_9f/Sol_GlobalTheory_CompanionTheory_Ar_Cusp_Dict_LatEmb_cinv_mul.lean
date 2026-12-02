-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb.cinv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:33:32.608554+00:00
-- url     : https://prove2.me/submissions/3b70a254-74df-482a-9989-40b9647fe3df

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_98.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLattice
import Theorems.hex_82.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatEmb_sgI_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ}
open GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb
variable (C : LatEmb F)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb
theorem _root_.solution {M : Matrix (Fin (j + j')) (Sg j j') ℂ} {τ : Ψ} (hu : Mᴴ * C.sgr τ * M = sgI j j') :
    C.cinv M τ * M = 1 := by
  unfold cinv
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hu, sgI_mul_self]
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb
