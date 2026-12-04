-- Prove2me | Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:48:27.603837+00:00
-- url     : https://prove2.me/theorems/537f90d5-b984-53f8-9ffe-45d7b03ca811
-- title:
--   Irred St
-- statement:
--   Definitions and structural lemmas for Irred St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/IrredSt.lean

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
namespace MainStatements.Flath2
def IrredSt : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (ρ : G →* (H →L[ℂ] H)), IsUnitaryRep ρ → ∀ a Q : H →L[ℂ] H,
  (∀ S : H →L[ℂ] H, (∀ g, S * ρ g = ρ g * S) → S * a = a * S) → (∀ g, Q * ρ g = ρ g * Q) →
  IsCompactOperator (a * Q) → a * Q ≠ 0 → ∃ W, IsIrredSubrep ρ W
def CompSt : Prop := ∀ (D : D7) (V : HSp D) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : GA D V →* (H →L[ℂ] H)), IsIrrUnitary π → ∀ (w : InfinitePlace D.host.F) (W : Submodule ℂ H),
  IsIrredSubrep (π.comp (embArch D.sp.cm.sig V.gram w)) W →
    ∃ δ : IrrU (GArch D.sp.cm.sig V.gram w), IsIsotypic δ.π (π.comp (embArch D.sp.cm.sig V.gram w))
def CptSt : Prop := GlobalTheory.Published.CuspTraceClass → ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : GA D V →* (H →L[ℂ] H)), IsIrrUnitary π →
  mCusp V μ π ≠ 0 → ∀ f ∈ CcGA V, IsCompactOperator (repOp π μ f)
def AdmSt : Prop := ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μ : Measure (GA D V)) [μ.IsHaarMeasure]
  (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : GA D V →* (H →L[ℂ] H)), IsUnitaryRep π →
  (∀ f ∈ CcGA V, IsCompactOperator (repOp π μ f)) → ∀ hU : IsSubrep π ⊤, IsAdmissible (finPartDSSm M hU)
end MainStatements.Flath2


