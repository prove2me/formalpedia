-- Prove2me | Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
-- name    : Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:10:13.960932+00:00
-- url     : https://prove2.me/theorems/43f77360-bfc0-5db6-97f0-f95481a4391f
-- title:
--   Arch Unimod
-- statement:
--   Definitions and structural lemmas for Arch Unimod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/ArchUnimod.lean

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.WeightKernel
def CuspAny : Prop :=
  ∀ (D : D7) (V : HSp D), Odd V.rank → ∀ (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V), NoFixed T →
    ∀ (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)), (∀ v, (μf v).IsHaarMeasure) →
    ∀ ff, IsTestFin T U μf ff → ∀ fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ,
      (∀ w, fa w ∈ CcArch D.sp.cm.sig V.gram w) → MainStatements.RegularCuspidalTrace.IsCuspFn (tensor D.sp.cm.sig V.gram fa ff)
def ArchGroup : Prop :=
  ∀ (D : D7) (V : HSp D) (w : InfinitePlace D.host.F) (τ : EmbOver D.host.E w),
    IsUGroup (archMat D.sp.cm.sig V.gram τ) (V.gram.map τ.1)
def ArchUnimod : Prop :=
  ∀ (D : D7) (V : HSp D) (w : InfinitePlace D.host.F) (μ : Measure (GArch D.sp.cm.sig V.gram w)),
    μ.IsHaarMeasure → μ.IsMulRightInvariant
def ArchZero : Prop :=
  ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ),
    (∀ w, fa w ∈ CcArch D.sp.cm.sig V.gram w) → IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff →
    (∀ fa' : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ, (∀ w, fa' w ∈ CcArch D.sp.cm.sig V.gram w) →
      MainStatements.RegularCuspidalTrace.IsCuspFn (tensor D.sp.cm.sig V.gram fa' ff)) →
    ∀ γ : GF V, IsRegSS γ.1.1 → ∀ (w : InfinitePlace D.host.F) (μw : Measure (GArch D.sp.cm.sig V.gram w))
      [μw.IsHaarMeasure] (ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ)))) [ds.IsHaarMeasure]
      [ds.IsMulRightInvariant], HasOrbInt μw (projArch D.sp.cm.sig V.gram w (rat V γ)) ds (fa w) 0 →
      GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.ZeroClause μ (tensor D.sp.cm.sig V.gram fa ff) (rat V γ)
end MainStatements.WeightKernel
end


