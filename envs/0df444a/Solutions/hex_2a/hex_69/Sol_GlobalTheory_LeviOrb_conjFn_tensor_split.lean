-- Prove2me | solution 1 for GlobalTheory.LeviOrb.conjFn_tensor_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:41:34.822062+00:00
-- url     : https://prove2.me/submissions/9b069515-89f6-4fc6-af46-0cce3ad74ac2

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_f9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerRegularLeviCommutativeNoncompactStatement
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_74.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolicStatement
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationCoefficientsInvariantStatement
import Definitions.hex_56.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompactStatement
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishingStatement
import Definitions.hex_14.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingProjectionStatement
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModel
import Theorems.hex_1e.hex_5f.Thm_GlobalTheory_LeviOrb_tensor_split
import Theorems.hex_95.hex_33.Thm_GlobalTheory_LeviOrb_proj_conj_at
import Theorems.hex_34.hex_45.Thm_GlobalTheory_LeviOrb_proj_conj_away
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_LeviOrb_projArch_conj
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviOrb
variable {D : D7} {V : HSp D}
variable (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (x : ∀ v : S, GLoc D.sp.cm.sig V.gram v)
  (bb : awayPts D.sp.cm.sig V.gram S) (g : GAd D.sp.cm.sig V.gram)
namespace GlobalTheory.LeviOrb
theorem _root_.solution (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ)
    (hff : IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff) :
    conjFn g (tensor D.sp.cm.sig V.gram fa ff) (embAt D.sp.cm.sig V.gram S x * bb) =
      (∏ v : S, ff v ((x v)⁻¹ * proj D.sp.cm.sig V.gram v g * x v)) *
        ((∏ w, fa w (projArch D.sp.cm.sig V.gram w ((bb : GAd D.sp.cm.sig V.gram)⁻¹ * g * bb))) *
          ∏ᶠ (v) (_ : v ∈ (S : Set (HeightOneSpectrum (𝓞 D.host.F)))ᶜ),
            ff v (proj D.sp.cm.sig V.gram v ((bb : GAd D.sp.cm.sig V.gram)⁻¹ * g * bb))) := by
  rw [conjFn, tensor_split fa ff hff S]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by rw [proj_conj_at]
  · congr 1
    · exact Finset.prod_congr rfl fun w _ => by rw [projArch_conj]
    · exact finprod_mem_congr rfl fun v hv => by rw [proj_conj_away S x bb g hv]
end GlobalTheory.LeviOrb
