-- Prove2me | solution 1 for GlobalTheory.Unf.StCheck.sympl_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:41:44.2483+00:00
-- url     : https://prove2.me/submissions/46efd98f-47c2-41ae-9c8d-8e3ed4bb4777

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LinkSimil
import Theorems.hex_7f.hex_5a.Thm_GlobalTheory_Unf_StCheck_hO_ofAdj
import Theorems.hex_6f.hex_ca.Thm_GlobalTheory_Unf_StCheck_normSq_xi_ne_zero
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_FinTranslate_symplOH_skew
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_MixModel_symplOH_eq
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
import Theorems.hex_36.hex_fd.Thm_GlobalTheory_OrientedCoord_symplOH_eq
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_SplitScalar_symplOH_skew
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.StCheck
open GlobalTheory.Size (posSp)
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.StCheck
theorem _root_.solution (L L' S : HSp D) (τ : Matrix (Fin L.rank) (Fin L'.rank) D.host.E)
    (hτ : τᴴ ⬝ (L.gram ⬝ τ) = (-(D.host.xi0 * star D.host.xi0)) • L'.gram) (x y : WO S L') :
    symplOH L S (ofAdj L S ((rat τ : Mx D L.rank L'.rank) ⬝ x)) (ofAdj L S ((rat τ : Mx D L.rank L'.rank) ⬝ y)) =
      symplOH S L' x y := by
  rw [symplOH_eq, hO_ofAdj L L' S τ _ hτ, neg_div, div_self normSq_xi_ne_zero, map_neg, map_one, neg_one_mul, map_neg,
    ← symplOH_eq, symplOH_skew, neg_neg]
end GlobalTheory.Unf.StCheck
