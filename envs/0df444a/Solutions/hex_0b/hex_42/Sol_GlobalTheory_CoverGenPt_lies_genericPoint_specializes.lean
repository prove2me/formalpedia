-- Prove2me | solution 1 for GlobalTheory.CoverGenPt.lies_genericPoint_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:47.729003+00:00
-- url     : https://prove2.me/submissions/6f040f3b-6fb4-4266-a512-91f96bff07a7

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializes
import Theorems.hex_02.hex_48.Thm_GlobalTheory_CoverGenPt_fibre_map_genericPoint
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_CoverDeg_j_genericPoint
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoverGenPt
namespace GlobalTheory.CoverGenPt
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V V' : Cover Y) (π : V'.X ⟶ V.X), Lies V' V π → π (genericPoint V'.X) ⤳ genericPoint V.X := by
  intro F _ _ Y V V' π h
  obtain ⟨g, h₁, h₂⟩ := h
  refine specializes_of_eq ?_
  rw [← GlobalTheory.CoverDeg.j_genericPoint V', ← Scheme.Hom.comp_apply, ← h₁, Scheme.Hom.comp_apply, fibre_map_genericPoint g h₂, GlobalTheory.CoverDeg.j_genericPoint V]
end GlobalTheory.CoverGenPt
