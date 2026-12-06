-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.rep_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:18:28.402237+00:00
-- url     : https://prove2.me/submissions/bef0bcaf-62c3-42d6-b3b3-ffb5afb31549

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Theorems.hex_53.hex_47.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_twConj_equivalence
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (θ : G →* G) (x : G) :
    ∃ g : G, TwCl.rep (Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g) x : TwCl θ) = g⁻¹ * x * θ g := by
  have e : Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g)
      (Quot.out (Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g) x)) =
      Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g) x := Quot.out_eq _
  exact (twConj_equivalence θ).symm ((twConj_equivalence θ).eqvGen_iff.1 (Quot.eqvGen_exact e))
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
