-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localization_eq_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:58.258821+00:00
-- url     : https://prove2.me/submissions/d2edc457-aa2f-460f-9f28-83ce2bc27278

import Mathlib
import Definitions.hex_db.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColLoc
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Theorems.hex_6f.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_localization_iff_localizationAtPlace
import Theorems.hex_74.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_localization_latticeOf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (w : D.what₂.places.Pl) (Q : HLat D.what₂.LL) {n : ℕ} (e : Q.ι ≃ Fin n)
    (γ : Matrix (Fin n) (Fin n) D.what₂.LL) (h : LocBasis D w Q e γ) :
    localization₂ (D.plEq w).asIdeal Q.L =
      localization₂ (D.plEq w).asIdeal (latOf (K := D.what₂.LL) fun a : Fin n => ∑ i, γ i a • Q.b (e.symm i)) := by
  ext x
  rw [mem_localization_iff_localizationAtPlace, h.2, mem_localization_latticeOf_iff]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
