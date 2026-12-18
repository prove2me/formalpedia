-- Prove2me | solution 1 for GlobalTheory.T.admissible_models_of_ht_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:56:00.599706+00:00
-- url     : https://prove2.me/submissions/ecf49c87-fe63-4f9d-9d8e-63589e45f46f

import Mathlib
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_c2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBoundStatement
import Theorems.hex_6d.hex_7b.Thm_GlobalTheory_ShFam_Pad_admEx_of_htBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HTBoundSt → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A), AdmEx S κ := by
  first | exact @GlobalTheory.ShFam.Pad.admEx_of_htBound | exact GlobalTheory.ShFam.Pad.admEx_of_htBound | (intros; apply GlobalTheory.ShFam.Pad.admEx_of_htBound <;> assumption)
end _root_.GlobalTheory.T
