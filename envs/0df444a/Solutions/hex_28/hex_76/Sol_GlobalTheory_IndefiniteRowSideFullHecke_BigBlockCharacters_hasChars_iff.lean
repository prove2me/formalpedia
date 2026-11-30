-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters.hasChars_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:02:13.118725+00:00
-- url     : https://prove2.me/submissions/823f152e-1c59-4267-9546-d011cecc4c1d

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BigBlockCharacters
import Theorems.hex_9c.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BigBlockCharacters_v_pairDet_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters
open NumberField IsDedekindDomain
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {i d : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters
theorem _root_.solution {G : LogFGL v d} {u : Fin i → Fin d → C} (hu : IsSatFrame v u) (r : EReal) :
    HasChars G u r ↔ ∃ l : Fin i → Fin d → C, (∀ b, IsCharLog G (l b)) ∧ toE (v (pairDet l u)) ≤ r :=
  exists_congr fun l => and_congr_right fun _ =>
    ⟨fun h => h u (isFrameOf_self hu), fun h w hw => by rwa [v_pairDet_eq hu hw]⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters
