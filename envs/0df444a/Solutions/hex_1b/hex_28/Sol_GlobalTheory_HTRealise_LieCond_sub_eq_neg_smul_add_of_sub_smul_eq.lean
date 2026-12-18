-- Prove2me | solution 1 for GlobalTheory.HTRealise.LieCond.sub_eq_neg_smul_add_of_sub_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:22:33.917516+00:00
-- url     : https://prove2.me/submissions/efe0f3c7-a252-4ee6-9e9c-9de7861e501c

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationLieOfMapIntoHodge
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTRealise GlobalTheory.HTRealise.LieCond
namespace GlobalTheory.HTRealise.LieCond
theorem _root_.solution {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (u u' S X : V) (a : k)
    (h : u' - a • X = u) : u - S = (-a) • X + (u' - S) := by
  rw [← h, neg_smul]
  abel
end GlobalTheory.HTRealise.LieCond
