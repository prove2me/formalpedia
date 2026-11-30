-- Prove2me | solution 1 for GlobalTheory.FactorDepth.vX_vp_jX_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:54:44.777677+00:00
-- url     : https://prove2.me/submissions/a05ae928-5638-4434-89d0-9185250650b2

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa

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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
variable {T : CDVR} {p : ℕ} [Fact p.Prime] (X : ValExt T p)
namespace GlobalTheory.FactorDepth
theorem _root_.solution {r : T.V} (hr : IsUnit r) : vX_vp X (jX X r) = 0 := by
  obtain ⟨s, hs⟩ := hr.exists_right_inv
  have h : vX_vp X (jX X r) + vX_vp X (jX X s) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, hs, map_one, AddValuation.map_one]
  exact le_antisymm (h ▸ le_add_of_nonneg_right (isIntV_jX X s)) (isIntV_jX X r)
end GlobalTheory.FactorDepth
