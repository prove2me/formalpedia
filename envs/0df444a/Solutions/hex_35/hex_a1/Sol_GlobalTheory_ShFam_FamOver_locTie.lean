-- Prove2me | solution 1 for GlobalTheory.ShFam.FamOver.locTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:14.514854+00:00
-- url     : https://prove2.me/submissions/b1480021-4792-4d6e-9f0f-91b39771e00c

import Mathlib
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PeriodComparisonProvisional
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
import Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Theorems.hex_ad.hex_75.Thm_GlobalTheory_ShFam_LocTie_localTie_of_provisional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
open GlobalTheory.ShFam.FamOver
variable {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ} (Φ : FamOver Q T h c)
namespace GlobalTheory.ShFam.FamOver
theorem _root_.solution : LocTie h Φ.k := by
  obtain ⟨I, dat, hI, iW, -, h1, h2, h3⟩ := Φ.prov
  exact LocTie.localTie_of_provisional (cutSt _) (resSt _) h1 h2 h3
end GlobalTheory.ShFam.FamOver
