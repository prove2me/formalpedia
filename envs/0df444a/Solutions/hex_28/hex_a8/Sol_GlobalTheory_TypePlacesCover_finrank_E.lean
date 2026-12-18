-- Prove2me | solution 1 for GlobalTheory.TypePlacesCover.finrank_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T10:14:32.677167+00:00
-- url     : https://prove2.me/submissions/d8f6b008-cafb-48cc-9f87-da3202d8f7e7

import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodPlacesAllStates
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesCover
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
namespace GlobalTheory.TypePlacesCover
theorem _root_.solution (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by
  have h1 : Module.finrank ℚ D.host.E = 4 * D.R.ord := D.host.finrank_cmField
  have h5 : D.R.f = 2 * D.R.ord := rfl
  rw [h1, h5]; ring
end GlobalTheory.TypePlacesCover
