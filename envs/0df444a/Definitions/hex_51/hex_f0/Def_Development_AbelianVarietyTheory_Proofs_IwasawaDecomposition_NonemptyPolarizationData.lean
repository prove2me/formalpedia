-- Prove2me | Definitions.hex_51.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:37:32.550434+00:00
-- url     : https://prove2.me/theorems/51f083af-72cf-54f9-8699-e91cb2f13275
-- title:
--   Nonempty Polarization Data
-- statement:
--   Definitions and structural lemmas for Nonempty Polarization Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyPolarizationData.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_17.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoPolPull
import Definitions.hex_32.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyAmple
import Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKaehlerFormCongr
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfCover
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_AmpleKaehler_exists_ample_model
import Theorems.hex_1b.hex_2c.Thm_GlobalTheory_AmpleSeparateOverRing_exists_ample_model
import Theorems.hex_c3.hex_59.Thm_GlobalTheory_ConjExph_exists_exph_conjComm
import Theorems.hex_57.hex_b7.Thm_GlobalTheory_ShFam_RelAmpleFlag_eventually_ample
import Theorems.hex_6d.hex_5a.Thm_GlobalTheory_ShFam_lbIso_polPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
section
local notation "T_base" => GlobalTheory.ShFam.lbIso_polPull
local notation "T_rel" => GlobalTheory.ShFam.RelAmpleFlag.eventually_ample
local notation "T_ab" => GlobalTheory.AmpleKaehler.exists_ample_model
local notation "T_fam" => GlobalTheory.ConjExph.exists_exph_conjComm
end


