-- Prove2me | Definitions.hex_ac.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ABetaH
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ABetaH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T05:04:55.793056+00:00
-- url     : https://prove2.me/theorems/ac1e1dd6-3fbe-50ca-8203-18ddadd7469f
-- title:
--   ABeta H
-- statement:
--   Definitions and structural lemmas for ABeta H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/ABetaH.lean

import Mathlib
import Definitions.hex_6f.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntIntCast
import Theorems.hex_2e.hex_29.Thm_GlobalTheory_AdelicSim_inAf_mem
import Theorems.hex_ed.hex_79.Thm_GlobalTheory_AdelicSim_inAf_nsmul
import Theorems.hex_7b.hex_46.Thm_GlobalTheory_HeckeApprox_inAf_mem
import Theorems.hex_e2.hex_c1.Thm_GlobalTheory_HeckeApprox_inAf_nsmul
import Theorems.hex_2e.hex_6a.Thm_GlobalTheory_HeckeApprox_inAf_sub
import Theorems.hex_22.hex_81.Thm_GlobalTheory_LKGeo_DenEnd_inAf_mem
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_LKGeo_ModLim_inAf_mem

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open GlobalTheory.HeckeApprox (inAf_sub inAf_nsmul inAf_mem inAfH)
open scoped TensorProduct
namespace UpperTheory.Gal.FiniteEtaleModels
end UpperTheory.Gal.FiniteEtaleModels


