-- Prove2me | Definitions.hex_0a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerOfCohomologousCocycle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerOfCohomologousCocycle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:03:55.333248+00:00
-- url     : https://prove2.me/theorems/0a2839e6-3ae0-57e5-bc94-2999a20890f0
-- title:
--   Is Kodaira Spencer Of Cohomologous Cocycle
-- statement:
--   Definitions and structural lemmas for Is Kodaira Spencer Of Cohomologous Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsKodairaSpencerOfCohomologousCocycle.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivativeTransitionUnitsIsoLineBundles
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LogKSCoh
open GlobalTheory.LogKSLin
open GlobalTheory.Points (valR_eq valR_add valR_mul valR_res le_preimage_mono)
end GlobalTheory.LogKSCoh


