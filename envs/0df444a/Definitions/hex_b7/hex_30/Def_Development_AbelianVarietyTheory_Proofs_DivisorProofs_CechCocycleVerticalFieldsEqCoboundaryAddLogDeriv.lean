-- Prove2me | Definitions.hex_b7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleVerticalFieldsEqCoboundaryAddLogDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleVerticalFieldsEqCoboundaryAddLogDeriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:35:48.189154+00:00
-- url     : https://prove2.me/theorems/b730b8af-5b74-518d-84a8-dd627b6067be
-- title:
--   Cech Cocycle Vertical Fields Eq Coboundary Add Log Deriv
-- statement:
--   Definitions and structural lemmas for Cech Cocycle Vertical Fields Eq Coboundary Add Log Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechCocycleVerticalFieldsEqCoboundaryAddLogDeriv.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_20.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalVectorFieldUniqueCombinationBasisStatement
import Definitions.hex_ad.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleEqCoboundaryAddLogDerivativesAffineStatement
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_ZH_FormCount_valR_appLE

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
namespace GlobalTheory.KSCocycle
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory.LogKSLin
open GlobalTheory.Points (valR_eq valR_add valR_mul valR_res valR_appLE le_preimage_mono)
end GlobalTheory.KSCocycle


