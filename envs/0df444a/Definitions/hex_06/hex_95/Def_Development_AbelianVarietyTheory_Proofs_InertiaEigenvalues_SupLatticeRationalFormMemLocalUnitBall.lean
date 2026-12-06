-- Prove2me | Definitions.hex_06.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBall
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBall
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:09:44.941286+00:00
-- url     : https://prove2.me/theorems/0695cbc5-a40b-5c23-ace9-c979e3b6ff3b
-- title:
--   Sup Lattice Rational Form Mem Local Unit Ball
-- statement:
--   Definitions and structural lemmas for Sup Lattice Rational Form Mem Local Unit Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupLatticeRationalFormMemLocalUnitBall.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.GeoTie


