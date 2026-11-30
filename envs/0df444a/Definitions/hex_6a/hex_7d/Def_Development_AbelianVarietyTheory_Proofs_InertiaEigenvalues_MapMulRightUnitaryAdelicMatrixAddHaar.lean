-- Prove2me | Definitions.hex_6a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryAdelicMatrixAddHaar
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryAdelicMatrixAddHaar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:54:22.059772+00:00
-- url     : https://prove2.me/theorems/6a7d70a5-e0ac-58eb-9298-fa74179663d1
-- title:
--   Map Mul Right Unitary Adelic Matrix Add Haar
-- statement:
--   Definitions and structural lemmas for Map Mul Right Unitary Adelic Matrix Add Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMulRightUnitaryAdelicMatrixAddHaar.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_d6.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdelicModulus
end GlobalTheory.AdelicModulus


