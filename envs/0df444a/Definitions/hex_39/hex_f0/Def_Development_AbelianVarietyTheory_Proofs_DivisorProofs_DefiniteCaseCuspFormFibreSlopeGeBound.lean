-- Prove2me | Definitions.hex_39.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:48:29.950478+00:00
-- url     : https://prove2.me/theorems/39f043c8-9d95-5786-b4f3-5c6d90723a78
-- title:
--   Definite Case Cusp Form Fibre Slope Ge Bound
-- statement:
--   Definitions and structural lemmas for Definite Case Cusp Form Fibre Slope Ge Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCaseCuspFormFibreSlopeGeBound.lean

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDefiniteRationalPointDataComponentStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPoStatement
import Definitions.hex_23.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoordinatesFormsAndFibreNormBoundStatement
import Definitions.hex_89.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDualDetLieEqNegFlatSectionDegreeStatement
import Definitions.hex_cb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDegreeGeHalfDetLieDefinitePointStatement
import Definitions.hex_90.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatricesStatement
import Definitions.hex_32.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeDualWeylFibreLatticeGeStatement
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeOfLocalMatrixFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
namespace GlobalTheory.DefFibre
end GlobalTheory.DefFibre


