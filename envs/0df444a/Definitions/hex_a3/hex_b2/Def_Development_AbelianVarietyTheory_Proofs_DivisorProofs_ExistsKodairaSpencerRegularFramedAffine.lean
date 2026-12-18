-- Prove2me | Definitions.hex_a3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerRegularFramedAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerRegularFramedAffine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T07:01:53.709199+00:00
-- url     : https://prove2.me/theorems/a3b2664e-2122-5427-a788-bfbdaa7cd156
-- title:
--   Exists Kodaira Spencer Regular Framed Affine
-- statement:
--   Definitions and structural lemmas for Exists Kodaira Spencer Regular Framed Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerRegularFramedAffine.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_8b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLogKodairaSpencerFrameChange
import Definitions.hex_97.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenInfInterior
import Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerInteriorAffineOpenStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapComp
import Definitions.hex_c2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRegularNearRigidBoundaryPointStatement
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
namespace GlobalTheory.KReg
end GlobalTheory.KReg


