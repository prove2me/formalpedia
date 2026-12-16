-- Prove2me | Definitions.hex_23.hex_80.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocDataV
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_LocDataV
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:08:28.619051+00:00
-- url     : https://prove2.me/theorems/2380c578-19f3-55e7-881e-13f3a0eb0ab8
-- title:
--   Loc Data V
-- statement:
--   Definitions and structural lemmas for Loc Data V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LocDataV.lean

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_70.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExistsStatement
import Definitions.hex_84.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnimodularHermitianFrameCoordinatesStatement
import Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSchroedingerFamilyAtPlaceStatement
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWeilOperatorsSupportedAtPlaceStatement
import Definitions.hex_3f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperatorStatement
import Definitions.hex_cf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeVacuumFixedAndUniqueStatement
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBothStabilisersFixVacuumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.KFinLoc
end PositivityTheory.Sph
end


