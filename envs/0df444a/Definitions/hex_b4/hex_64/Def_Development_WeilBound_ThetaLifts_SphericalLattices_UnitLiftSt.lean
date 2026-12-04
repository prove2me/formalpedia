-- Prove2me | Definitions.hex_b4.hex_64.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:55:48.01727+00:00
-- url     : https://prove2.me/theorems/b464eb2f-d366-5296-84db-0686b9d3f84a
-- title:
--   Unit Lift St
-- statement:
--   Definitions and structural lemmas for Unit Lift St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnitLiftSt.lean

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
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
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas
end PositivityTheory.Sph
end


