-- Prove2me | Definitions.hex_81.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ThetaProducts_ThetaProd
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ThetaProducts_ThetaProd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:29.061832+00:00
-- url     : https://prove2.me/theorems/8114d757-0455-5e10-be8b-75ee5bbcc6b8
-- title:
--   Theta Prod
-- statement:
--   Definitions and structural lemmas for Theta Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ThetaProducts/ThetaProd.lean

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
namespace PositivityTheory.RgUd.Exp.ThetaPf
open GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.ThetaW
end PositivityTheory.RgUd.Exp.ThetaPf
end


