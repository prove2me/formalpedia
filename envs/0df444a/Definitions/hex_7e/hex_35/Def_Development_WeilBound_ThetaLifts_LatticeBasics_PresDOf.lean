-- Prove2me | Definitions.hex_7e.hex_35.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:25.583163+00:00
-- url     : https://prove2.me/theorems/7e35c00a-e6e9-559f-b674-113abda6cc6e
-- title:
--   Pres DOf
-- statement:
--   Definitions and structural lemmas for Pres DOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/PresDOf.lean

import Definitions.hex_6a.hex_09.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompCA
import Definitions.hex_8e.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchrUnit
import Definitions.hex_8c.hex_48.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadStmt
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Vf2
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep PositivityTheory.ThKG.Loc.Cone.Vf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
end GlobalTheory.ThK.Dbl.Vf2
end


