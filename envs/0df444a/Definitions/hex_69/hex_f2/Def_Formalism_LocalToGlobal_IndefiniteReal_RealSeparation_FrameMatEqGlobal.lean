-- Prove2me | Definitions.hex_69.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:55:28.044102+00:00
-- url     : https://prove2.me/theorems/69f206af-6d25-5054-a5b9-169a0a7db314
-- title:
--   Frame Mat Eq Global
-- statement:
--   Definitions and structural lemmas for Frame Mat Eq Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean

import Definitions.hex_e1.hex_50.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ExistsLeftInvOfIndep
import Definitions.hex_a5.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfRationalFrames
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_04.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthMod
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V}
def embP' (A T : HSp D) (ι : A.V →ₗ[D.host.E] T.V) : Matrix (Fin A.rank) (Fin T.rank) D.host.E :=
  A.gram⁻¹ * Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat T A ι) * T.gram
end Formalism.IndefR.Mi
end


