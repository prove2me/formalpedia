-- Prove2me | Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
-- name    : Formalism_LocalToGlobal_InertKernelTheory_SclY
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:42:53.31848+00:00
-- url     : https://prove2.me/theorems/ad115b7d-fdd9-5a65-85f1-175712cf86a1
-- title:
--   Scl Y
-- statement:
--   Definitions and structural lemmas for Scl Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/SclY.lean

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.Rep
def sclY {σ R : Type} [CommRing R] (c : R) (G : MvPowerSeries σ R) : MvPowerSeries σ R :=
  MvPowerSeries.subst (fun k : σ => MvPowerSeries.C c * MvPowerSeries.X k) G
end Formalism.L2.KerInert.Rep


