-- Prove2me | Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:40:22.407535+00:00
-- url     : https://prove2.me/theorems/77af2eaf-af53-5f5a-8111-009fb67e2b53
-- title:
--   Cut GCore KLAt Most
-- statement:
--   Definitions and structural lemmas for Cut GCore KLAt Most, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLAtMost.lean

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
section LinAlg
def projL {W ι : Type*} [AddCommGroup W] [Module ℂ W] (C : ℂ → W →ₗ[ℂ] W) (x : ι → ℂ → ℂ) (Y : ι → ℂ)
    (l : List ι) : W →ₗ[ℂ] W :=
  (l.map fun τ => C (Y τ) - x τ (Y τ) • (1 : W →ₗ[ℂ] W)).prod
end LinAlg
section Geo
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ}
end Geo
section Fib
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
end Fib
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


