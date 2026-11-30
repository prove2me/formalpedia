-- Prove2me | Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:29:35.554053+00:00
-- url     : https://prove2.me/theorems/49b70c13-3474-5635-9778-841f32d7eed9
-- title:
--   Cut GCore Gen Transfer KPt
-- statement:
--   Definitions and structural lemmas for Cut GCore Gen Transfer KPt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferKPt.lean

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Theorems.hex_43.hex_1d.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_const
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
section refl
variable {k r : ℕ} {m : ℕ}
def reflB (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) : Q.Mx k r :=
  1 - (2 : ℂ) • ∑ a, vecMulVec (Bs a) (star (Bs a)) * Hpk k r
end refl
section frame
variable {k r : ℕ} {m : ℕ}
end frame
section frame2
variable {k r : ℕ} {m : ℕ}
end frame2
section const
variable {k r : ℕ} {m : ℕ}
end const
section main
open Formalism.FourierDecayAlt.P5.Kfp
variable {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def rk1 (u : Wq) : Wq →L[ℂ] Wq := (innerSL ℂ u).smulRight u
end main
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5.Kfp Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


