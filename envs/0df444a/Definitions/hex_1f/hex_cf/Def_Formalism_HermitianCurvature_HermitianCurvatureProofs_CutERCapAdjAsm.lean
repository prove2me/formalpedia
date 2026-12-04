-- Prove2me | Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:45:45.983134+00:00
-- url     : https://prove2.me/theorems/1fcfbfa3-4cd9-5c74-8444-1d95387ef601
-- title:
--   Cut ERCap Adj Asm
-- statement:
--   Definitions and structural lemmas for Cut ERCap Adj Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjAsm.lean

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Theorems.hex_a9.hex_84.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_clm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_04.hex_a8.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm
import Theorems.hex_9e.hex_35.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_clm
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
section clm
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']
end clm
section comps
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def lam (i : Fin (Module.finrank ℂ Wq)) (j : Fin (Module.finrank ℂ Wp)) : (Wq →L[ℂ] Wp) →L[ℂ] ℂ :=
  (innerSL ℂ (stdOrthonormalBasis ℂ Wp j)).comp (ContinuousLinearMap.apply ℂ Wp (stdOrthonormalBasis ℂ Wq i))
end comps
section terms
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end terms
end
end Formalism.FourierDecayAlt.P.CutMP.ER


