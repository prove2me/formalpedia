-- Prove2me | Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:08:09.284061+00:00
-- url     : https://prove2.me/theorems/e4922fea-dcdb-55cb-ad9c-4f35fb99e41e
-- title:
--   Cut JDHat JDCap AVTr
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDCap AVTr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_cd.hex_08.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_model

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP
open Gauge Gauge.VLem
noncomputable section
section model
variable (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)
def capaVpM (Y : ℂ) (i : ℕ) : Matrix (Fin 2) (Fin 2) (MA.A P (MA.DQ P)) :=
  (((List.finRange P.r).take i).reverse.map fun l => L.Tvl Y l).prod
end model
section ind
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
end ind
end
end Formalism.FourierDecayAlt.P.CutMP


