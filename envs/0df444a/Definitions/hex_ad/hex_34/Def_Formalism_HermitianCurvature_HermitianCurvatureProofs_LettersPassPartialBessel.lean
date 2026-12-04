-- Prove2me | Definitions.hex_ad.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:57.700644+00:00
-- url     : https://prove2.me/theorems/ad34202a-df69-543a-aee7-468bda2c37d2
-- title:
--   Letters Pass Partial Bessel
-- statement:
--   Definitions and structural lemmas for Letters Pass Partial Bessel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LettersPassPartialBessel.lean

import Definitions.hex_bb.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
import Definitions.hex_58.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffExists
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section congr
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end congr
section words
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end words
end Formalism.FourierDecayAlt.P.PartialBesselProperness


