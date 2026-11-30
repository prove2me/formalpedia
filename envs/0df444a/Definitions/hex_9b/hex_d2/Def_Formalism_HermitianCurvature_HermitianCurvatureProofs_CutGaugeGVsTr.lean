-- Prove2me | Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:57:01.603778+00:00
-- url     : https://prove2.me/theorems/9bd27210-f03f-50ca-ae7c-fd9a990e6115
-- title:
--   Cut Gauge GVs Tr
-- statement:
--   Definitions and structural lemmas for Cut Gauge GVs Tr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVsTr.lean

import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section
section ind
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
end ind
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge
open VLem
end Formalism.FourierDecayAlt.P.CutMP.Gauge


