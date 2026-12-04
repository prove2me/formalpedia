-- Prove2me | Definitions.hex_f1.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormaliserAcrossPlaces
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormaliserAcrossPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:49:31.880208+00:00
-- url     : https://prove2.me/theorems/f1bdf2e8-215f-5e58-b458-561f2b8a2594
-- title:
--   Normaliser Across Places
-- statement:
--   Definitions and structural lemmas for Normaliser Across Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormaliserAcrossPlaces.lean

import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
noncomputable section
section hs
variable {Wp Wq Wq' Wq'' : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
  [NormedAddCommGroup Wq''] [InnerProductSpace ℂ Wq''] [FiniteDimensional ℂ Wq'']
end hs
section sh
variable {P : M.Par} {Wp Wq Wq' : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
  {u u' : ℕ → ℝ}
end sh
end
end Formalism.FourierDecayAlt.P.CutBP2


