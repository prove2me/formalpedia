-- Prove2me | Definitions.hex_29.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroFormIntegrableCompact
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroFormIntegrableCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:52:44.514513+00:00
-- url     : https://prove2.me/theorems/2916acb8-d176-5e74-93c8-4cec78d96b73
-- title:
--   Level Zero Form Integrable Compact
-- statement:
--   Definitions and structural lemmas for Level Zero Form Integrable Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelZeroFormIntegrableCompact.lean

import Definitions.hex_73.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfStepParts2
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
end Formalism.FourierDecayAlt.P5.HerC


