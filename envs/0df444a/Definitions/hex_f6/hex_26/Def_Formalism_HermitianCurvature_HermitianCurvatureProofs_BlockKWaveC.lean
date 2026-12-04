-- Prove2me | Definitions.hex_f6.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockKWaveC
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockKWaveC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:56:08.996915+00:00
-- url     : https://prove2.me/theorems/f62688e6-f893-550f-9772-a64232531cc2
-- title:
--   Block KWave C
-- statement:
--   Definitions and structural lemmas for Block KWave C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockKWaveC.lean

import Definitions.hex_c3.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNPsdC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
section C2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
end C2
end
end Formalism.FourierDecayAlt.P.PBL


