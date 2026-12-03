-- Prove2me | Definitions.hex_d8.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingSndEmptyBlock
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingSndEmptyBlock
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:38.598423+00:00
-- url     : https://prove2.me/theorems/d80dbb11-508b-53a2-ac92-12dd034b015e
-- title:
--   Measure Preserving Snd Empty Block
-- statement:
--   Definitions and structural lemmas for Measure Preserving Snd Empty Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingSndEmptyBlock.lean

import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.style.haveILetI false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
def tauB (a : Fin 1 → Fin j → ℂ) : Fin j → Fin 1 → ℂ := fun i _ => star (a 0 i)
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
def TQ (σ : Equiv.Perm (Fin j)) (p : (U.RC k 1 ρ × U.RC k 1 ρ) × U.Xi k j 0 (1 + ρ) σ) : U.Xi k j 1 ρ σ :=
  ((XC p.2.1.1 p.1.1, XC p.2.1.2 p.1.2), ((aC p.2.1.1, bC p.2.1.2), p.2.2.2))
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
end Formalism.FourierDecayAlt.P.PBH


