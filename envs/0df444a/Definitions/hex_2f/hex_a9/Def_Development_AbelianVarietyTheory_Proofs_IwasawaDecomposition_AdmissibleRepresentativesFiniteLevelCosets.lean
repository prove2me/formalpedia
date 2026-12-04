-- Prove2me | Definitions.hex_2f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosets
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosets
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:10:38.29979+00:00
-- url     : https://prove2.me/theorems/2fa93d02-fd03-553e-a167-886eb3f5d5ce
-- title:
--   Admissible Representatives Finite Level Cosets
-- statement:
--   Definitions and structural lemmas for Admissible Representatives Finite Level Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleRepresentativesFiniteLevelCosets.lean

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
namespace GlobalTheory.Mem.Col2.IdxFin
open GlobalTheory.Mem.LevFin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
end GlobalTheory.Mem.Col2.IdxFin
end


