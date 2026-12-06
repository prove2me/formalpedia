-- Prove2me | Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:36:22.358533+00:00
-- url     : https://prove2.me/theorems/4e9a1e7d-e828-5f9d-8d14-5e77b818c03d
-- title:
--   Lagr Int
-- statement:
--   Definitions and structural lemmas for Lagr Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrInt.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open Formalism.IndefR.DatumF
noncomputable section
namespace GlobalTheory.LagrTheta
def lagrInt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m nS nT : ℕ}
    (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT)) (C : Matrix (Fin m) (Fin nT) (AF F ⊗[F] E))
    (f : Matrix (Fin m) (Fin nS) (AF F ⊗[F] E) → ℂ) : ℂ :=
  ∫ u in 𝓕, f (C * u) ∂ν
end GlobalTheory.LagrTheta
end


