-- Prove2me | Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealRepTmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealRepTmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:56.174375+00:00
-- url     : https://prove2.me/theorems/03f67134-3ca9-5865-ac8a-a9c2e4d00230
-- title:
--   Real Rep Tmul
-- statement:
--   Definitions and structural lemmas for Real Rep Tmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealRepTmul.lean

import Mathlib
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PlacesOverU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open NumberField Matrix
open scoped TensorProduct
variable {K F : Type} [Field K] [NumberField K] [IsCMField K] [Field F] [NumberField F] [IsCMField F]
  [Algebra K F] {p : ℕ} [Fact p.Prime]
def HTDatum.realRep (D : HTDatum K F p) (ρ : (F →+* ℂ) → D.B →+* Matrix (Fin D.n) (Fin D.n) ℂ) :
    ℝ ⊗[ℚ] D.B →ₐ[ℝ] (D.Φ → Matrix (Fin D.n) (Fin D.n) ℂ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ _) (Pi.algHom ℚ _ fun τ => (ρ τ).toRatAlgHom)
    (fun r y => Algebra.commute_algebraMap_left r _)
end GlobalTheory.UPel.HT


