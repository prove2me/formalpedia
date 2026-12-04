-- Prove2me | Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:04:07.262474+00:00
-- url     : https://prove2.me/theorems/f52d65d6-5602-530d-95d2-5ad004276844
-- title:
--   Is CMType Embedding
-- statement:
--   Definitions and structural lemmas for Is CMType Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean

import Mathlib
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_a4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
namespace GlobalTheory.Published.HeckeFEModel
section
variable {E : Type} [Field E] [NumberField E]
end
section
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.DefU.NonTriv
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
end
example : IsCMField (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by norm_num⟩
example (E : Type) [Field E] [NumberField E] (φ : Empty → E →+* ℂ) : ¬ IsCMType φ := fun h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  obtain ⟨i, -⟩ := h w.embedding
  exact i.elim
end GlobalTheory.Published.HeckeFEModel
end


