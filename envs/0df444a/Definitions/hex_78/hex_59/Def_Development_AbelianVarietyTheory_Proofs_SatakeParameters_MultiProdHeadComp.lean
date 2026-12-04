-- Prove2me | Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdHeadComp
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdHeadComp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:44.70371+00:00
-- url     : https://prove2.me/theorems/7859ae12-0821-58a8-bce5-f8d4ac0c2af4
-- title:
--   Multi Prod Head Comp
-- statement:
--   Definitions and structural lemmas for Multi Prod Head Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
open scoped TensorProduct
namespace GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V₀ V₁ V₂ V₃ V₄ V₅ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
  [AddCommGroup V₅] [Module ℂ V₅]
end GlobalTheory.ProdReorder


