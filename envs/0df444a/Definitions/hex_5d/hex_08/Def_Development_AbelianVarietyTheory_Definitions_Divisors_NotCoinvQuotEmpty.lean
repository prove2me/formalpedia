-- Prove2me | Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:14:15.411372+00:00
-- url     : https://prove2.me/theorems/5d08b079-571a-5dae-9ea5-f7b40b4ee238
-- title:
--   Not Coinv Quot Empty
-- statement:
--   Definitions and structural lemmas for Not Coinv Quot Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
namespace GlobalTheory.LinPair.Model
section General
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E}
  {α β ν κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E]
  {ψ : AddChar k ℂ} {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E} {d : Darboux (symp c ξ JA JB) κ} {χ : Eˣ →* Circle}
  {Cy : Matrix β ν E} {om : UG c JA × UG c JB →* Module.End ℂ ((κ → k) → ℂ)} {l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ}
end General
section Abstract
end Abstract
section Witt
variable {k E : Type} [Field k] [Field E] [Algebra k E] (c : E →ₐ[k] E)
end Witt
section RankZero
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] (c : E →ₐ[k] E)
variable [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E]
def RankZero (ψ : AddChar k ℂ) : Prop :=
  ∃ (JA : Matrix (Fin 0) (Fin 0) E) (JB : Matrix (Fin 2) (Fin 2) E) (Cy : Matrix (Fin 2) (Fin 1) E)
    (co : Darboux (symp c (-1) JA JB) Empty) (om : UG c JA × UG c JB →* Module.End ℂ ((Empty → k) → ℂ))
    (l : ((Empty → k) → ℂ) →ₗ[ℂ] ℂ),
    IsHerm c JA ∧ (∀ i j, c (JB j i) = -JB i j) ∧
    JB.det ≠ 0 ∧ IsLagr c JB Cy ∧ IsLinPair c ψ (-1) JA JB co 1 Cy om ∧ IsUWeilPair c (sbClass k) ψ (-1) JA JB co 1 1 om ∧
    IsYForm c ψ co Cy l ∧ IsCoinvQuot om om
end RankZero
end GlobalTheory.LinPair.Model
end


