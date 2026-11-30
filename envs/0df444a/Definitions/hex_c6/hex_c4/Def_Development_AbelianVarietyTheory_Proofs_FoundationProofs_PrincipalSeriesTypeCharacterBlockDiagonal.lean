-- Prove2me | Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:44.492078+00:00
-- url     : https://prove2.me/theorems/c6c48f98-6fdd-4796-9c8f-a8ec0bbb6ad0
-- title:
--   Principal Series Type Character Block Diagonal
-- statement:
--   Definitions and structural lemmas for Principal Series Type Character Block Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterBlockDiagonal.lean

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
namespace GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def head {n : ℕ} (ψ : Fin n → kˣ →* ℂˣ) : kˣ →* ℂˣ := if h : 0 < n then ψ ⟨0, h⟩ else 1
variable {r t : ℕ}
def eqvL (i : Fin r) : {y : Fin r // y ≤ i} ≃ {x : Fin (r + t) // x ≤ Fin.castAdd t i} :=
  Equiv.ofBijective (fun y : {y : Fin r // y ≤ i} => (⟨Fin.castAdd t y.1, by
      have := y.2; simp only [Fin.le_def, Fin.coe_castAdd] at this ⊢; omega⟩ :
        {x : Fin (r + t) // x ≤ Fin.castAdd t i})) (by
    constructor
    · rintro ⟨y, hy⟩ ⟨z, hz⟩ h
      simp only [Subtype.mk.injEq, Fin.ext_iff, Fin.coe_castAdd] at h
      exact Subtype.ext (Fin.ext h)
    · rintro ⟨x, hx⟩
      have hx' : (x : ℕ) ≤ i := by simpa [Fin.le_def] using hx
      exact ⟨⟨⟨x, by omega⟩, by simp [Fin.le_def]; omega⟩, by ext; simp⟩)
def eqvR (j : Fin t) : Fin r ⊕ {y : Fin t // y ≤ j} ≃ {x : Fin (r + t) // x ≤ Fin.natAdd r j} :=
  Equiv.ofBijective (Sum.elim (fun i : Fin r => (⟨Fin.castAdd t i, by
        simp only [Fin.le_def, Fin.coe_castAdd, Fin.coe_natAdd]; omega⟩ : {x : Fin (r + t) // x ≤ Fin.natAdd r j}))
      (fun y : {y : Fin t // y ≤ j} => (⟨Fin.natAdd r y.1, by
        have := y.2; simp only [Fin.le_def, Fin.coe_natAdd] at this ⊢; omega⟩ : {x : Fin (r + t) // x ≤ Fin.natAdd r j}))) (by
    constructor
    · intro u v h
      rcases u with y | y <;> rcases v with z | z <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Fin.ext_iff, Fin.coe_castAdd,
          Fin.coe_natAdd] at h
      · exact congrArg Sum.inl (Fin.ext h)
      · have := y.2; omega
      · have := z.2; omega
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))
    · rintro ⟨x, hx⟩
      have hx' : (x : ℕ) ≤ r + j := by simpa [Fin.le_def] using hx
      by_cases h : (x : ℕ) < r
      · exact ⟨Sum.inl ⟨x, h⟩, by ext; simp⟩
      · exact ⟨Sum.inr ⟨⟨x - r, by omega⟩, by simp [Fin.le_def]; omega⟩, by ext; simp; omega⟩)
end GlobalTheory.PsType.BlockTheta


