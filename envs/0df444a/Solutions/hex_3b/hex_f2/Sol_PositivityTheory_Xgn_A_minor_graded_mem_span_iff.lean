-- Prove2me | solution 1 for PositivityTheory.Xgn.A_minor_graded.mem_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:09.009138+00:00
-- url     : https://prove2.me/submissions/e29c5a17-915c-48b6-9d64-a4a4e13bb9fa

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_minor_graded
namespace PositivityTheory.Xgn.A_minor_graded
theorem _root_.solution {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
    (w : Module.Basis (Fin N) Ω E) (i : Fin N) (v : E) :
    v ∈ Submodule.span Ω (Set.range fun b : Fin ((i : ℕ) + 1) => w (Fin.castLE i.2 b)) ↔
      ∀ j, i < j → w.repr v j = 0 := by
  have hrange : (Set.range fun b : Fin ((i : ℕ) + 1) => w (Fin.castLE i.2 b)) = w '' {j | j ≤ i} := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨Fin.castLE i.2 b, ?_, rfl⟩
      show Fin.castLE i.2 b ≤ i
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.coe_castLE]
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, by rw [Set.mem_setOf_eq, Fin.le_iff_val_le_val] at hj; omega⟩, ?_⟩
      rfl
  rw [hrange, w.mem_span_image]
  constructor
  · intro h j hj
    by_contra hne
    have hmem : j ∈ ((w.repr v).support : Set (Fin N)) := by simpa using hne
    have := h hmem
    simp only [Set.mem_setOf_eq] at this
    exact absurd this (not_le.mpr hj)
  · intro h j hj
    by_contra hne
    have hne' : w.repr v j ≠ 0 := by simpa using hj
    exact hne' (h j (not_le.mp hne))
end PositivityTheory.Xgn.A_minor_graded
