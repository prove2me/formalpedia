-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.adjoin_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:09.45524+00:00
-- url     : https://prove2.me/submissions/381d34f9-d6fb-4708-abb4-3d9f162524e4

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange
import Theorems.hex_4b.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_diag
import Theorems.hex_37.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_zero
import Theorems.hex_8c.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] (fn : Ω₀ →+* Ω) {S : Type} (r : S → ℕ) :
    letI := ((algebraMap Ω (GenField Ω r)).comp fn).toAlgebra
    IntermediateField.adjoin Ω₀
        (Set.range fun q : Σ s, Fin (r s) × Fin (r s) => genU Ω r q.1 q.2.1 q.2.2) =
      IntermediateField.adjoin Ω₀ (Set.range fun q : GenIx r =>
        algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q)) := by
  letI := ((algebraMap Ω (GenField Ω r)).comp fn).toAlgebra
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨⟨s, l, k⟩, rfl⟩
    show genU Ω r s l k ∈ _
    by_cases h : k < l
    · have := genU_gen Ω r ⟨s, ⟨(l, k), h⟩⟩
      exact this ▸ IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · by_cases e : l = k
      · subst e
        rw [genU_diag]
        exact one_mem _
      · rw [genU_zero Ω r s l k (lt_of_le_of_ne (not_lt.1 h) e)]
        exact zero_mem _
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨q, rfl⟩
    show algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q) ∈ _
    rw [← genU_gen]
    exact IntermediateField.subset_adjoin _ _ ⟨⟨q.1, q.2.1.1, q.2.1.2⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
