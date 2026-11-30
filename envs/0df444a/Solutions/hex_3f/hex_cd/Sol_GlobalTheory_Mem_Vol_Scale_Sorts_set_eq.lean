-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.Scale.Sorts.set_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:20:05.873296+00:00
-- url     : https://prove2.me/submissions/859ca6eb-fca4-4300-a748-19213407ffa7

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_2c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Imports
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_umat_equiv
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_Mem_Vol_Scale_umat_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory NumberField GlobalTheory.Mem.Vol Matrix Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.Scale
variable {n P Q : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Mem.Vol.Scale
namespace Sorts
theorem _root_.solution {e : Fin P ⊕ Fin Q ≃ Fin n} (h : Sorts ε e) (A : Set (Formalism.REAL.UJ ε)) :
    {g | ∃ a ∈ A, umat a = Matrix.reindex e e (UpqT.mat g)} = h.equiv ⁻¹' A := by
  ext g
  constructor
  · rintro ⟨a, ha, hg⟩
    rw [← h.umat_equiv] at hg
    rw [Set.mem_preimage, ← umat_injective hg]
    exact ha
  · intro hg
    exact ⟨_, hg, rfl⟩
end Sorts
end GlobalTheory.Mem.Vol.Scale
