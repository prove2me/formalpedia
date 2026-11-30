-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.Scale.exists_cdScaleIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:18.60602+00:00
-- url     : https://prove2.me/submissions/9616072b-5582-442c-ac1e-01198f3b8e92

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_2c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Imports
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Theorems.hex_2e.hex_7d.Thm_GlobalTheory_Mem_Vol_Scale_exists_sorts
import Theorems.hex_3f.hex_cd.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_set_eq
import Theorems.hex_15.hex_04.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_measurable_equiv
import Theorems.hex_c7.hex_43.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_map_eq
import Theorems.hex_ce.hex_f7.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_exists_scale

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
theorem _root_.solution (cd : CDHaar) :
    ∃ sc : ∀ n : ℕ, (Fin n → Bool) → NNReal, (∀ n ε, 0 < sc n ε) ∧ CdScaleIs cd sc := by
  choose P Q e he using fun (n : ℕ) (ε : Fin n → Bool) => exists_sorts ε
  choose sc hpos hsc using fun (n : ℕ) (ε : Fin n → Bool) => (he n ε).exists_scale cd
  refine ⟨sc, hpos, fun n ε P' Q' e' h1 h2 A hA => ?_⟩
  have h' : Sorts ε e' := ⟨h1, h2⟩
  rw [h'.set_eq, ← Measure.map_apply h'.measurable_equiv hA, (he n ε).map_eq cd h', hsc]
end GlobalTheory.Mem.Vol.Scale
