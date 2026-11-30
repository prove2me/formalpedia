-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Assem.ofS_latS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:25.507151+00:00
-- url     : https://prove2.me/submissions/3544a4a3-b353-4adc-816e-6552483dba73

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]
namespace PositivityTheory.KB.MomentRationality.Assem
theorem _root_.solution {γ : Sp L N} (hγ : γ ∈ latS L N) (x : Sp L N) :
    ∃ δ : Gm L N, ofS L N (γ * x) = emb L N δ * ofS L N x := by
  obtain ⟨g, rfl⟩ := hγ
  refine ⟨Matrix.SpecialLinearGroup.toGL g, ?_⟩
  rw [map_mul]
  congr 1
  funext w
  ext i j
  rfl
end PositivityTheory.KB.MomentRationality.Assem
