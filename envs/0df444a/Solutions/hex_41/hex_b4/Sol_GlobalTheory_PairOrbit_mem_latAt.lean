-- Prove2me | solution 1 for GlobalTheory.PairOrbit.mem_latAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:18.343632+00:00
-- url     : https://prove2.me/submissions/c6358bb7-7a11-4d22-bc90-6b2e2ae29bc7

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.PairOrbit
theorem _root_.solution (L : Submodule (𝓞 E) (Fin j → E)) (g : MatInf E j) (x : VecInf E j) :
    x ∈ latAt E j L g ↔ ∃ y ∈ L, vecAt y g = x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy, h⟩ => Submodule.subset_span ⟨y, hy, h⟩⟩
  induction hx using Submodule.span_induction with
  | mem y h => exact h
  | zero => exact ⟨0, zero_mem _, (vecHom g).map_zero⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    exact ⟨p + q, add_mem hp hq, (vecHom g).map_add p q⟩
  | smul n a _ ha =>
    obtain ⟨p, hp, rfl⟩ := ha
    exact ⟨n • p, zsmul_mem hp n, (vecHom g).map_zsmul n p⟩
end GlobalTheory.PairOrbit
