-- Prove2me | solution 1 for GlobalTheory.TypeAsm.FibProof.isom_of_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:54.399909+00:00
-- url     : https://prove2.me/submissions/2e7faa63-e673-4e17-9d65-0b482a959401

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulMemOfOne
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
import Theorems.hex_15.hex_79.Thm_GlobalTheory_TypeAsm_FibProof_spH_B

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.TypeAsm.FibProof
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} (h : ∀ x y, (spH S).B (n x) (n y) = (spH S).B x y) :
    n ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
  intro x y
  have h1 := h y x
  rw [spH_B, spH_B] at h1
  exact h1
end GlobalTheory.TypeAsm.FibProof
