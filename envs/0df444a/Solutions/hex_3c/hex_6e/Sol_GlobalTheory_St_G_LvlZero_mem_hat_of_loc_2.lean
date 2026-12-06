-- Prove2me | solution 2 for GlobalTheory.St.G.LvlZero.mem_hat_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:31.617202+00:00
-- url     : https://prove2.me/submissions/0474d1b1-ae2e-4655-bfcf-75167a54ee08

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryOfFiniteSupportStatement
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlaceStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_48.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitaryStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalLevelCharacterMatchAtTypePrimeStatement
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocalStatement
import Definitions.hex_f3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepLevelTLat
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharacters
import Theorems.hex_bc.hex_6a.Thm_GlobalTheory_St_G_Carry_prVec_single_ne
import Theorems.hex_78.hex_a7.Thm_GlobalTheory_St_G_Carry_prVec_single_self
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_T_mem_adelicSpanOfLattice_iff_forall_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LvlZero
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.St.G.LvlZero
theorem _root_.solution {L : Submodule (𝓞 E) (Fin n → E)} (hL : IsLat L) (v : HeightOneSpectrum (𝓞 F))
    (x : Fin n → E ⊗[F] v.adicCompletion F) (hx : x ∈ loc v L) :
    (fun i => Formalism.UG.P.afsplitIE v (x i)) ∈ hat F L := by
  rw [GlobalTheory.T.mem_adelicSpanOfLattice_iff_forall_place F E n L hL]
  intro w
  by_cases hw : w = v
  · subst hw; rw [GlobalTheory.St.G.Carry.prVec_single_self]; exact hx
  · rw [GlobalTheory.St.G.Carry.prVec_single_ne v w hw]; exact Submodule.zero_mem _
end GlobalTheory.St.G.LvlZero
