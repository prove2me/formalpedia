-- Prove2me | solution 1 for GlobalTheory.SUtoU.equivOn_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:59.89729+00:00
-- url     : https://prove2.me/submissions/98ff06fd-c903-43f6-ab38-b216f8129a5c

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescentStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
import Theorems.hex_a6.hex_55.Thm_GlobalTheory_T_unitary_to_special_unitary_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUtoU
variable {n : ℕ}
namespace GlobalTheory.SUtoU
theorem _root_.solution (hn : 1 ≤ n) (ε : Fin n → Bool) {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (m : ℤ)
    {σ π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {σ' π' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    (h : Ext ε m σ π) (h' : Ext ε m σ' π') (hT : EquivOn (SUset ε) σ σ') : EquivOn (UJset ε) π π' := by
  obtain ⟨T, hT⟩ := hT
  refine ⟨T, fun g hg v => ?_⟩
  obtain ⟨z, hz, g₀, hg₀, rfl, -⟩ := (GlobalTheory.T.unitary_to_special_unitary_local n hn ε).1 g hg
  rw [h z hz g₀ hg₀, h' z hz g₀ hg₀, _root_.smul_apply, _root_.smul_apply,
    LinearIsometryEquiv.map_smul, hT g₀ hg₀ v]
end GlobalTheory.SUtoU
