-- Prove2me | solution 1 for GlobalTheory.PMC.LTCont.continuous_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:23:17.94713+00:00
-- url     : https://prove2.me/submissions/426bd8b3-bf6a-46f2-b882-fdfdc0937e33

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
import Theorems.hex_20.hex_26.Thm_GlobalTheory_PMC_LTCont_norm_sub_one_le
import Theorems.hex_35.hex_d2.Thm_GlobalTheory_PMC_LTCont_norm_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.LTCont
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] omRel om_isValuativeTopology om_valuativeExtension finExt_finiteDimensional
namespace GlobalTheory.PMC.LTCont
theorem _root_.solution {K : FinExt l} {χ : ↥(GK K) →* (↥K.1)ˣ} {π : ↥(OL K)} {z : ℕ → Om l}
    (h : LTData K χ π z) : Continuous (fun g : ↥(GK K) => ((χ g : (↥K.1)ˣ) : ↥K.1)) := by
  refine continuous_of_continuousAt_one ((Units.coeHom ↥K.1).comp χ) ?_
  rw [ContinuousAt, map_one, Topology.IsInducing.subtypeVal.tendsto_nhds_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_lt_one h.1)
  let E := IntermediateField.adjoin ℚ_[l] ({z n} : Set (Om l))
  have : FiniteDimensional ℚ_[l] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (z n)).isIntegral
  have hopen : IsOpen ((fun g : ↥(GK K) => (g : GQ l)) ⁻¹' (E.fixingSubgroup : Set (GQ l))) :=
    E.fixingSubgroup_isOpen.preimage continuous_subtype_val
  filter_upwards [hopen.mem_nhds (show (1 : ↥(GK K)) ∈ _ from E.fixingSubgroup.one_mem)] with g hg
  have hfix : (g : GQ l) (z n) = z n :=
    (IntermediateField.mem_fixingSubgroup_iff E _).mp hg _ (IntermediateField.mem_adjoin_simple_self _ _)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_sub_one_le h n g hfix) hn
end GlobalTheory.PMC.LTCont
