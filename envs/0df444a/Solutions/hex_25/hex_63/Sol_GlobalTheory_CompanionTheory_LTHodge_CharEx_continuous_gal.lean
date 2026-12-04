-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTHodge.CharEx.continuous_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:29:55.403947+00:00
-- url     : https://prove2.me/submissions/e384c112-577b-4459-bcbd-7c80ed2cea80

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTHodge.CharEx
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.finDim
attribute [local instance] GlobalTheory.CompanionTheory.LTHodge.CharEx.valExt
namespace GlobalTheory.CompanionTheory.LTHodge.CharEx
theorem _root_.solution (K : FinExt l) : Continuous (gal K) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ↥K.1 _ s).mp hs
  have : FiniteDimensional ℚ_[l] (E.restrictScalars ℚ_[l]) :=
    (Module.Finite.trans ↥K.1 E : FiniteDimensional ℚ_[l] E)
  have hO : IsOpen ((Subtype.val : ↥(GK K) → GQ l) ⁻¹'
      ((E.restrictScalars ℚ_[l]).fixingSubgroup : Set (GQ l))) :=
    (IntermediateField.fixingSubgroup_isOpen _).preimage continuous_subtype_val
  have h1 : (1 : ↥(GK K)) ∈ (Subtype.val : ↥(GK K) → GQ l) ⁻¹'
      ((E.restrictScalars ℚ_[l]).fixingSubgroup : Set (GQ l)) :=
    one_mem (E.restrictScalars ℚ_[l]).fixingSubgroup
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hO.mem_nhds h1) fun g hg => hEs ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x hx
end GlobalTheory.CompanionTheory.LTHodge.CharEx
