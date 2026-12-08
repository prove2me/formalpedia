-- Prove2me | solution 1 for GlobalTheory.T.covolume_unitDetNormSlab_latticeAut_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:35:49.466633+00:00
-- url     : https://prove2.me/submissions/9e1fd94e-6bab-45f3-b6ef-cc19f5d54d91

import Mathlib
import Definitions.hex_b6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CovolumeUnitDetNormSlabLatticeAutLtTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_57.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CovolumeUnitDetNormSlabLatticeAutLtTopStatement
import Theorems.hex_ff.hex_fa.Thm_GlobalTheory_SlabFinVol_covol_unitSlab_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ j : ℕ, 1 ≤ j → ∀ Λ : Submodule (𝓞 E) (Fin j → E), Submodule.IsLattice E Λ → GlobalTheory.FlagMeas.covol (GlobalTheory.FlagMeas.autGL E j Λ) (GlobalTheory.FlagMeas.haarGL E j) {x | 1 ≤ GlobalTheory.FlagMeas.detNorm E j x ∧ GlobalTheory.FlagMeas.detNorm E j x < Real.exp 1} < ⊤ := by
  first | exact @GlobalTheory.SlabFinVol.covol_unitSlab_lt_top | exact GlobalTheory.SlabFinVol.covol_unitSlab_lt_top | (intros; apply GlobalTheory.SlabFinVol.covol_unitSlab_lt_top <;> assumption)
end _root_.GlobalTheory.T
