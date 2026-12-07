-- Prove2me | solution 1 for GlobalTheory.PY.LocAlgCrys.Eig.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:50.659555+00:00
-- url     : https://prove2.me/submissions/3379ec5a-f458-40bc-9ca4-a04946135f23

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EqNegOneOfJumpAt
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_7d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNeg
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFil
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6b.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsAlgebraicVectorSpanningSubspace
import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AinfActionTiltFixedOfFrobeniusRelation
import Definitions.hex_5c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NarrowLemmaOfCrystallineLubinTate
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ec.hex_2c.Thm_GlobalTheory_MemLoc_tied_regular_and_onto
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_Per_TiedSpan_tied_crisSpan
import Theorems.hex_e5.hex_92.Thm_GlobalTheory_TwistJump_map_mulLeft
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.PY GlobalTheory.PY.LocAlgCrys
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L : FinExt l}
variable {P} {f : ℕ} {χ χ' : ↥(GK K) →* (↥L.1)ˣ} {c c' : (↥L.1)ˣ}
namespace GlobalTheory.PY.LocAlgCrys
namespace Eig
theorem _root_.solution {AI : LocAinf l P} (T : LocTied l P AI) (hc : IsCrys (P.PD K) (Formalism.WeaklyAdmissibleFiltrations.charRep χ))
    (h : Eig P f χ c) : Gen P f χ c := by
  obtain ⟨m, b, d, hd, h1⟩ := GlobalTheory.Per.TiedSpan.tied_crisSpan l P AI T (GlobalTheory.MemLoc.tied_regular_and_onto l P AI T).1
    K L ↥L.1 _ hc 1
  rw [Gen, Ideal.eq_top_iff_one, h1]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [GlobalTheory.TwistJump.map_mulLeft]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨hd i, h _ (hd i)⟩)
end Eig
end GlobalTheory.PY.LocAlgCrys
