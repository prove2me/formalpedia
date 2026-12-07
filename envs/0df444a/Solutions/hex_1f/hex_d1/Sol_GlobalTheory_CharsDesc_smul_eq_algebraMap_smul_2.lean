-- Prove2me | solution 2 for GlobalTheory.CharsDesc.smul_eq_algebraMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:43.061548+00:00
-- url     : https://prove2.me/submissions/99f2307d-f58b-4081-b217-ede01d92f724

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentCharactersEqAndFrobeniusStableStatement
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatumStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturalityStatement
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirectStatement
import Definitions.hex_2c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisTensorLatticeEquivPeriodRingStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_ac.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement
import Definitions.hex_33.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersSubsetTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.CharsDesc
theorem solution {l : ℕ} [Fact l.Prime] {LL : FinExt l} (T : QLat LL) (Pl : LocPrime l)
    (o : ↥(OL LL)) (x : T.V ⊗[ℚ_[l]] Pl.R.B) : o • x = (algebraMap ↥(OL LL) ↥LL.1 o) • x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
