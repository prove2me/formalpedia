-- Prove2me | solution 1 for GlobalTheory.NL.KillLevels.Ex_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:37:50.327899+00:00
-- url     : https://prove2.me/submissions/d72bd6cb-e406-48aa-b164-f52db3251ef8

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_NL_KillLevels_map_sub_smul
import Theorems.hex_1b.hex_ea.Thm_GlobalTheory_NL_KillLevels_Ex_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_30.Thm_GlobalTheory_NL_Model_ex_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P} {F : LocFon l P AI H}
  {K : FinExt l} {s : ℕ} {LL : FinExt l}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.NL.KillLevels
theorem _root_.solution (C : LocCmpT l P AI H F) (h : Good K s LL) (T : Lt K LL) (i : Let K) (ζ : ↥LL.1) (y : ℕ)
    (z : (H.W K s LL h).DD T) (d : ↥(OL LL))
    (hz : (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T)
    (hγz : (H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z ∈ (H.W K s LL h).N T) (j : ℤ) :
    Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) j =
      Ex C h T i ζ y ((H.W K s LL h).γ T z) j - algebraMap ↥(OL LL) ↥LL.1 d • Ex C h T i ζ y z j := by
  obtain ⟨hz', he⟩ := map_sub_smul (H.W K s LL h) T i ζ ((C.C K s LL h).tie.levB T i ζ)
    (GlobalTheory.NL.Model.ex_smul C h T i ζ) y z d hz hγz
  rw [Ex_eq C h T i ζ y _ hz', Ex_eq C h T i ζ y _ hγz, Ex_eq C h T i ζ y z hz]
  exact he j
end GlobalTheory.NL.KillLevels
