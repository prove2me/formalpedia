-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.labDepth_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:20:27.379434+00:00
-- url     : https://prove2.me/submissions/803c62bd-0d98-437f-b640-d01854a05f53

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_5d.hex_ae.Thm_GlobalTheory_PendOf_Model_normV_eq
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_PendOf_Model_tameLP_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable {D : D7} (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
namespace GlobalTheory.PendOf.Model
theorem _root_.solution {γ} (hγ : GenFam D γ) (h : LabAll T γ) : LabDepth D := by
  intro k w hw L
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  rw [h k w hw, tameLP_iff T, ← T.dim]
  exact ⟨WD.lab_monic _ _ _, WD.natDegree_lab_eq_iff
    (TeichmullerInertiaLabelCondition.of_tameGenAt (normV_eq D hw) (hγ.2 k w hw) (D.ntypes.teichC_inj k)) _⟩
end GlobalTheory.PendOf.Model
