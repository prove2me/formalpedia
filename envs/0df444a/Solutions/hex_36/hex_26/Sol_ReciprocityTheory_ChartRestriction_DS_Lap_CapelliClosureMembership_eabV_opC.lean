-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.eabV_opC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:32:43.460757+00:00
-- url     : https://prove2.me/submissions/ff93ae58-fa71-46e8-9f62-740bf5423d18

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
import Definitions.hex_50.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferA
import Definitions.hex_8e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopContDiffOn
import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
import Theorems.hex_26.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_rdV_opC
import Theorems.hex_60.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_cpart_sum
import Theorems.hex_f1.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart1
import Theorems.hex_be.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart2
import Theorems.hex_10.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_add
import Theorems.hex_85.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_single
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {D : Submodule ℂ H} {V : Submodule ℂ D} {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (ι : V ≃ₗ[ℂ] W)
include hσ hD
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
theorem _root_.solution {F : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {B : Module.End ℂ D}
    (hF : ∀ h, inUJ ε h → F h = opC σ ι h B) {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g)
    (a b : Fin n) : Formalism.REAL.EabV ε a b F g = opC σ ι g (E a b * B) := by
  have h1 : inG ε (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) := LemK.ta_inG_cpart1 ε _
  have h2 : inG ε (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) := LemK.ta_inG_cpart2 ε _
  have hs : Formalism.REAL.cpart1 ε (Matrix.single a b 1) + Complex.I • Formalism.REAL.cpart2 ε (Matrix.single a b 1) =
      Matrix.single a b 1 := LemK.ta_cpart_sum ε _
  show Formalism.REAL.RdV (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) F g +
    Complex.I • Formalism.REAL.RdV (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) F g = _
  rw [rdV_opC hσ hD ι hF hg h1, rdV_opC hσ hD ι hF hg h2, ← opC_smul, ← opC_add, ← smul_mul_assoc,
    ← add_mul, ← SmDerA.actM_smul, ← SmDerA.actM_add, hs, SmDerA.actM_single]
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
