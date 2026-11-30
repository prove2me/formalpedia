-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.casScalar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:09:08.967049+00:00
-- url     : https://prove2.me/submissions/a872bc12-c84b-4c76-935d-64a6f013826f

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_c3.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_HcMultDSOfAll
import Theorems.hex_39.hex_f3.Thm_Formalism_MainNotions_BridgeCPX_Vsub_dense
import Theorems.hex_c8.hex_87.Thm_Formalism_MainNotions_BridgeCPX_Vsub_stable
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution (h1 : CalculusOnSmoothVectors) (h2 : CasimirProperties) (h3 : SchurSymmetricDense) : CasScalarStatement := by
  intro n ε H _ _ _ σ hσ hirr w hw
  have hC : Calc ε σ (Vsub ε hσ w) := h1 n ε H σ hσ w
  have hstb : ∀ (g : UJ ε), ∀ v ∈ Vsub ε hσ w, σ (umat g) v ∈ Vsub ε hσ w := fun g v hv => Vsub_stable hσ w g hv
  obtain ⟨hadd, hsm, hsym, hinv⟩ := h2 n ε H σ _ hC hstb
  exact h3 n ε H σ hσ hirr _ (Vsub_dense hσ hirr hw) hstb (Cas ε σ) hadd hsm hsym hinv
end Formalism.L2.SG.Pf.admitted
