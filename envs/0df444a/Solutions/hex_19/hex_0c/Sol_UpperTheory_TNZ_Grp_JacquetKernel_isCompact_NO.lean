-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.JacquetKernel.isCompact_NO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:58:01.748194+00:00
-- url     : https://prove2.me/submissions/6193f2e1-1ff8-472a-a96b-6bbf4a8b3247

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_a3.hex_a8.Thm_UpperTheory_TNZ_Grp_JacquetKernel_mem_NO
import Theorems.hex_1b.hex_e4.Thm_UpperTheory_TNZ_Grp_JacquetKernel_isClosed_unipRad
import Theorems.hex_7b.hex_9a.Thm_UpperTheory_TNZ_Grp_JacquetKernel_isOpen_KO
import Theorems.hex_e1.hex_49.Thm_Formalism_L2_SG_Pf_RedBasicsPf_inter
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.JacquetKernel
theorem _root_.solution : IsCompact (G.NO : Set (GL (Fin n) k)) := by
  have hKO : IsCompact (KO k (Fin n) : Set (GL (Fin n) k)) := GlobalTheory.SplitFlip.isCompact_KO
  refine hKO.of_isClosed_subset ?_ (fun g hg => ((mem_NO G).1 hg).2)
  show IsClosed ((unipRad k G.e : Set (GL (Fin n) k)) ∩ (KO k (Fin n) : Set (GL (Fin n) k)))
  exact (isClosed_unipRad G).inter (Subgroup.isClosed_of_isOpen _ isOpen_KO)
end UpperTheory.TNZ.Grp.JacquetKernel
