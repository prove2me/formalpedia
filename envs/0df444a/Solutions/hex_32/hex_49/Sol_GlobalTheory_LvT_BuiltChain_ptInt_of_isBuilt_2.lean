-- Prove2me | solution 2 for GlobalTheory.LvT.BuiltChain.ptInt_of_isBuilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:24.839132+00:00
-- url     : https://prove2.me/submissions/602f6230-b34e-4c90-ae81-e7a431de2778

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_NotPtIntZeroTarget
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_LvT_BuiltChain_exists_image
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_LvT_BuiltChain_weights_ok
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_68.hex_57.Thm_GlobalTheory_Branching_SsInj_exists_image
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_LvT_PtIntTest_ptInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.BuiltChain
theorem _root_.solution (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) {X : Ch D u} (hX : IsBuilt X) : PtInt X := by
  obtain ⟨E, _, _, _, emb, I, J, Q, Z, hI, hJ, hQ, l, lf, hT, hsg, rfl⟩ := hX
  refine (PtIntTest.ptInt_iff _).2 fun x hx => ?_
  exact exists_image emb D.what₂.embLL Q (D.hcW u) h6 hI hQ (fun τ => (weights_ok Q _ emb hsg τ).1)
    (fun τ => (weights_ok Q _ emb hsg τ).2) (lf.fam _) lf.famP x hx
end GlobalTheory.LvT.BuiltChain
