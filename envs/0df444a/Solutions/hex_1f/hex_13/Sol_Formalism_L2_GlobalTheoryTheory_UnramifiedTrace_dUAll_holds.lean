-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:44.940515+00:00
-- url     : https://prove2.me/submissions/5369eb53-987a-4cff-b579-6b71382c393d

import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
import Theorems.hex_bb.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_valSame_pt
import Theorems.hex_48.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_valTe_pt
import Theorems.hex_a0.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_of_same_te


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll :=
  dUAll_of_same_te fun _ _ T => ⟨valSame_pt T, valTe_pt T⟩
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
