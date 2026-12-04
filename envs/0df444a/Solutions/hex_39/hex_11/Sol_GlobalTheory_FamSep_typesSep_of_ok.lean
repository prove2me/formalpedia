-- Prove2me | solution 1 for GlobalTheory.FamSep.typesSep_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:04:50.099372+00:00
-- url     : https://prove2.me/submissions/6f9a66c5-984b-4a62-9567-5d2493164a92

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrScaleNeZeroAt
import Theorems.hex_8b.hex_b5.Thm_GlobalTheory_FamSep_typesSep_of_local
import Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.FamSep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)
namespace GlobalTheory.FamSep
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (h0 : ∀ P, A.heckeR A.μ0 (P, 0) = 1) : A.fam.TypesSep :=
  typesSep_of_local A (fun P => ((hOk.what₂ A.fam.μ0).q_pos P).ne') h0
end GlobalTheory.FamSep
