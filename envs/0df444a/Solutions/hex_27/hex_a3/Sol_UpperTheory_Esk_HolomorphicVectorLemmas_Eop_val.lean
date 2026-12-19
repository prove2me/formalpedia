-- Prove2me | solution 1 for UpperTheory.Esk.HolomorphicVectorLemmas.Eop_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T15:03:33.349076+00:00
-- url     : https://prove2.me/submissions/82ecc62f-dc33-4356-9e64-df9f29a81564

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_bd.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_LoweringOperatorRelationHolomorphic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspRep.lie_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc Topology
open scoped Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HolomorphicVectorLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.Esk.HolomorphicVectorLemmas
theorem _root_.solution (v : InfinitePlace F) (i j : Fin 2) (φ : TR.Sm F 2) (g : GA F 2) :
    (TR.Eop v i j φ).1 g = TR.lieD (E v i j) φ.1 g := by
  rw [← TR.lie_apply]
  rfl
end UpperTheory.Esk.HolomorphicVectorLemmas
