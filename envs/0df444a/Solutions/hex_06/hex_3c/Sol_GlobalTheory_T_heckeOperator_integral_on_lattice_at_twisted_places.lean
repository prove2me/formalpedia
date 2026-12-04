-- Prove2me | solution 1 for GlobalTheory.T.heckeOperator_integral_on_lattice_at_twisted_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:06.914415+00:00
-- url     : https://prove2.me/submissions/0fc13c8a-2669-43ef-a92c-781e79ace043

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorIntegralOnLatticeAtTwistedPlaces
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_89.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorIntegralOnLatticeAtTwistedPlacesStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6b.hex_36.Thm_GlobalTheory_HeckeLocN_heckeIntTw_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (C : NChoice D) (hR : HeckeLift0 (mt0 M) C.Q) (X : CoefIn D.what₂) (hS : SplitK (mt0 M) C.Q hR X) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E), MtInput D M tup C.Q → (∀ v : PlE D.host, IsSplitPl D.host v → ∃ (s : SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)), IsConjPl D.host v s.w ∧ IsUnif D.host.E s.v ϖ) → HeckeIntTw (base M C hR X hS) := by
  first | exact @GlobalTheory.HeckeLocN.heckeIntTw_base | exact GlobalTheory.HeckeLocN.heckeIntTw_base | (intros; apply GlobalTheory.HeckeLocN.heckeIntTw_base <;> assumption)
end _root_.GlobalTheory.T
