-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:12.53235+00:00
-- url     : https://prove2.me/submissions/8b31a142-e780-4793-8220-75344987a442

import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
variable (E : EmbC D C)
variable (S : StdMt D C I)
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : NChTie (recN D C I he) (nchN D C I he E S) where
  twOf_eq := fun a => hL.elim a
  twSide_eq := fun a => hL.elim a
  Q_eq := fun a => hL.elim a
  psi_eq := ⟨fun _ => 1, fun _ => rfl, fun w _ => (map_one (E.embW w)).trans
    (map_one (algebraMap (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)))).symm, fun a => hL.elim a⟩
  embedding_baseField_condition := E.embedding_baseField_condition
end Formalism.BasicNotions.Examples₂.NZ
