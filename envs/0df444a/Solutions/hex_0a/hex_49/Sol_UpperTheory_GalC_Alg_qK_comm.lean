-- Prove2me | solution 1 for UpperTheory.GalC.Alg.qK_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:32:29.804773+00:00
-- url     : https://prove2.me/submissions/6b51f92b-d930-4a8d-863d-c459f9a70ead

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_c8.hex_91.Thm_UpperTheory_GalC_Alg_qK_tmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
namespace UpperTheory.GalC.Alg
theorem _root_.solution {β : Module.End O M} {γ : Module.End O (cutM T act S)}
    (h : ∀ m, γ ((outM T act S).mkQ m) = (outM T act S).mkQ (β m)) (v : FractionRing O ⊗[O] M) :
    γ.baseChange (FractionRing O) (qK T act S v) = qK T act S (β.baseChange (FractionRing O) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [qK_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, qK_tmul, h]
  | add u v hu hv => simp only [map_add, hu, hv]
end UpperTheory.GalC.Alg
