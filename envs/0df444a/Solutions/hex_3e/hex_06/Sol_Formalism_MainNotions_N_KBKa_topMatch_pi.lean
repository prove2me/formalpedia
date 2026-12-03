-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.topMatch_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:55.022302+00:00
-- url     : https://prove2.me/submissions/4d97aad2-a514-4a35-aa56-0268f9c01d45

import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] [TopologicalSpace (FractionRing O)]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  (n : Type) [Fintype n]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (hK : HomeoK e) : TopMatch e (n → FractionRing O) := by
  unfold TopMatch
  haveI : IsModuleTopology LL (TrV e (n → FractionRing O)) := ⟨rfl⟩
  have hcoord : ∀ a : n, Continuous (fun v : TrV e (n → FractionRing O) => (v : n → FractionRing O) a) := by
    intro a
    have h1 : Continuous (coordLL e n a) := IsModuleTopology.continuous_of_linearMap _
    have h2 := hK.2.comp h1
    have h3 : ((e.symm : LL → FractionRing O) ∘ (coordLL e n a)) =
        (fun v : TrV e (n → FractionRing O) => (v : n → FractionRing O) a) := by
      funext v
      show e.symm (e ((v : n → FractionRing O) a)) = (v : n → FractionRing O) a
      exact RingEquiv.symm_apply_apply e _
    rw [h3] at h2
    exact h2
  apply le_antisymm
  · refine continuous_id_iff_le.mp ?_
    exact continuous_pi hcoord
  · refine continuous_id_iff_le.mp ?_
    have hf : Continuous (fromLL e n) := IsModuleTopology.continuous_of_linearMap _
    have hg : Continuous (fun v : n → FractionRing O => fun a => e (v a)) :=
      continuous_pi (fun a => hK.1.comp (continuous_apply a))
    have hc := hf.comp hg
    have heq : ((fromLL e n : (n → LL) → TrV e (n → FractionRing O)) ∘ fun v : n → FractionRing O => fun a => e (v a)) =
        fun v => v := by
      funext v
      show (fun a => e.symm (e (v a)) : n → FractionRing O) = v
      funext a
      exact RingEquiv.symm_apply_apply e (v a)
    rw [heq] at hc
    exact hc
end Formalism.MainNotions.N.KBKa
