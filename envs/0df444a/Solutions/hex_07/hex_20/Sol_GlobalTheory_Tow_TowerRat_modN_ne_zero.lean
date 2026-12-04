-- Prove2me | solution 1 for GlobalTheory.Tow.TowerRat.modN_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:47.946508+00:00
-- url     : https://prove2.me/submissions/d0d499e2-549a-462f-83c0-53990ec82687

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Tow
namespace TowerRat
theorem _root_.solution {E : ExpSet D} {O : Type} [CommRing O] {C : CoefLat E O} {Base : Set (GA D E.W → ℂ)}
    {L1 FO : Subfield ℂ} (T : TowerRat E C Base L1 FO) : modN E 1 ≠ 0 := by
  intro h
  have hall : ∀ z : ℂ, z ∈ T.LQ (LevN.one E) := fun z => T.zeta _ z (by
    show z ^ modN E 1 = 1
    rw [h, pow_zero])
  haveI := T.numField (LevN.one E)
  have hc : Countable (T.LQ (LevN.one E)) :=
    (Module.finBasis ℚ (T.LQ (LevN.one E))).equivFun.toEquiv.countable_iff.2 inferInstance
  have hs : Function.Surjective (fun x : T.LQ (LevN.one E) => (x : ℂ)) := fun z => ⟨⟨z, hall z⟩, rfl⟩
  have : Countable ℂ := hs.countable
  exact not_countable (α := ℝ) Complex.re_surjective.countable
end TowerRat
end GlobalTheory.Tow
