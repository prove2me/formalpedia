-- Prove2me | Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:01:00.306671+00:00
-- url     : https://prove2.me/theorems/dd39b419-f143-5c90-858b-b4dcf85d3cb5
-- title:
--   Cech Aug Row U
-- statement:
--   Definitions and structural lemmas for Cech Aug Row U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/GlobalSerreRelations/CechAugRowU.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
universe w v u
namespace CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
abbrev cechCx (F : C ⥤ ModuleCat.{w} R) {ι : Type} (U : ι → ObjectProperty C) (p : ℕ) : Cx.{max u v w} R where
  X q := ∀ i : Fin (p + 1) → ι, CH.Cn ((capT U i).ι ⋙ F) q
  d q := LinearMap.pi fun i => (CH.d _ q).comp (LinearMap.proj i)
  dd q x := funext fun i => CH.d_d _ q (x i)
abbrev cechCC (F : C ⥤ ModuleCat.{w} R) {ι : Type} (U : ι → ObjectProperty C) : CosCx.{max u v w} R where
  K p := cechCx F U p
  δ n k :=
    { f := fun q => LinearMap.pi fun i =>
        ((resU F (U := capT U (i ∘ k.succAbove)) (V := capT U i) fun _ h _ => h _).pullC q).comp
          (LinearMap.proj (i ∘ k.succAbove))
      comm := fun q x => by
        funext i
        exact CH.Mor.d_pullC (resU F (U := capT U (i ∘ k.succAbove)) (V := capT U i) fun _ h _ => h _) q (x (i ∘ k.succAbove)) }
  rel n j i q x := by
    funext t
    have e : (t ∘ (j.succAbove i).succAbove) ∘ (i.predAbove j).succAbove = (t ∘ j.succAbove) ∘ i.succAbove :=
      funext fun k => congrArg t (Fin.succAbove_succAbove_succAbove_predAbove j i k)
    have key : ∀ (a a' : Fin (n + 2) → ι) (b b' : Fin (n + 1) → ι) (hb : b = b') h1 h2 h3 h4,
        (resU F (U := capT U a) (V := capT U t) h1).pullC q ((resU F (U := capT U b) (V := capT U a) h2).pullC q (x b)) =
        (resU F (U := capT U a') (V := capT U t) h3).pullC q ((resU F (U := capT U b') (V := capT U a') h4).pullC q (x b')) := by
      intro a a' b b' hb h1 h2 h3 h4
      subst hb
      rfl
    exact key _ _ _ _ e _ _ _ _
def cechAugRowU (F : C ⥤ ModuleCat.{w} R) {ι : Type} (U : ι → ObjectProperty C) :
    DCx.AugRow (CH.cx F) (cechCC F U).dcx where
  ε q := LinearMap.pi fun i : Fin (0 + 1) → ι => (CH.Mor.restrict F (capT U i).ι).pullC q
  hε q x := by
    have e : ((cechCC F U).cos q).δ 0 0 (LinearMap.pi (fun i : Fin (0 + 1) → ι => (CH.Mor.restrict F (capT U i).ι).pullC q) x) =
        ((cechCC F U).cos q).δ 0 1 (LinearMap.pi (fun i : Fin (0 + 1) → ι => (CH.Mor.restrict F (capT U i).ι).pullC q) x) := by
      funext t s; rfl
    refine (Cos.d_apply ((cechCC F U).cos q) 0 _).trans ?_
    rw [Fin.sum_univ_two, e]
    simp
  comm q x := by
    funext i
    exact CH.Mor.d_pullC (CH.Mor.restrict F (capT U i).ι) q x
end CrystallineSemistableComparison.Pb


