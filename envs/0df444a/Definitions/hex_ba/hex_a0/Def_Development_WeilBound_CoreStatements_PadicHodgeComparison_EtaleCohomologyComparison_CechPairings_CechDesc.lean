-- Prove2me | Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:51.668321+00:00
-- url     : https://prove2.me/theorems/baa0c104-c506-5b18-bb4d-7aae44869f32
-- title:
--   Cech Desc
-- statement:
--   Definitions and structural lemmas for Cech Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDesc.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.ExtensionDiagram
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
def mk {Y : C ⥤ Type t} {q : ℕ} (c : ComposableArrows C q) (y : ∀ k, Y.obj (c.obj k))
    (h : ∀ {a b : Fin (q + 1)} (φ : a ⟶ b), Y.map (c.map φ) (y a) = y b) : ComposableArrows Y.Elements q where
  obj k := ⟨c.obj k, y k⟩
  map φ := ⟨c.map φ, h φ⟩
  map_id k := Subtype.ext (c.map_id k)
  map_comp φ ψ := Subtype.ext (c.map_comp φ ψ)
variable {E' E : C ⥤ Type t} (p : E' ⟶ E) (hp : ∀ T, Function.Surjective (p.app T))
noncomputable def lft {q : ℕ} (c : ComposableArrows C q) (e : E.obj (c.obj 0)) (k : Fin (q + 1)) : E'.obj (c.obj k) :=
  E'.map (c.map (homOfLE (Fin.zero_le k))) (hp _ e).choose
theorem lft_map {q : ℕ} (c : ComposableArrows C q) (e : E.obj (c.obj 0)) {a b : Fin (q + 1)} (φ : a ⟶ b) :
    E'.map (c.map φ) (lft p hp c e a) = lft p hp c e b := by
  unfold lft
  rw [← Functor.map_comp_apply, ← c.map_comp]; rfl
theorem p_lft {q : ℕ} (c : ComposableArrows C q) (e : E.obj (c.obj 0)) (k : Fin (q + 1)) :
    p.app _ (lft p hp c e k) = E.map (c.map (homOfLE (Fin.zero_le k))) e := by
  unfold lft
  rw [NatTrans.naturality_apply, (hp _ e).choose_spec]
theorem p_el {q n : ℕ} (s : ComposableArrows (cech p n).Elements q) (k : Fin (q + 1)) (i : Fin (n + 1)) :
    E.map (s.map (homOfLE (Fin.zero_le k))).1 (p.app _ ((s.obj 0).2.1 0)) = p.app _ ((s.obj k).2.1 i) := by
  rw [← NatTrans.naturality_apply, ← (s.obj k).2.2 0 i]
  exact congrArg (fun z => p.app _ (z.1 0)) (s.map (homOfLE (Fin.zero_le k))).2
noncomputable def extY {q n : ℕ} (s : ComposableArrows (cech p n).Elements q) (k : Fin (q + 1)) :
    (cech p (n + 1)).obj (s.obj k).1 :=
  ⟨Fin.cons (lft p hp (s ⋙ CategoryOfElements.π _) (p.app _ ((s.obj 0).2.1 0)) k) (s.obj k).2.1, by
    have h : ∀ i : Fin (n + 2), p.app _ ((Fin.cons (lft p hp (s ⋙ CategoryOfElements.π _) (p.app _ ((s.obj 0).2.1 0)) k)
        (s.obj k).2.1 : Fin (n + 2) → E'.obj (s.obj k).1) i) = p.app _ ((s.obj k).2.1 0) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (p_lft p hp (s ⋙ CategoryOfElements.π _) _ k).trans (p_el p s k 0)
      · exact (s.obj k).2.2 i 0
    intro i j
    rw [h i, h j]⟩
theorem extY_map {q n : ℕ} (s : ComposableArrows (cech p n).Elements q) {a b : Fin (q + 1)} (φ : a ⟶ b) :
    (cech p (n + 1)).map (s.map φ).1 (extY p hp s a) = extY p hp s b := by
  refine Subtype.ext (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact lft_map p hp (s ⋙ CategoryOfElements.π _) _ φ
  · exact congrArg (fun z => z.1 i) (s.map φ).2
noncomputable def ext {q n : ℕ} (s : ComposableArrows (cech p n).Elements q) : ComposableArrows (cech p (n + 1)).Elements q :=
  mk (s ⋙ CategoryOfElements.π _) (extY p hp s) (extY_map p hp s)
variable (F : C ⥤ ModuleCat.{w} R)
noncomputable def ext0 {q : ℕ} (s : ComposableArrows E.Elements q) : ComposableArrows (cech p 0).Elements q :=
  mk (s ⋙ CategoryOfElements.π _) (fun k => ⟨fun _ => lft p hp (s ⋙ CategoryOfElements.π _) (s.obj 0).2 k, fun _ _ => rfl⟩)
    fun φ => Subtype.ext (funext fun _ => lft_map p hp (s ⋙ CategoryOfElements.π _) _ φ)
end CrystallineSemistableComparison.ExtensionDiagram


