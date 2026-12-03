-- Prove2me | Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:08:06.455509+00:00
-- url     : https://prove2.me/theorems/082b85c3-93fa-58dc-a26a-d1a5e0671ff4
-- title:
--   Terminal Res
-- statement:
--   Definitions and structural lemmas for Terminal Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TerminalRes.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d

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
noncomputable section
namespace CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {I : Type t} [Category.{t'} I] (π : C ⥤ I) (F : C ⥤ ModuleCat.{w} R)
def mkS {j : I} {q : ℕ} (c : ComposableArrows C q) (a : ∀ k, j ⟶ π.obj (c.obj k))
    (h : ∀ {k k' : Fin (q + 1)} (φ : k ⟶ k'), a k ≫ π.map (c.map φ) = a k') : ComposableArrows (StructuredArrow j π) q where
  obj k := StructuredArrow.mk (a k)
  map φ := StructuredArrow.homMk (c.map φ) (h φ)
theorem mkS_congr {j : I} {q : ℕ} (f : Cn (relF π F j) q) (c : ComposableArrows C q) {a a' : ∀ k, j ⟶ π.obj (c.obj k)}
    (h' : ∀ {k k' : Fin (q + 1)} (φ : k ⟶ k'), a' k ≫ π.map (c.map φ) = a' k')
    (e : a = a') : @Eq (F.obj (c.obj (Fin.last q))) (f (mkS π c a (e ▸ h'))) (f (mkS π c a' h')) := by
  subst e; rfl
def relCn (q : ℕ) : I ⥤ ModuleCat.{max u v w t'} R where
  obj i := ModuleCat.of R (Cn (relF π F i) q)
  map a := ModuleCat.ofHom ((relRes π F a).pullC q)
  map_id i := by
    ext f s
    exact mkS_congr π F f (s ⋙ StructuredArrow.proj _ _) (a := fun k => 𝟙 i ≫ (s.obj k).hom) (a' := fun k => (s.obj k).hom)
      (fun φ => StructuredArrow.w (s.map φ)) (funext fun k => Category.id_comp _)
  map_comp {i i' i''} a b := by
    ext f s
    exact mkS_congr π F f (s ⋙ StructuredArrow.proj _ _) (a := fun k => (a ≫ b) ≫ (s.obj k).hom)
      (a' := fun k => a ≫ b ≫ (s.obj k).hom) (fun φ => by
        rw [Category.assoc, Category.assoc]; exact congrArg (fun z => a ≫ b ≫ z) (StructuredArrow.w (s.map φ))) (funext fun k => Category.assoc _ _ _)
def relCx : CxF.{max u v w t'} I R where
  F := relCn π F
  δ q := { app := fun i => ModuleCat.ofHom (d (relF π F i) q)
           naturality := fun i i' a => by
             ext f
             exact (relRes π F a).d_pullC q f }
  dd q i := d_d (relF π F i) q
def relAugRow : DCx.AugRow (cx F) (relCx π F).dcx where
  ε q := aug (relCn π F q) fun i => (relAug π F i).pullC q
  hε q f := by
    funext s
    change ∑ k : Fin 2, (-1 : ℤ) ^ (k : ℕ) • (relAug π F (s.obj (Fin.last 1))).pullC q f = 0
    simp [Fin.sum_univ_two]
  comm q f := funext fun s => (relAug π F _).d_pullC q f
def mkO {Z : I} {p : ℕ} (i : ComposableArrows I p) (a : ∀ k, i.obj k ⟶ Z)
    (h : ∀ {k k' : Fin (p + 1)} (φ : k ⟶ k'), i.map φ ≫ a k' = a k) : ComposableArrows (Over Z) p where
  obj k := Over.mk (a k)
  map φ := Over.homMk (i.map φ) (h φ)
def st {j : I} {q : ℕ} (c : ComposableArrows C q) (a : j ⟶ π.obj (c.obj 0)) : ComposableArrows (StructuredArrow j π) q :=
  mkS π c (fun k => a ≫ π.map (c.map (homOfLE (Fin.zero_le k)))) fun φ => by
    rw [Category.assoc, ← π.map_comp, ← c.map_comp]; rfl
def ov {Z : I} {p : ℕ} (i : ComposableArrows I p) (a : i.obj (Fin.last p) ⟶ Z) : ComposableArrows (Over Z) p :=
  mkO i (fun k => i.map (homOfLE (Fin.le_last k)) ≫ a) fun φ => by
    rw [← Category.assoc, ← i.map_comp]; rfl
def cmp {p q : ℕ} (f : Cn (relCn π F q) p) (c : ComposableArrows C q) :
    Cn ((Functor.const (Over (π.obj (c.obj 0)))).obj (F.obj (c.obj (Fin.last q)))) p :=
  fun s => f (s ⋙ Over.forget _) (st π c (s.obj (Fin.last p)).hom)
variable {C' : Type u'} [Category.{v'} C'] {F} {F' : C' ⥤ ModuleCat.{w'} R} (m : Mor F F' (RingHom.id R))
def relHom : DCx.Hom (relCx π F).dcx (relCx (m.G ⋙ π) F').dcx (RingHom.id R) where
  f p q :=
    { toFun := fun g i => (relMor π m _).pullC q (g i)
      map_add' := fun g g' => funext fun i => map_add ((relMor π m _).pullC q) _ _
      map_smul' := fun r g => funext fun i => map_smul ((relMor π m _).pullC q) _ _ }
  ch p q g := by
    funext i
    change ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (relRes _ F' (GlobalTheory.CatH.toLast k i)).pullC q ((relMor π m _).pullC q (g (GlobalTheory.CatH.face k i))) =
      (relMor π m _).pullC q (∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (relRes π F (GlobalTheory.CatH.toLast k i)).pullC q (g (GlobalTheory.CatH.face k i)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul]; rfl
  cv p q g := funext fun i => (relMor π m _).d_pullC q (g i)
end CrystallineSemistableComparison.RelativeAugmentedComplex


