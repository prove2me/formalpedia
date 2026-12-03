-- Prove2me | Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:45.234702+00:00
-- url     : https://prove2.me/theorems/858c6ba0-abf7-5cf3-9b8c-c98d5c4f5ec9
-- title:
--   Face Map Comp Succ Above Cast Succ
-- statement:
--   Definitions and structural lemmas for Face Map Comp Succ Above Cast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/FaceMapCompSuccAboveCastSucc.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Theorems.hex_c3.hex_3c.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_succ
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero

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
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.Auxfc
end CrystallineSemistableComparison.Auxfc
namespace CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
def Th {G G' : C' ⥤ C} (η : G ⟶ G') : C' × Fin 2 ⥤ C :=
  CategoryTheory.Prod.swap C' (Fin 2) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)
def ch {n k : ℕ} (s : ComposableArrows C' n) {a : Fin (k+1) → Fin (n+1)} {b : Fin (k+1) → Fin 2}
    (ha : Monotone a) (hb : Monotone b) : ComposableArrows (C' × Fin 2) k :=
  Functor.prod' (ha.functor ⋙ s) hb.functor
open Classical in

def tm (m' : Mor F F' σ) {G : C' ⥤ C} (η : G ⟶ m'.G) {n k : ℕ} (s : ComposableArrows C' n) (f : Cn F k)
    (a : Fin (k+1) → Fin (n+1)) (b : Fin (k+1) → Fin 2) : F'.obj (s.obj (Fin.last n)) :=
  if h : Monotone a ∧ Monotone b then
    m'.τ (s.obj (Fin.last n)) ((F.map ((Th η).map ((s.map (homOfLE (Fin.le_last (a (Fin.last k)))),
      homOfLE (show b (Fin.last k) ≤ 1 from Fin.le_last _)) :
        (s.obj (a (Fin.last k)), b (Fin.last k)) ⟶ (s.obj (Fin.last n), (1 : Fin 2))))).hom (f (ch s h.1 h.2 ⋙ Th η)))
  else 0
end CrystallineSemistableComparison.Auxfc
namespace CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
end CrystallineSemistableComparison.Auxfc
namespace CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
def bb {n : ℕ} (i : Fin (n+1)) : Fin (n+2) → Fin 2 := fun x => if i.castSucc < x then 1 else 0
theorem vsA {n : ℕ} (p : Fin (n+1)) (x : Fin n) : (p.succAbove x : ℕ) = if (x:ℕ) < p then (x:ℕ) else x+1 := by
  unfold Fin.succAbove; split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
theorem vpA {n : ℕ} (p : Fin n) (x : Fin (n+1)) : (p.predAbove x : ℕ) = if (p:ℕ) < x then (x:ℕ) - 1 else x := by
  unfold Fin.predAbove; split_ifs with h1 h2 h2 <;> rw [Fin.lt_def, Fin.val_castSucc] at h1 <;> simp_all <;> omega
theorem vbb {n : ℕ} (i : Fin (n+1)) (x : Fin (n+2)) : bb i x = if (i:ℕ) < x then 1 else 0 := by
  unfold bb; simp [Fin.lt_def]
end CrystallineSemistableComparison.Auxfc
namespace CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
def hh (m' : Mor F F' σ) {G : C' ⥤ C} (η : G ⟶ m'.G) (n : ℕ) (f : Cn F (n+1)) : Cn F' n :=
  fun s => ∑ i : Fin (n+1), (-1:ℤ)^(i:ℕ) • tm m' η s f i.predAbove (bb i)
end CrystallineSemistableComparison.Auxfc
namespace CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
end CrystallineSemistableComparison.Auxfc


