-- Prove2me | Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut
-- name    : Development_EtaleCohomology_WeilConjectures_LerayCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:16.323213+00:00
-- url     : https://prove2.me/theorems/05b1cc63-a3e1-54ab-ab58-5d60696bf34a
-- title:
--   Leray Cut
-- statement:
--   Definitions and structural lemmas for Leray Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LerayCut.lean

import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut
namespace LateralTheory.EWeil.LerayCut
universe u v w
abbrev gam {C : Type u} [Category.{v} C] [Preadditive C] (U : C) : C ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (op U)
abbrev gamCx {C : Type u} [Category.{v} C] [Preadditive C] (U : C) (K : CochainComplex C ℕ) :
    CochainComplex AddCommGrpCat.{v} ℕ :=
  ((gam U).mapHomologicalComplex _).obj K
abbrev unitSh (A : CommRingCat.{0}) : Sm A :=
  (constantSheaf (Spec A).smallEtaleTopology AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift ℤ))
def Hyper : Prop := ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C] (U : C) (K : CochainComplex C ℕ) (d : ℕ),
  (∀ s n : ℕ, 0 < n → Subsingleton (Abelian.Ext U (K.X s) n)) →
  (∀ j m : ℕ, d < j + m → Subsingleton (Abelian.Ext U (K.homology m) j)) →
  ∀ n : ℕ, d < n → Subsingleton ((gamCx U K).homology n)
def ZeroSheaf : Prop := ∀ (A : CommRingCat.{0}) (F : Sm A), (∀ p : PrimeSpectrum A, StalkZero F p) →
  ∀ n : ℕ, Subsingleton (Sheaf.H.{1} F n)
def Push : Prop := Base → ∀ (q : ℕ) [NeZero q] {A B : CommRingCat.{0}} (β : A ⟶ B), IsUnit (q : A) → ∀ i : ℤ,
  ∃ K : CochainComplex (Sm A) ℕ,
    (∀ s n : ℕ, 0 < n → Subsingleton (Sheaf.H.{1} (K.X s) n)) ∧
    (∀ (m : ℕ) (V : (Spec A).Etale) (x : (K.homology m).obj.obj (op V)), q • x = 0) ∧
    (∀ (p : PrimeSpectrum A) (m : ℕ), (∀ (S D : CommRingCat.{0}) (f : A ⟶ S) (u : B ⟶ D) (v : S ⟶ D),
        IsStalk f p → IsPushout β f u v → Van q D m) → StalkZero (K.homology m) p) ∧
    ∀ n : ℕ, Nonempty (Ht q (sch.obj (Spec B)) n i ≃ (gamCx (unitSh A) K).homology n)
example (A : CommRingCat.{0}) (F : Sm A) (n : ℕ) : Sheaf.H.{1} F n = Abelian.Ext (unitSh A) F n := rfl
end LateralTheory.EWeil.LerayCut


