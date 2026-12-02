-- Prove2me | Definitions.hex_73.hex_da.Def_Development_EtaleCohomology_WeilConjectures_PushPf
-- name    : Development_EtaleCohomology_WeilConjectures_PushPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:33.954182+00:00
-- url     : https://prove2.me/theorems/73dabd1a-56a1-5610-8287-8d791c99da38
-- title:
--   Push Pf
-- statement:
--   Definitions and structural lemmas for Push Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/PushPf.lean

import Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut LateralTheory.EWeil.LerayCut
namespace LateralTheory.EWeil.PushPf
abbrev bmap {A B : CommRingCat.{0}} (β : A ⟶ B) {W' W : (Spec A).Etale} (g : W' ⟶ W) :
    pullback W'.hom (Spec.map β) ⟶ pullback W.hom (Spec.map β) :=
  pullback.map _ _ _ _ g.left (𝟙 _) (𝟙 _) (by simp [MorphismProperty.Over.w g]) (by simp)
def LocCls (q : ℕ) {A B : CommRingCat.{0}} (β : A ⟶ B) (i : ℤ) (F : Sm A) (m : ℕ) : Prop :=
  ∀ (V : (Spec A).Etale) (s : F.obj.obj (op V)) (v : V.left),
    ∃ (W : (Spec A).Etale) (g : W ⟶ V) (w : W.left), g.left w = v ∧
      ∃ c : Ht q (sch.obj (pullback W.hom (Spec.map β))) (m : ℤ) i,
        ∀ (W' : (Spec A).Etale) (g' : W' ⟶ W) (w' : W'.left), g'.left w' = w →
          pull _ (sch.map (bmap β g')) _ _ c = 0 →
          ∃ (W'' : (Spec A).Etale) (g'' : W'' ⟶ W') (w'' : W''.left), g''.left w'' = w' ∧
            (F.obj.map (g'' ≫ g' ≫ g).op).hom s = 0
def PushCx : Prop := Base → ∀ (q : ℕ) [NeZero q] {A B : CommRingCat.{0}} (β : A ⟶ B), IsUnit (q : A) → ∀ i : ℤ,
  ∃ K : CochainComplex (Sm A) ℕ,
    (∀ s n : ℕ, 0 < n → Subsingleton (Sheaf.H.{1} (K.X s) n)) ∧
    (∀ (m : ℕ) (V : (Spec A).Etale) (x : (K.homology m).obj.obj (op V)), q • x = 0) ∧
    (∀ m : ℕ, LocCls q β i (K.homology m) m) ∧
    ∀ n : ℕ, Nonempty (Ht q (sch.obj (Spec B)) n i ≃ (gamCx (unitSh A) K).homology n)
def StalkLoc : Prop := Base → SHz → ∀ (q : ℕ) [NeZero q] {A B : CommRingCat.{0}} (β : A ⟶ B), IsUnit (q : A) →
  ∀ (i : ℤ) (m : ℕ) (p : PrimeSpectrum A),
    (∀ (S D : CommRingCat.{0}) (f : A ⟶ S) (u : B ⟶ D) (v : S ⟶ D), IsStalk f p → IsPushout β f u v → Van q D m) →
    ∀ (W : (Spec A).Etale) (w : W.left), W.hom w = p →
      ∀ c : Ht q (sch.obj (pullback W.hom (Spec.map β))) (m : ℤ) i,
        ∃ (W' : (Spec A).Etale) (g' : W' ⟶ W) (w' : W'.left), g'.left w' = w ∧
          pull _ (sch.map (bmap β g')) _ _ c = 0
end LateralTheory.EWeil.PushPf


