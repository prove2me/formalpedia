-- Prove2me | Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
-- name    : Development_EtaleCohomology_WeilConjectures_AbsorbPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:35:12.014957+00:00
-- url     : https://prove2.me/theorems/41f3cacb-3449-5f5b-8ae4-2457a0d8f84a
-- title:
--   Absorb Pf
-- statement:
--   Definitions and structural lemmas for Absorb Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_3b.hex_b7.Thm_LateralTheory_E_t_E3Cut_RE_id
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
open CategoryTheory Limits LateralTheory.E.t_E3Cut
namespace LateralTheory.EWeil.AbsorbPf
def Model : Prop := ∀ (A : CommRingCat.{0}), ∃ (N : Type) (M : N → CommRingCat.{0}) (tM : ∀ n, A ⟶ M n),
  (∀ n, Et (tM n)) ∧ ∀ (B : CommRingCat.{0}) (g : A ⟶ B), Et g → ∃ (n : N) (e : B ≅ M n), g ≫ e.hom = tM n
def Pair : Prop := ∀ (A B C : CommRingCat.{0}) (Ω : Type) [Field Ω] (ι : A →+* Ω) (gB : A ⟶ B) (gC : A ⟶ C),
  Et gB → Et gC → ∀ (φB : B →+* Ω) (φC : C →+* Ω), φB.comp gB.hom = ι → φC.comp gC.hom = ι →
  ∃ (E : CommRingCat.{0}) (gE : A ⟶ E) (φE : E →+* Ω) (p : B ⟶ E) (q : C ⟶ E), Et gE ∧ φE.comp gE.hom = ι ∧
    gB ≫ p = gE ∧ gC ≫ q = gE ∧ φE.comp p.hom = φB ∧ φE.comp q.hom = φC
def Coeq : Prop := ∀ (A B C : CommRingCat.{0}) (Ω : Type) [Field Ω] (ι : A →+* Ω) (gB : A ⟶ B) (gC : A ⟶ C),
  Et gB → Et gC → ∀ (φB : B →+* Ω) (φC : C →+* Ω), φB.comp gB.hom = ι → φC.comp gC.hom = ι →
  ∀ (u v : B ⟶ C), gB ≫ u = gC → gB ≫ v = gC → φC.comp u.hom = φB → φC.comp v.hom = φB →
  ∃ (E : CommRingCat.{0}) (gE : A ⟶ E) (φE : E →+* Ω) (w : C ⟶ E), Et gE ∧ φE.comp gE.hom = ι ∧
    gC ≫ w = gE ∧ φE.comp w.hom = φC ∧ u ≫ w = v ≫ w
section Cat
variable {A : CommRingCat.{0}} {Ω : Type} [Field Ω] (ι : A →+* Ω) {N : Type} (M : N → CommRingCat.{0})
  (tM : ∀ n, A ⟶ M n)
structure Obj where
  n : N
  φ : M n →+* Ω
  hφ : φ.comp (tM n).hom = ι
variable {ι M tM}
def Hm (X Y : Obj ι M tM) : Type := {h : M X.n ⟶ M Y.n // tM X.n ≫ h = tM Y.n ∧ Y.φ.comp h.hom = X.φ}
instance cat : SmallCategory (Obj ι M tM) where
  Hom X Y := Hm X Y
  id X := ⟨𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [← Category.assoc, f.2.1, g.2.1], by
    rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, g.2.2, f.2.2]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)
def Dfun : Obj ι M tM ⥤ CommRingCat.{0} where
  obj X := M X.n
  map f := (show Hm _ _ from f).1
end Cat
end LateralTheory.EWeil.AbsorbPf


