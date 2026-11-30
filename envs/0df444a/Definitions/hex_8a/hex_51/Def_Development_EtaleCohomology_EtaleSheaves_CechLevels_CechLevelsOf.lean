-- Prove2me | Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
-- name    : Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:28.556899+00:00
-- url     : https://prove2.me/theorems/8a51dfdf-ba37-5d4b-a9ee-c7c4573f0742
-- title:
--   Cech Levels Of
-- statement:
--   Definitions and structural lemmas for Cech Levels Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevels/CechLevelsOf.lean

import Definitions.hex_dc.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cd.hex_bd.Thm_LateralTheory_E_CechLevelsPf_qm_comp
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
namespace LateralTheory.E.CechLevelsPf
abbrev qm {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) : A ⧸ I →+* A' ⧸ I.map φ :=
  Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map
theorem spec_sq {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ))) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (qm φ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, qm_comp]
def sqA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) :
    Arrow.mk (yoneda.map (Spec.map (CommRingCat.ofHom (qm φ I)))) ⟶ Arrow.mk (yoneda.map (Spec.map (CommRingCat.ofHom φ))) :=
  Arrow.homMk (yoneda.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ)))))
    (yoneda.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) (by
      simp only [Arrow.mk_hom]; rw [← yoneda.map_comp, ← yoneda.map_comp, spec_sq])
def psi {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) :
    cech (Spec.map (CommRingCat.ofHom (qm φ I))) ⟶ cech (Spec.map (CommRingCat.ofHom φ)) :=
  Arrow.mapCechNerve (sqA φ I)
def Levels : Prop := ∀ (A A' : Type) [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A), φ.IsIntegral →
  ∀ p, ∃ (B : Type) (_ : CommRing B) (χ : A →+* B), χ.IsIntegral ∧ Nonempty (Arrow.mk ((psi φ I).app p) ≅
      Arrow.mk (yoneda.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map χ))))))
def Level0 : Prop := ∀ (A A' : Type) [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A),
  Nonempty (Arrow.mk ((psi φ I).app (op (SimplexCategory.mk 0))) ≅
      Arrow.mk (yoneda.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ))))))
end LateralTheory.E.CechLevelsPf


