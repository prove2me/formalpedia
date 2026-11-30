-- Prove2me | Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:42:42.55162+00:00
-- url     : https://prove2.me/theorems/73a894c2-1a5e-5910-bb3b-d9abdfe517be
-- title:
--   Ideal Sheaf Data Comap Ideal Top Of Is Affine
-- statement:
--   Definitions and structural lemmas for Ideal Sheaf Data Comap Ideal Top Of Is Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafDataComapIdealTopOfIsAffine.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace GlobalTheory
theorem IdealSheafData.ideal_comap_top_of_isAffine (X Y : Scheme.{0}) [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (J : Y.IdealSheafData) :
    (J.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      Ideal.map f.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top Y⟩) := by
  apply le_antisymm
  · have hle : J.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        (Ideal.map f.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top Y⟩)) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      intro j hj
      rw [Ideal.mem_comap, Scheme.IdealSheafData.ofIdealTop_ideal]
      have h1 : (X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ (⊤ : Y.Opens) ≤ ⊤)).op) = 𝟙 _ :=
        X.presheaf.map_id _
      rw [h1]
      erw [CommRingCat.hom_id, Ideal.map_id]
      exact Ideal.mem_map_of_mem _ hj
    have := hle ⟨⊤, isAffineOpen_top X⟩
    simpa using this
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    rw [Ideal.mem_comap, Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hj' : J.subschemeι.appTop.hom j = 0 := by
      have := hj
      rw [← J.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker] at this
      exact this
    have hc := congrArg (fun g => g.hom j)
      (congrArg Scheme.Hom.appTop (pullback.condition (f := f) (g := J.subschemeι)))
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hc
    change (pullback.fst f J.subschemeι).appTop.hom (f.appTop.hom j) = 0
    rw [hc, hj', map_zero]
example : ∀ (X Y : Scheme.{0}) [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (J : Y.IdealSheafData), (J.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.map f.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top Y⟩) :=
  fun X Y _ _ f J => IdealSheafData.ideal_comap_top_of_isAffine X Y f J
end GlobalTheory


