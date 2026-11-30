-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusAct.isMonHom_of_comp_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:20.504605+00:00
-- url     : https://prove2.me/submissions/ed1bb894-f126-4599-b4c9-3644aa48a51b

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ac.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionModuleStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAct
namespace GlobalTheory.CompanionTheory.TorusAct
theorem _root_.solution {C : Type*} [Category C] [CartesianMonoidalCategory C] {T G : C}
    [MonObj T] [MonObj G] (i : T ⟶ G) [IsMonHom i] [Mono i] (f : G ⟶ G) [IsMonHom f] (u : T ⟶ T)
    (h : u ≫ i = i ≫ f) : IsMonHom u where
  one_hom := by
    rw [← cancel_mono i, Category.assoc, h, IsMonHom.one_hom_assoc, IsMonHom.one_hom, IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono i, Category.assoc, h, IsMonHom.mul_hom_assoc, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, ← h, ← tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom]
end GlobalTheory.CompanionTheory.TorusAct
