-- Prove2me | Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:51:23.133628+00:00
-- url     : https://prove2.me/theorems/8fc9b254-2002-5b44-938d-3935aa5a7ad1
-- title:
--   Chain Homotopy Finite Projector
-- statement:
--   Definitions and structural lemmas for Chain Homotopy Finite Projector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChainHomotopyFiniteProjector.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
namespace GlobalTheory.CompanionTheory.NerveNorm
section Cos
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
def cosMap {x y : SimplexCategory} (θ : x ⟶ y) : Cn F x.len →ₗ[R] Cn F y.len where
  toFun f c := mp F (c.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last x.len)))))
    (f (θ.toOrderHom.monotone.functor ⋙ c))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
def cosK : SimplexCategory ⥤ ModuleCat.{0} R where
  obj x := ModuleCat.of R (Cn F x.len)
  map θ := ModuleCat.ofHom (cosMap F θ)
  map_id x := by
    ext f c
    have h : c.map (homOfLE (Fin.le_last ((𝟙 x : x ⟶ x).toOrderHom (Fin.last x.len)))) = 𝟙 _ :=
      (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_id _)
    exact (congrArg (fun φ ↦ mp F φ (f c)) h).trans (mp_id F _ _)
  map_comp {x y z} θ ψ := by
    ext f c
    have h : c.map (homOfLE (Fin.le_last ((θ ≫ ψ).toOrderHom (Fin.last x.len)))) =
        c.map (homOfLE (ψ.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last x.len))))) ≫
          c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last y.len)))) :=
      (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp _ _)
    exact (congrArg (fun φ ↦ mp F φ (f ((θ ≫ ψ).toOrderHom.monotone.functor ⋙ c))) h).trans
      (mp_comp F _ _ _)
end Cos
section Norm
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
abbrev simpX : SimplicialObject (ModuleCat.{0} R)ᵒᵖ := (cosK F).op
def eN (n : ℕ) : Cn F n →ₗ[R] Cn F n := ((PInfty (X := simpX F)).f n).unop.hom
def hN (n : ℕ) : Cn F (n + 1) →ₗ[R] Cn F n := ((homotopyPInftyToId (simpX F)).hom n (n + 1)).unop.hom
end Norm
section Vanish
variable {R : Type} [CommRing R] {P : Type} [PartialOrder P]
end Vanish
end GlobalTheory.CompanionTheory.NerveNorm


