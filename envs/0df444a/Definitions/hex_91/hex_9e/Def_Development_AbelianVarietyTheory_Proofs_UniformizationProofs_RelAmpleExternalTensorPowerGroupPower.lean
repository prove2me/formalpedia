-- Prove2me | Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:07.550969+00:00
-- url     : https://prove2.me/theorems/919eac5a-7224-5309-bb33-df8b0e9fa1ef
-- title:
--   Rel Ample External Tensor Power Group Power
-- statement:
--   Definitions and structural lemmas for Rel Ample External Tensor Power Group Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
def IsWideProduct {B Y : Scheme.{0}} {j : ℕ} {D : Fin j → Scheme.{0}} (s : Y ⟶ B)
    (d : ∀ i, D i ⟶ B) (pr : ∀ i, Y ⟶ D i) : Prop :=
  (∀ i, pr i ≫ d i = s) ∧ ∀ (Z : Scheme.{0}) (z : Z ⟶ B) (f : ∀ i, Z ⟶ D i),
    (∀ i, f i ≫ d i = z) → ∃! g : Z ⟶ Y, g ≫ s = z ∧ ∀ i, g ≫ pr i = f i
section
variable {B Y : Scheme.{0}} {j : ℕ} {D : Fin j → Scheme.{0}} {s : Y ⟶ B}
    {d : ∀ i, D i ⟶ B} {pr : ∀ i, Y ⟶ D i}
end
section
variable {B Y Y' : Scheme.{0}}
def Embeds (π : Y ⟶ B) (P : LB Y) {I : Type} (s : I → LB.Sec P) : Prop :=
  (⨆ i, nonzeroLocus (s i) = ⊤) ∧
    ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧
      ∃ r : I → Γ(Y, nonzeroLocus (s i)),
        (∀ j k, (Y.presheaf.map (homOfLE (inf_le_right :
            nonzeroLocus (s i) ⊓ P.U k ≤ P.U k)).op).hom ((s j).f k) =
          (Y.presheaf.map (homOfLE (inf_le_left :
            nonzeroLocus (s i) ⊓ P.U k ≤ nonzeroLocus (s i))).op).hom (r j) *
          (Y.presheaf.map (homOfLE (inf_le_right :
            nonzeroLocus (s i) ⊓ P.U k ≤ P.U k)).op).hom ((s i).f k)) ∧
        Function.Surjective (MvPolynomial.eval₂Hom
          (π.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r)
variable {j : ℕ} {P : LB Y} {P' : LB Y'} {ρ : Fin j → (Y' ⟶ Y)} {idx : P'.ι → Fin j → P.ι}
end
end GlobalTheory.Segre
namespace GlobalTheory
open Segre ReciprocityTheory.ChartRestriction.G.Geo.Tor
end GlobalTheory


