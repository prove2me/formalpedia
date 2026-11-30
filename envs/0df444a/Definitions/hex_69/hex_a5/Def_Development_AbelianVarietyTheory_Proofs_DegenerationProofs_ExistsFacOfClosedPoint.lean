-- Prove2me | Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:34:08.367701+00:00
-- url     : https://prove2.me/theorems/69a56c12-5a06-4dc8-b986-f56076f748c7
-- title:
--   Exists Fac Of Closed Point
-- statement:
--   Definitions and structural lemmas for Exists Fac Of Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFacOfClosedPoint.lean

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
namespace GlobalTheory.ZJ.CubeGen
section Field
variable {F : Type} [Field F] {X : Scheme.{0}}
theorem toStk_surjective (z : Sp F) : Function.Surjective (toStk z) := fun a => by
  obtain ⟨U, hU, f, rfl⟩ := (Sp F).presheaf.exists_germ_eq a
  obtain rfl : U = ⊤ := eq_top_iff.2 fun y _ => (Subsingleton.elim (α := PrimeSpectrum F) z y) ▸ hU
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv).2 f
  exact ⟨x, rfl⟩
def ev (z : Sp F) : (Sp F).presheaf.stalk z ≃+* F :=
  (RingEquiv.ofBijective (toStk z) ⟨(toStk z).injective, toStk_surjective z⟩).symm
end Field
section Sections
variable {X Y Z : Scheme.{0}} {L : LB X}
end Sections
section Norms
variable {X Y Y' : Scheme.{0}} {L : LB X} {ν : Nrm L} {p : ℕ} [Fact p.Prime] {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
  {z : Sp (PadicAlgCl p)} {J : (Sp (PadicAlgCl p) ⟶ X) → L.ι}
def nv (ν : Nrm L) (t : LB.Gen (LB.LinComb L φ ε)) (q : Sp (PadicAlgCl p) ⟶ Y) (z : Sp (PadicAlgCl p))
    (J : (Sp (PadicAlgCl p) ⟶ X) → L.ι) : ℝ :=
  ‖ev z (val t q z J).val‖ * ∏ k, ν p (q ≫ φ k) (J (q ≫ φ k)) ^ ε k
end Norms
section Cube
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G']
def six {S : Scheme.{0}} {G : Over S} [GrpObj G] {T : Over S} (x b c : T ⟶ G) : Fin 6 → (T ⟶ G) :=
  ![x * b, x * c, b * c, x * b * c, b, c]
end Cube
section Geometry
def preInter {X Y : Scheme.{0}} {K : Type} [Finite K] (φ : K → (Y ⟶ X)) (O : Set X) (hO : IsOpen O) : Y.Opens :=
  ⟨⋂ k, φ k ⁻¹' O, isOpen_iInter_of_finite fun k => hO.preimage (φ k).continuous⟩
end Geometry
end GlobalTheory.ZJ.CubeGen
namespace GlobalTheory.ZJ
open CubeGen
end GlobalTheory.ZJ
end


