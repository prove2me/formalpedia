-- Prove2me | Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:59.53559+00:00
-- url     : https://prove2.me/theorems/df3b8391-7ef5-5c28-a1dd-c1f0435a227c
-- title:
--   Abelian Quotient Lattice
-- statement:
--   Definitions and structural lemmas for Abelian Quotient Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientLattice.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
section Torus
variable {k : Type} [Field k] {Ch : Type} [AddCommGroup Ch]
end Torus
section Seq
variable {k : Type} [Field k] {G B K : Over (Sp k)} [GrpObj G] [GrpObj B] [GrpObj K]
end Seq
section Act
variable {k : Type} [Field k] {G B : Over (Sp k)} [GrpObj G] [GrpObj B] {Ch : Type} [AddCommGroup Ch]
end Act
section abelian₂
def abelian₂ (Ch : Type) [AddCommGroup Ch] : Type := Ch →+ ℤ
variable {Ch : Type} [AddCommGroup Ch]
instance : AddCommGroup (abelian₂ Ch) := inferInstanceAs (AddCommGroup (Ch →+ ℤ))
def lamDual : abelian₂ Ch ≃ₗ[ℤ] Module.Dual ℤ Ch :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun l => AddMonoidHom.toIntLinearMap l
      invFun := fun f => (f.toAddMonoidHom : Ch →+ ℤ)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
instance [Module.Free ℤ Ch] [Module.Finite ℤ Ch] : Module.Free ℤ (abelian₂ Ch) :=
  Module.Free.of_equiv (lamDual (Ch := Ch)).symm
instance [Module.Free ℤ Ch] [Module.Finite ℤ Ch] : Module.Finite ℤ (abelian₂ Ch) :=
  Module.Finite.equiv (lamDual (Ch := Ch)).symm
variable (k : Type) [Field k]
def lamTo : abelian₂ Ch →ₗ[ℤ] (Ch →+ k) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun l => (Int.castAddHom k).comp (show Ch →+ ℤ from l)
      map_zero' := by ext; exact Int.cast_zero
      map_add' := fun a b => by ext χ; exact Int.cast_add _ _ }
def tenMap : TensorProduct ℤ k (abelian₂ Ch) →ₗ[k] (Ch →+ k) := LinearMap.liftBaseChange k (lamTo k)
def lamEnd {O : Type} [CommRing O] (h : O →+* AddMonoid.End Ch) : O →+* Module.End ℤ (abelian₂ Ch) :=
  RingHom.mk'
    { toFun := fun a => AddMonoidHom.toIntLinearMap
        { toFun := fun l => (show Ch →+ ℤ from l).comp (h a : Ch →+ Ch)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun l => AddMonoidHom.ext fun χ => by
        change (show Ch →+ ℤ from l) ((h 1 : Ch →+ Ch) χ) = (show Ch →+ ℤ from l) χ
        rw [map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun l => AddMonoidHom.ext fun χ => by
        change (show Ch →+ ℤ from l) ((h (a * b) : Ch →+ Ch) χ) =
          (show Ch →+ ℤ from l) ((h b : Ch →+ Ch) ((h a : Ch →+ Ch) χ))
        rw [_root_.mul_comm a b, map_mul]
        rfl }
    (fun a b => LinearMap.ext fun l => AddMonoidHom.ext fun χ => by
      change (show Ch →+ ℤ from l) ((h (a + b) : Ch →+ Ch) χ) =
        (show Ch →+ ℤ from l) ((h a : Ch →+ Ch) χ) + (show Ch →+ ℤ from l) ((h b : Ch →+ Ch) χ)
      have e : (h (a + b) : Ch →+ Ch) χ = (h a : Ch →+ Ch) χ + (h b : Ch →+ Ch) χ := by
        rw [map_add]; rfl
      rw [e]
      exact map_add (show Ch →+ ℤ from l) _ _)
end abelian₂
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
variable [StarRing (𝓞 E)]
end Main
section Fin
end Fin
end GlobalTheory.CompanionTheory.Ar.LieSeq


