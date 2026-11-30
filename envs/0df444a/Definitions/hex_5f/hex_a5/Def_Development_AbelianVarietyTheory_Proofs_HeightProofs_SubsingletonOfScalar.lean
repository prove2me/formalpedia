-- Prove2me | Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:23:20.945613+00:00
-- url     : https://prove2.me/theorems/5fa53f33-9ff1-5c07-a935-c4fd28fc07f3
-- title:
--   Subsingleton Of Scalar
-- statement:
--   Definitions and structural lemmas for Subsingleton Of Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SubsingletonOfScalar.lean

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
section Scalar
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]
def ActsBy (G : Over S) [GrpObj G] (φ : G ⟶ G) (t : Sp k ⟶ S) (c : k) : Prop :=
  ∀ v : Sp (DualNumber k) ⟶ G.left, v ≫ G.hom = spMap (algebraMap k (DualNumber k)) ≫ t →
    spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v = t ≫ η[G].left →
      v ≫ φ.left = spMap (epsScaleR c) ≫ v
variable {R : Type} [CommRing R]
end Scalar
section Torus
end Torus
section Fibre
variable {O : Type} [CommRing O]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end Fibre
section Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end Spread
end GlobalTheory.DefiniteAbelian


