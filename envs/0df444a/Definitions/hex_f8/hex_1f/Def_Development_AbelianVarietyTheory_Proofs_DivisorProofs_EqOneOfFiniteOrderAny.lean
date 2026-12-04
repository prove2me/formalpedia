-- Prove2me | Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:26.825463+00:00
-- url     : https://prove2.me/theorems/f81fc814-4908-5f1e-9df6-591f228a0a92
-- title:
--   Eq One Of Finite Order Any
-- statement:
--   Definitions and structural lemmas for Eq One Of Finite Order Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfFiniteOrderAny.lean

import Mathlib
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickenings
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HeckeOperatorMultiplicativeOnSectionProducts
import Definitions.hex_da.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAutomorphismInducingFrobeniusAllDegrees
import Definitions.hex_72.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfFiniteOrderOfFixThreeTorsion
import Definitions.hex_32.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducedFrobeniusCompUniqueOrigin
import Definitions.hex_57.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsInducedTranslationFrobeniusOnSections
import Definitions.hex_2d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducesFrobeniusOnSectionsTranslationIffImage
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqRankAddDim
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.TorsionAnyChar
def AnyU (p : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G],
    Unif I D A G → Prop) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I)
    (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G],
    IsSemiAbelian G → ∀ U : Unif I D A G, p U
def AnyUF (p : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G],
    Unif I D A G → ∀ (F : Type) [Field F] [Algebra (FractionRing R) F], Prop) : Prop :=
  AnyU fun {R} _ _ {_} {_} {_} {_} _ _ U => ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F], p U F
def AnyD (p : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}, DegData R I →
    ∀ (F : Type) [Field F] [Algebra (FractionRing R) F], Prop) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F], p D F
section
open GlobalTheory.TorusExt
end
section
open GlobalTheory.UT.CoefDet
end
section
open GlobalTheory.UT.CoefBasic GlobalTheory.UT.CoefPhi
end
section
open GlobalTheory.UT.PhiProj
end
section
end
section
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Seesaw GlobalTheory.SecAdicSum
end
section
open GlobalTheory.FieldBaseChange GlobalTheory.UT.ProdConv
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
end
section
open GlobalTheory.FieldBaseChange GlobalTheory.UT.ProdConv
end
section
open GlobalTheory.UT.PhiMul
end
section
open GlobalTheory.FieldBaseChange GlobalTheory.InducingAut
end
section
open GlobalTheory.UT.IndComp
end
section
end
section
end
section
open SerreField GlobalTheory.FiniteOrderFix
end
section
open GlobalTheory.InducedTranslation
end
section
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
end
end GlobalTheory.TorsionAnyChar


