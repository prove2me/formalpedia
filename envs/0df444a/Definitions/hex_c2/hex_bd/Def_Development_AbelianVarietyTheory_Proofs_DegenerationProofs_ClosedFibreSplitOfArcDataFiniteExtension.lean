-- Prove2me | Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:02:03.590796+00:00
-- url     : https://prove2.me/theorems/c2bd8886-8734-554c-96a5-7ad8a9d48121
-- title:
--   Closed Fibre Split Of Arc Data Finite Extension
-- statement:
--   Definitions and structural lemmas for Closed Fibre Split Of Arc Data Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedFibreSplitOfArcDataFiniteExtension.lean

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.SplitAtTrait
section Torus
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'}
def TorPt {D : DegPre R} {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
    {T : Scheme.{0}} (z : T ⟶ (thickObj R I e G).left) {X : Type} (ε : X → D.X) (a : X → Γ(T, ⊤)) : Prop :=
  ∃ τ : T ⟶ (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.X).left,
    τ ≫ g.i.left = z ∧ ∀ x, τ.appTop.hom (charUnit _ D.X (ε x)).val = a x
end Torus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
end GlobalTheory.SplitAtTrait


