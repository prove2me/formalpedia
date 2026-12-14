-- Prove2me | Definitions.hex_7e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTrivialisationDescendedClosedTorus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTrivialisationDescendedClosedTorus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:08:47.650055+00:00
-- url     : https://prove2.me/theorems/7e6e7c53-cc2e-5a12-9dbc-4212884b0c07
-- title:
--   Even Cubical Trivialisation Descended Closed Torus
-- statement:
--   Definitions and structural lemmas for Even Cubical Trivialisation Descended Closed Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenCubicalTrivialisationDescendedClosedTorus.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisationDataIsEvenCubicalOnClosedFibreStatement
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfKerLeOfNilpotentReductionStatement
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotentStatement
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOnTorusDescendsAlongLocalHomStatement
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusExtensionDescends
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Definitions.hex_0c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphisms
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusHomPullbackLocalTrivial
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.EvenDesc
section Descent
open GlobalTheory.UU GlobalTheory.SplitTorus
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G₀ B₀ : Over (Sp k)} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀]
  (hB₀ : IsAbelianScheme B₀) {G B : Over (Sp K)} [GrpObj G] [GrpObj B] {X : Type} [AddCommGroup X]
  {φG : G.left ⟶ G₀.left} {φ : B.left ⟶ B₀.left} (hG : IsGrpPullback G G₀ (spMap (algebraMap k K)) φG)
  (hB : IsGrpPullback B B₀ (spMap (algebraMap k K)) φ) (q : G ⟶ B) (i : splitTorus (Sp K) X ⟶ G) [IsMonHom q]
  [Flat q.left] [Surjective q.left] [QuasiCompact q.left] [IsMonHom i] (H : IsPullback i (toUnit _) q η[B])
  (hinv : ∀ (τ : K ≃ₐ[k] K) (s : G.left ⟶ G.left), s ≫ φG = φG → s ≫ G.hom = G.hom ≫ spMap (τ : K →+* K) →
    s ≫ q.left ≫ φ = q.left ≫ φ ∧ bcMap (spMap (τ : K →+* K)) X ≫ i.left = i.left ≫ s)
end Descent
end GlobalTheory.Mum.EvenDesc


