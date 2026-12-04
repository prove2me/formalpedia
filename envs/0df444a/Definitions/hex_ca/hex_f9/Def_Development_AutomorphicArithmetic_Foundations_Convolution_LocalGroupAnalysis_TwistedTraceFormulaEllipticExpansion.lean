-- Prove2me | Definitions.hex_ca.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_TwistedTraceFormulaEllipticExpansion
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_TwistedTraceFormulaEllipticExpansion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:13:24.427729+00:00
-- url     : https://prove2.me/theorems/caf9e52e-7a65-54ca-bcbe-2648d6879831
-- title:
--   Twisted Trace Formula Elliptic Expansion
-- statement:
--   Definitions and structural lemmas for Twisted Trace Formula Elliptic Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/TwistedTraceFormulaEllipticExpansion.lean

import Definitions.hex_0c.hex_33.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsCompactFundamentalSetOfHeightLe
import Definitions.hex_ee.hex_00.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsHeightBoundOfTwistedEllipticSupport
import Definitions.hex_7a.hex_82.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsIrreducibleCharpolyNormMatchOfTwistedEllip
import Definitions.hex_d8.hex_b1.Def_Development_AutomorphicArithmetic_AdelicQuotients_CharpolyEqOfNormEqOfTwistedConj
import Definitions.hex_97.hex_fc.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdelicGLGaloisBaseChangeDiagonalCompat
import Definitions.hex_ae.hex_c9.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsClosedEmbeddingNormOneAdelicGLBaseChange
import Definitions.hex_f6.hex_97.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnimodularFiniteQuotientMeasureOfCocompact
import Definitions.hex_10.hex_57.Def_Development_AutomorphicArithmetic_AdelicQuotients_QuotientIntegralLtTopOfInvariantClosedEmbedding
import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_06.hex_82.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_secondCountableTopology
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct
noncomputable section
namespace UpperTheory.ConvolutionTheory.G.DiagonalEmbedding
def d1 {K : Type} [Field K] [NumberField K] {n : ℕ} (δ : GL (Fin n) K) : G1 K n :=
  ⟨AdelicGLn.diagonal K n δ, rationalGL_le_normOneGL ⟨δ, rfl⟩⟩
def tw {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K n)} [μ.IsHaarMeasure] (θ : Twist μ) :
    G1 K n →* G1 K n := θ.e.toMulEquiv.toMonoidHom
instance discInf {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Subgroup (G1 K n)) :
    DiscreteTopology ↥(Gam K n ⊓ S) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion (inf_le_left : Gam K n ⊓ S ≤ Gam K n))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
instance discSub {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Subgroup (G1 K n)) :
    DiscreteTopology ↥((Gam K n).subgroupOf S) :=
  DiscreteTopology.of_continuous_injective (β := Gam K n) (f := fun x => ⟨((x : S) : G1 K n), x.2⟩)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun _ _ h => by
      have h1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h1)
theorem closedCent {K : Type} [Field K] [NumberField K] {n : ℕ} (g : G1 K n) :
    IsClosed (Subgroup.centralizer {g} : Set (G1 K n)) := by
  have : (Subgroup.centralizer {g} : Set (G1 K n)) = {x | x * g = g * x} :=
    Set.ext fun x => Subgroup.mem_centralizer_singleton_iff
  rw [this]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
instance lcCent {K : Type} [Field K] [NumberField K] {n : ℕ} (g : G1 K n) :
    LocallyCompactSpace (Subgroup.centralizer {g}) :=
  (closedCent g).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance scCent {K : Type} [Field K] [NumberField K] {n : ℕ} (g : G1 K n) :
    SecondCountableTopology (Subgroup.centralizer {g}) :=
  TopologicalSpace.Subtype.secondCountableTopology _
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] {σ : E ≃ₐ[F] E}
  {n : ℕ} {μ : Measure (G1 E n)} [μ.IsHaarMeasure] {θ : Twist μ}
end
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] {σ : E ≃ₐ[F] E}
  {n : ℕ} {μ : Measure (G1 E n)} [μ.IsHaarMeasure] {θ : Twist μ}
end
end UpperTheory.ConvolutionTheory.G.DiagonalEmbedding


