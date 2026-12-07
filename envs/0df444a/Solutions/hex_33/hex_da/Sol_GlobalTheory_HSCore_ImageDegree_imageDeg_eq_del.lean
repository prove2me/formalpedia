-- Prove2me | solution 1 for GlobalTheory.HSCore.ImageDegree.imageDeg_eq_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:20:52.298842+00:00
-- url     : https://prove2.me/submissions/d7f5d85f-07f0-4fa7-920e-f53815a49e7e

import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_24.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfIntStatement
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_f7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageDegEqDel
import Theorems.hex_48.hex_4c.Thm_GlobalTheory_Adelic_HeightExists_isPrime_imageIdeal
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Adelic_LinSys_isHomogeneous_imageIdeal
import Theorems.hex_c3.hex_ab.Thm_GlobalTheory_CompHt_IsImageDeg_imageDeg_eq
import Theorems.hex_97.hex_27.Thm_GlobalTheory_CompHt_Presents_imageDeg_eq
import Theorems.hex_98.hex_30.Thm_GlobalTheory_T_degree_image_birational_linearSystem_eq_selfInt
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open Formalism.L2.Pj Formalism.NormVectorIdentities.Items
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSCore GlobalTheory.HSCore.ImageDegree
namespace GlobalTheory.HSCore.ImageDegree
theorem _root_.solution : Quoted → ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F) (V Ω : Type) [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] [Field Ω] [Algebra F Ω] (Nm : (F →+* ℂ) → V → ℝ) (W : Submodule (𝓞 F) V) (ev : V →ₗ[F] Ω), T.IsGeometric → T.Birational → CompHt.Presents T.toHermSys Nm W ev → (CompHt.imageDeg ev T.D : ℤ) = T.del := by
  intro hQ F _ _ T V Ω _ _ _ _ _ _ Nm W ev hG hB hP
  obtain ⟨-, hdeg, hdim⟩ := GlobalTheory.T.degree_image_birational_linearSystem_eq_selfInt hQ F T.toLinSys hG.alg.variety hG.alg.bpf hB
  obtain ⟨f, hf, -⟩ := hQ.chowInt F T.N T.D T.imageIdeal T.toLinSys.isHomogeneous_imageIdeal
    (GlobalTheory.Adelic.HeightExists.isPrime_imageIdeal hG.alg.variety) hdim
  rw [hP.imageDeg_eq hf]
  exact hdeg
end GlobalTheory.HSCore.ImageDegree
