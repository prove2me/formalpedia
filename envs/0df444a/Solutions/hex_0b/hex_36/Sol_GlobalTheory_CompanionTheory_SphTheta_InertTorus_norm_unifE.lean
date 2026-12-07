-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertTorus.norm_unifE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:11.033313+00:00
-- url     : https://prove2.me/submissions/f833a109-e7ec-4d0d-8917-af19b289171d

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_a1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuation
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_unif_ne_zero
import Theorems.hex_86.hex_79.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_coe_unifE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertTorus
open GlobalTheory.CompanionTheory.NormGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
namespace GlobalTheory.CompanionTheory.SphTheta.InertTorus
theorem _root_.solution (hd : Module.finrank F E = 2) (m : ℤ) :
    Algebra.norm F ((unifE F E m : Eˣ) : E) = (GLnLocal.uniformizer F : F) ^ (m + m) := by
  rw [coe_unifE, Algebra.norm_algebraMap, hd, zpow_add₀ unif_ne_zero, pow_two]
end GlobalTheory.CompanionTheory.SphTheta.InertTorus
