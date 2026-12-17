-- Prove2me | solution 1 for GlobalTheory.ConstLatRel.w_le_one_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:33.905485+00:00
-- url     : https://prove2.me/submissions/d098df9f-2be2-4cb8-b499-655359b998ac

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_85.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvaluesStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_12.hex_99.Thm_GlobalTheory_ZH_PowSec_Reg_mem_O
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLatRel
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ConstLatRel
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {x : F} (hx : IsIntegral ℤ x) :
    e.w (algebraMap F (AlgebraicClosure F) x) ≤ 1 := by
  have h1 : IsIntegral ℤ (algebraMap F (AlgebraicClosure F) x) := hx.algebraMap
  have h2 : IsIntegral e.O (algebraMap F (AlgebraicClosure F) x) := h1.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [← hy]
  exact (e.mem_O _).1 y.2
end GlobalTheory.ConstLatRel
