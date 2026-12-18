-- Prove2me | solution 1 for GlobalTheory.ArSelfObj.down_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:38:25.550196+00:00
-- url     : https://prove2.me/submissions/57a32ff5-3e6e-4d5b-85d4-262cddd39fc3

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_64.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModelStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNormsStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormula
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a0.hex_a2.Thm_GlobalTheory_Mean4O_CoverHt_isPreimmersion_j
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArSelfObj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ArInt ReciprocityTheory.AnForm.M
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} {I : ManIs M Y} {V : Cover Y}
  {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, CxPts V.p σ → M.X (ε σ)}
namespace GlobalTheory.ArSelfObj
theorem _root_.solution (hd : V.IsDown I ε π) {σ : 𝓞 F →+* ℂ} (y' : CxPts V.p σ) {z : Sp ℂ ⟶ V.G} (h : y'.1 = z ≫ V.j) :
    (I.pt _ (π σ y')).1 = z ≫ V.π := by
  have := CoverHt.isPreimmersion_j V
  obtain ⟨w, h₁, h₂⟩ := (hd σ).2 y'
  have h₃ : w = z := by rw [← cancel_mono V.j, h₁, h]
  rw [← h₂, h₃]
end GlobalTheory.ArSelfObj
