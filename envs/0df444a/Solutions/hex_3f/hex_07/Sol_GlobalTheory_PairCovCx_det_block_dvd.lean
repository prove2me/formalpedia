-- Prove2me | solution 1 for GlobalTheory.PairCovCx.det_block_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:46:35.49234+00:00
-- url     : https://prove2.me/submissions/f413fba1-9d38-412f-b357-706a0bd34abb

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetup
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormula
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionValueCompatible
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_ec.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeMetric
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovCx
open GlobalTheory.GradedNorm GlobalTheory.FlagCovDivCore GlobalTheory.FlagCovWeight Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.PairCovCx
theorem _root_.solution (S : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n)
    (h : ∀ a b : Fin n, (b : ℕ) < k → k ≤ a → S a b = 0) :
    (S.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ∣ S.det := by
  rw [Matrix.twoBlockTriangular_det S (fun a => (a : ℕ) < k) fun a ha b hb => h a b hb (not_lt.1 ha)]
  let e : Fin k ≃ {a : Fin n // (a : ℕ) < k} := ⟨fun a => ⟨Fin.castLE hk a, a.2⟩, fun a => ⟨a.1, a.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [← det_submatrix_equiv_self e]
  exact Dvd.intro _ rfl
end GlobalTheory.PairCovCx
