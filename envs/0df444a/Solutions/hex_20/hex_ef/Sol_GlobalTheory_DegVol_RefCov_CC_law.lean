-- Prove2me | solution 1 for GlobalTheory.DegVol.RefCov.CC_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:31.353721+00:00
-- url     : https://prove2.me/submissions/3493048f-3241-41e6-bca9-0c88d4214834

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_d3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundSkew
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Definitions.hex_8f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayersStatement
import Definitions.hex_48.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueMulMemBoxTriangularLayersStatement
import Definitions.hex_b4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerFromCoordinatesProductLawStatement
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
import Definitions.hex_76.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureCommonStabilizerCoordsBoxImageStatement
import Definitions.hex_bb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealFrameAutomorphismUnitriangularRowsCoordsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelMatrixSkewCoordinatesRationalAutStatement
import Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
import Definitions.hex_75.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLiftStatement
import Definitions.hex_b5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalSetRowsMiddleSpaceStatement
import Definitions.hex_a5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBoundsStatement
import Definitions.hex_4f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBounds
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_DegVol_RefCov_rset_eq
import Theorems.hex_ed.hex_04.Thm_GlobalTheory_DegVol_RefCov_exists_CC
import Theorems.hex_cc.hex_77.Thm_GlobalTheory_T_commonStabilizerFromCoordinates_product_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCov
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {N : NF H r} {k : ℕ} {ι : Type}
  {σ : ι → (K →+* ℂ)} {ρ : ℝ} {β : Fin r → ℕ} {Φ : ι → V → Fin (2 * r + k + 1) → ℂ} {z z' : ι → Fin (2 * r + k + 1) → ℂ}
  {g : ι → Mat k r}
omit [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegVol.RefCov
theorem _root_.solution (hF : ∀ v, IsFrameOf N k (σ v) ρ β (Φ v) (z v) (z' v) (g v)) (p q : Crd ι k r N.j β) :
    ∃ w, CC p * CC q = CC w ∧
      (∀ i : UTin β, (∀ l : UTin β, l.1.1.2.val - l.1.1.1.val < i.1.1.2.val - i.1.1.1.val → p.1 l = 0) →
        w.1 i = p.1 i + q.1 i) ∧ (p.1 = 0 → w.2.1 = p.2.1 + q.2.1) ∧ (p.1 = 0 → p.2.1 = 0 → w.2.2 = p.2.2 + q.2.2) := by
  obtain ⟨w, hw⟩ := exists_CC hF (CC p * CC q) fun v =>
    (rset_eq hF v).2.1.2.2.2.1 _ ((rset_eq hF v).1 ▸ ⟨_, rfl⟩) _ ((rset_eq hF v).1 ▸ ⟨_, rfl⟩)
  have h := fun v => (GlobalTheory.T.commonStabilizerFromCoordinates_product_law k r N.j β).2 (atP p v) (atP q v) (atP w v) (congrFun hw v).symm
  refine ⟨w, hw.symm, fun i hi => funext fun v => (h v).1 i fun l hl => congrFun (hi l hl) v, fun h1 => ?_,
    fun h1 h2 => ?_⟩
  · funext a v
    exact congrFun ((h v).2.1 (funext fun i => congrFun (congrFun h1 i) v)) a
  · have h3 := fun v => (h v).2.2 (funext fun i => congrFun (congrFun h1 i) v) (funext fun i => congrFun (congrFun h2 i) v)
    refine Prod.ext ?_ ?_
    · funext a v
      exact congrFun (congrArg Prod.fst (h3 v)) a
    · funext a v
      exact congrFun (congrArg Prod.snd (h3 v)) a
end GlobalTheory.DegVol.RefCov
