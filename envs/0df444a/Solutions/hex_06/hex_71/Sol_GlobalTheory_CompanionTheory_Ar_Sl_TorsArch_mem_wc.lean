-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.mem_wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:52:53.558926+00:00
-- url     : https://prove2.me/submissions/8fd6b2bc-9dc9-48f9-a91b-a13dd6ef4b74

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_6e.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_nsmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution {i j : P.L.ι} {v : Fin g → ℂ} (hi : a.pt (N • v) c0 ∈ P.L.U i) (hj : a.pt v c0 ∈ P.L.U j) :
    a.pt v c0 ∈ LB.wchart P.L ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] ![i, j] := by
  rw [pt_nsmul] at hi
  refine Set.mem_iInter.2 fun k => ?_
  fin_cases k
  · exact hi
  · exact hj
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
