-- Prove2me | Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:59:03.189682+00:00
-- url     : https://prove2.me/theorems/e92bbb1e-4e26-5f4a-95c4-71cfa967e3e4
-- title:
--   Le Wchart One
-- statement:
--   Definitions and structural lemmas for Le Wchart One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LeWchartOne.lean

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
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
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
theorem le_wchart_one {X : Scheme.{0}} (L : LB X) (i : L.ι) :
    L.U i ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => i) :=
  fun _ hy => Set.mem_iInter.2 fun _ => hy
def SameSec {X : Scheme.{0}} {L : LB X} (s : Out.H0 L 1) (th : L.Sec) : Prop :=
  ∀ i, th.f i = (X.presheaf.map (homOfLE (le_wchart_one L i)).op).hom (s.f fun _ => i)
def NonVan {S Y : Scheme.{0}} (p : Y ⟶ S) {M : LB Y} (s : M.Sec) : Prop :=
  ∀ b : S, ∃ y : Y, p y = b ∧ y ∈ Out.nonzeroLocus s
end GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg


