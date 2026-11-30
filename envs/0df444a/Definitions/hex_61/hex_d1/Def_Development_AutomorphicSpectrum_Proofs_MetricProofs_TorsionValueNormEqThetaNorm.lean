-- Prove2me | Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:58:37.520701+00:00
-- url     : https://prove2.me/theorems/61d11c4b-ce41-5972-a06c-a5968b08488c
-- title:
--   Torsion Value Norm Eq Theta Norm
-- statement:
--   Definitions and structural lemmas for Torsion Value Norm Eq Theta Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TorsionValueNormEqThetaNorm.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart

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
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
section Val
variable {X Y : Scheme.{0}}
def c0 : Sp ℂ := (default : PrimeSpectrum ℂ)
def ev (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp (x.appLE U ⊤ h).hom
end Val
section Frame
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
abbrev fi (i : P.L.ι) (w : Fin g → ℂ) : ℂ := a.u.fr (fun _ => i) w
theorem exists_chart (x : Sp ℂ ⟶ G.left) : ∃ i, x c0 ∈ P.L.U i := by
  have h : x c0 ∈ ⨆ i, P.L.U i := by rw [P.isLB.cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.1 h
abbrev GenN (P : RigLB G) (N : ℕ) :=
  LB.Gen (LB.LinComb P.L (K := Fin 2) ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] ![1, -((N : ℤ) ^ 2)])
variable {N : ℕ}
def R (t : GenN P N) (i j : P.L.ι) (v : Fin g → ℂ) : ℂ :=
  valF (a.pt v) _ (t.s ![i, j]).val * fi a j v ^ (N ^ 2) / fi a i (N • v)
def Wf (t : GenN P N) (v : Fin g → ℂ) : ℂ :=
  R a t (exists_chart (P := P) (a.pt (N • v))).choose (exists_chart (P := P) (a.pt v)).choose v
end Frame
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch


