-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.fst_trV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:45:30.633071+00:00
-- url     : https://prove2.me/submissions/a41c41eb-7003-420a-8a9f-8cc290fdd6ec

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_congr
import Theorems.hex_d6.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_comp
import Theorems.hex_57.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_fromSpec
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b9.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_ev_congr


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable (v : epsAt (𝟙 (Sp R)) ⟶ G) (hv : IsTanAt G (𝟙 (Sp R)) v) {V : G.left.Opens} (hV : IsAffineOpen V)
namespace GlobalTheory.CompanionTheory.Ar.InvDer
theorem _root_.solution (g : Γ(G.left, V)) : (trV v hv hV g).fst = g := by
  have h1 := ev_comp (TrivSqZeroExt.fstHom Γ(G.left, V) Γ(G.left, V) Γ(G.left, V)).toRingHom
    (tr v (C := Γ(G.left, V)) hV.fromSpec) V (tr_top v hv _ V (from_top hV))
    (by rw [tr_fst v hv]; exact from_top hV) g
  rw [ev_congr (tr_fst v hv _) V _ (from_top hV), ev_fromSpec] at h1
  exact h1.symm
end GlobalTheory.CompanionTheory.Ar.InvDer
