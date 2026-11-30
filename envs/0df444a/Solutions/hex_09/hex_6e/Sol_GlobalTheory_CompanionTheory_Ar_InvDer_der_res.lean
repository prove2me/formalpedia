-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.der_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:07:51.696379+00:00
-- url     : https://prove2.me/submissions/bc35510b-46ed-4ee5-b3d5-be07928e1680

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Theorems.hex_57.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_fromSpec
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_res
import Theorems.hex_26.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_der_apply
import Theorems.hex_03.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_snd_ev_tr
import Theorems.hex_17.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ev_res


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
theorem _root_.solution {V' : G.left.Opens} (hV' : IsAffineOpen V') (le : V' ≤ V) (g : Γ(G.left, V)) :
    der v hv hV' ((G.left.presheaf.map (homOfLE le).op).hom g) =
      (G.left.presheaf.map (homOfLE le).op).hom (der v hv hV g) := by
  have hy : ⊤ ≤ hV'.fromSpec ⁻¹ᵁ V := fun p hp => le (from_top hV' hp)
  have h1 := snd_ev_tr v hv hV (C := Γ(G.left, V')) hV'.fromSpec hy (tr_top v hv _ V hy) g
  rw [← ev_res _ le (tr_top v hv _ V hy) (tr_top v hv _ V' (from_top hV'))] at h1
  rw [der_apply, trV, h1, ← ev_res _ le hy (from_top hV'), ev_fromSpec]
end GlobalTheory.CompanionTheory.Ar.InvDer
