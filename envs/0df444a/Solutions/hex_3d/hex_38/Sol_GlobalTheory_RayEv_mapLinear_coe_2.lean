-- Prove2me | solution 2 for GlobalTheory.RayEv.mapLinear_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:38:11.929365+00:00
-- url     : https://prove2.me/submissions/93145ad1-15fc-4610-a4af-a7d47ce86c7d

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicColimitOfIsNilpotent
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ApolarMonomial
import Definitions.hex_5a.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NatToBEquivariant
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeIntEmbEmbP
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.EigenSplit GlobalTheory.DeRham GlobalTheory.Cris
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv
theorem solution {R S O : Type} [CommRing R] [CommRing S] [CommRing O] (f : R →+* S) {G B : Over (Sp R)}
    [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] {a : OAct O G} {b : OAct O B} {q : G ⟶ B}
    (hq : IsLinearHom a b q) (σ : O →+* S) (v : LieEig f a σ) :
    Lie.mapLinear (isLinearHom_pull f hq) v.1 = (eigMap f hq σ v).1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Lie.mapLinear; try unfold isLinearHom_pull; try unfold eigMap; first | rfl | simp_all | ring | omega | grind | aesop)
