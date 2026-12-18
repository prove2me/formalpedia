-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.IntPt.actOm_eOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:55:30.439736+00:00
-- url     : https://prove2.me/submissions/cc10f8cf-66e5-461c-b20e-6d2f979d2ef6

import Mathlib
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Definitions.hex_1c.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtOmPHtEval
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_ZH_GradedCharts_proj_mem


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField
open scoped TensorProduct NNReal CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.HTm
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} (ct : At S κ p) {Z : ct.Mdl} {n : ℕ}
variable {ct}
open GlobalTheory.LocM.HTm.IntPt
variable (y : IntPt Z)
namespace GlobalTheory.LocM.HTm.IntPt
theorem _root_.solution (σ : D.host.E →+* ℂ) (a : 𝓞 D.host.E) (v : y.Om) :
    y.actOm a (y.eOm σ v) = y.fK (embK Z.i.c σ a) • y.eOm σ v := by
  classical
  exact EigenSplit.mem_eigenSub.1 (EigenSplit.proj_mem ((isSplitting_embK Z.i.c).map y.fK) y.actOm σ v) a
end GlobalTheory.LocM.HTm.IntPt
