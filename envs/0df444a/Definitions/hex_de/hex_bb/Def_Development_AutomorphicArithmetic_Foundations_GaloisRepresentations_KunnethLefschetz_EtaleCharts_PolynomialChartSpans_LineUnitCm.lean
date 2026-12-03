-- Prove2me | Definitions.hex_de.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_LineUnitCm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_LineUnitCm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T03:47:46.478165+00:00
-- url     : https://prove2.me/theorems/debb24ad-c8fd-5132-a9be-c66a06d0d1ba
-- title:
--   Line Unit Cm
-- statement:
--   Definitions and structural lemmas for Line Unit Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/LineUnitCm.lean

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_ec.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PBEx
import Definitions.hex_bc.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PBOf
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassEqZeroOfUnitTrivialization
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace UpperTheory.Gal.KunnethLefschetz.G.PBEPf
variable {A B C D : Scheme.{0}} {e : A ⟶ C} {f : B ⟶ D}
def vx (f : B ⟶ D) (i : Fin 2) {U : Scheme.{0}} (x : Sx (cech f) 1 U) : U ⟶ B :=
  (WidePullback.π (fun _ : Fin 2 => yoneda.map f) i).app (op U) x
def vtx (f : B ⟶ D) {U : Scheme.{0}} (x : Sx (cech f) 0 U) : U ⟶ B :=
  (WidePullback.π (fun _ : Fin 1 => yoneda.map f) 0).app (op U) x
def sq (τ : A ⟶ B) (j : C ⟶ D) (w : τ ≫ f = e ≫ j) :
    Arrow.mk (yoneda.map e) ⟶ Arrow.mk (yoneda.map f) :=
  Arrow.homMk (yoneda.map τ) (yoneda.map j) (by simp only [Arrow.mk_hom, ← Functor.map_comp, w])
def cm (τ : A ⟶ B) (j : C ⟶ D) (w : τ ≫ f = e ≫ j) : cech e ⟶ cech f :=
  Arrow.mapCechNerve (sq τ j w)
end UpperTheory.Gal.KunnethLefschetz.G.PBEPf
end


