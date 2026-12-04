-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.chart_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:23:47.675146+00:00
-- url     : https://prove2.me/submissions/7509dd2a-9ec9-4f44-a865-99a71f7bda60

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_le_C
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (c : BChart q i π d V) (S : Finset (Fin d)) (k : Fin d) (hk : k ∈ S) (j : Fin d) :
    (π.appLE V (S.inf c.C) (inf_le_pre c ⟨k, hk⟩)).hom (c.t j) =
      (π.appLE V (S.inf c.C) (inf_le_pre c ⟨k, hk⟩)).hom (c.t k) * rs (inf_le_C c hk) (c.u k j) := by
  have hm : (MvPolynomial.C (c.t j) - MvPolynomial.C (c.t k) * MvPolynomial.X j : MvPolynomial (Fin d) Γ(Z, V)) ∈
      RingHom.ker (MvPolynomial.eval₂Hom (π.appLE V (c.C k) (c.C_le k)).hom (c.u k)) := by
    rw [c.rel k]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  rw [RingHom.mem_ker] at hm
  simp only [map_sub, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at hm
  have hrs : ∀ x, rs (inf_le_C c hk) ((π.appLE V (c.C k) (c.C_le k)).hom x) = (π.appLE V (S.inf c.C) (inf_le_pre c ⟨k, hk⟩)).hom x := by
    intro x
    change (Y.presheaf.map (homOfLE _).op).hom ((π.appLE V _ _).hom x) = (π.appLE V _ _).hom x
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rw [← hrs, ← hrs, ← map_mul]
  exact congrArg _ (sub_eq_zero.1 hm)
end GlobalTheory.CompanionTheory.ChartBijOf
