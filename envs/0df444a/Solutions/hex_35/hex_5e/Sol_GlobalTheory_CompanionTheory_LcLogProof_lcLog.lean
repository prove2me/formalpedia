-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcLogProof.lcLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:15:17.203422+00:00
-- url     : https://prove2.me/submissions/f425341e-1d21-4aaf-a028-fb322cd23ac5

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_9b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemMulEqZero
import Theorems.hex_b8.hex_2d.Thm_GlobalTheory_CompanionTheory_LcLogProof_teich_sum_one
import Theorems.hex_20.hex_e8.Thm_GlobalTheory_CompanionTheory_LcLogProof_mul_pow_congr
import Theorems.hex_ef.hex_55.Thm_GlobalTheory_CompanionTheory_LcLogProof_pow_on_part
import Theorems.hex_97.hex_4f.Thm_GlobalTheory_CompanionTheory_LcLogProof_ug_injective
import Theorems.hex_86.hex_c6.Thm_GlobalTheory_CompanionTheory_LcLogProof_kb_rho
import Theorems.hex_45.hex_01.Thm_GlobalTheory_CompanionTheory_LcLogProof_root_pow
import Theorems.hex_db.hex_57.Thm_GlobalTheory_CompanionTheory_LcLogProof_log_on_part
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcLogProof
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LcLogProof
theorem _root_.solution : CrystallineSemistableComparison.E.LcIdem → CrystallineSemistableComparison.E.LcSpec → CrystallineSemistableComparison.E.LcCover → CrystallineSemistableComparison.E.LogEx → CrystallineSemistableComparison.E.LogMul → CrystallineSemistableComparison.E.LogEps →
    CrystallineSemistableComparison.E.EpsRoot → CrystallineSemistableComparison.E.LcLog := by
  intro hI hS _ hEx hMul hEps hR l _ H r A hA n u f hp
  obtain ⟨η, hη, hsh⟩ := hR l n
  obtain ⟨e, he, hiff, -⟩ := hI l H A hA (ZMod (l ^ n)) f
  have hz : A.sharp (A.s η) ^ l ^ n = 1 := by rw [hsh A]; exact root_pow A n
  have hη' : (A.s η) ^ l ^ n = A.s (epsilon l) := by rw [← map_pow, hη]
  have hid : ∀ a, IsIdempotentElem (A.sharp (e a)) := fun a => by
    show _ * _ = _
    rw [← map_mul, (he.idem a).eq]
  have hE : ∀ a : ZMod (l ^ n), A.sharp (e a) * (A.sharp u - A.sharp (A.s η) ^ a.val) = 0 := by
    intro a
    have hidg : IsIdempotentElem (algebraMap A.U A.Ug (A.sharp (e a))) := (hid a).map _
    have h := pow_on_part r A n f _ hp a _ hidg (fun p hpn => (hiff a p).1 hpn)
    rw [kb_rho] at h
    apply ug_injective H A
    rw [map_zero, ← h, hsh A]
    simp only [map_mul, map_sub, map_pow]
  have hsum : ∑ a, A.sharp (e a) = 1 := by
    have := congrArg A.th (teich_sum_one A he)
    rwa [map_sum, map_one] at this
  have h1 : A.th (WittVector.teichmuller l (u ^ l ^ n)) = 1 := by
    have e0 : A.th (WittVector.teichmuller l (u ^ l ^ n)) = A.sharp u ^ l ^ n := map_pow A.sharp u _
    rw [e0, ← one_mul (A.sharp u ^ l ^ n), ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : A.sharp (e a) * A.sharp u = A.sharp (e a) * A.sharp (A.s η) ^ a.val := by
      linear_combination hE a
    rw [mul_pow_congr h2, ← pow_mul, mul_comm a.val, pow_mul, hz, one_pow, mul_one]
  obtain ⟨y, hy⟩ := (hEx l A n).1 _ h1
  have hloc := fun a : ZMod (l ^ n) => log_on_part hEx hMul hEps A n hη' hz (he.idem a) (hE a) h1 hy
  have hsumA : ∑ a, A.toAcr n (WittVector.teichmuller l (e a)) = 1 := by
    rw [← map_sum, teich_sum_one A he, map_one]
  have hlc := ((hS l H A hA n).2.2.2 f e he (fun a p hpn => (hiff a p).1 hpn))
  have hfin : y = (ACris.periodT (untilt_epsilon (p := l)) : Acris l) • lcA A n f := by
    rw [Algebra.smul_def, hlc]
    show y = A.cris n _ * _
    rw [← one_mul y, ← hsumA, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hloc a]; ring
  rwa [← hfin]
end GlobalTheory.CompanionTheory.LcLogProof
