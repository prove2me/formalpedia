-- Prove2me | solution 1 for GlobalTheory.FrobDescent.exists_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:04:39.178486+00:00
-- url     : https://prove2.me/submissions/028c9ac5-97a4-4465-9750-90108286edc7

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_06.hex_1a.Thm_P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23
import Theorems.hex_26.hex_1b.Thm_GlobalTheory_FrobDescent_exists_pow_mul
import Theorems.hex_5d.hex_26.Thm_GlobalTheory_FrobDescent_crd_piR_pow
import Theorems.hex_5a.hex_96.Thm_GlobalTheory_FrobDescent_ennreal_volume_ratio_step_cancel
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_FrobDescent_sum_tmul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel
import Theorems.hex_28.hex_a7.Thm_GlobalTheory_Decompl_coeff_actWCbHom
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_Decompl_coeff_inclW
import Theorems.hex_e3.hex_1f.Thm_GlobalTheory_Decompl_crd_gRW
import Theorems.hex_83.hex_30.Thm_GlobalTheory_Decompl_crd_sum
import Theorems.hex_08.hex_3c.Thm_GlobalTheory_Decompl_nearPi_iff_crd
import Theorems.hex_ee.hex_29.Thm_GlobalTheory_Decompl_sub_coeff_zero
import Theorems.hex_95.hex_6f.Thm_GlobalTheory_TiltInvariants_invariant_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.FrobDescent
theorem _root_.solution (K LL : FinExt l) (s : ℕ) (D : Subring (RW LL))
    (hO : ∀ o, algebraMap ↥(OL LL) (RW LL) o ∈ D) (u : RW LL) (hu : u ∈ D)
    (hu' : piR AI LL s * u = 1)
    (hgen : ∀ y ∈ GlobalTheory.TiltInvariants.gen AI K, ∃ w : Ainf l, w.coeff 0 = y ∧
      ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l w : RW LL) ∈ D)
    (hπ : ∀ g ∈ Hinf K, AI.gRW LL g (piR AI LL s) = piR AI LL s)
    (x : RW LL) (hx : ∀ g ∈ Hinf K, AI.gRW LL g x = x) (m : ℕ) :
    ∃ y ∈ D, NearPi AI LL s m (x - y) := by
  choose k hk using fun i => exists_pow_mul AI s ((crd (basisO LL) i x).coeff 0)
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, k i ≤ N :=
    ⟨Finset.univ.sup k, fun i => Finset.le_sup (f := k) (Finset.mem_univ i)⟩
  choose z hz using fun i => hk i N (hN i)
  obtain ⟨x', hx'⟩ : ∃ x', x' = piR AI LL s ^ N * x := ⟨_, rfl⟩
  have hz' : ∀ i, (crd (basisO LL) i x').coeff 0 = algebraMap (OCb l) (Cb l) (z i) := fun i =>
    hx' ▸ (crd_piR_pow AI LL s N x i).trans (hz i)
  have hfix : ∀ g ∈ Hinf K, AI.gRW LL g x' = x' := fun g hg => by
    have h1 := (map_mul (AI.gRW LL g) (piR AI LL s ^ N) x).trans
      (congrArg₂ (· * ·) ((map_pow (AI.gRW LL g) _ N).trans (congrArg (· ^ N) (hπ g hg))) (hx g hg))
    rw [hx']
    exact h1
  have hzf : ∀ i, ∀ g ∈ Hinf K, AI.actT g (z i) = z i := fun i g hg => by
    apply IsFractionRing.injective (OCb l) (Cb l)
    rw [← autCb_alg, ← hz', ← coeff_actWCbHom, ← crd_gRW, hfix g hg]
  choose y hy hy' using fun i =>
    GlobalTheory.TiltInvariants.invariant_approx l P AI K (z i) (hzf i) (N + m)
  choose w hw hw' using fun i => hgen (y i) (hy i)
  have hmem := sum_tmul_mem D hO (basisO LL) (fun i => inclW l (w i)) hw'
  refine ⟨u ^ N * ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] inclW l (w i), mul_mem (pow_mem hu N) hmem,
    Near.cancel (isUnit_iff_exists_inv.2 ⟨u, hu'⟩) (k := N) ?_⟩
  refine ennreal_volume_ratio_step_cancel hu' N x _ ▸ hx' ▸ (nearPi_iff_crd AI LL s _ _).2 fun i => ?_
  have hd : AI.εroot s - 1 ∣ AI.ε - 1 :=
    εroot_sub_pow AI s ▸ dvd_pow_self _ (pow_pos (Fact.out : l.Prime).pos s).ne'
  obtain ⟨c, hc⟩ := (pow_dvd_pow_of_dvd hd (N + m)).trans (hy' i)
  refine ⟨c, ?_⟩
  rw [LinearMap.map_sub, sub_coeff_zero, hz', crd_sum, coeff_inclW, hw, ← map_sub, hc]
end GlobalTheory.FrobDescent
