-- Prove2me | solution 2 for GlobalTheory.CovInt.sum_padicValNat_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:29:18.660775+00:00
-- url     : https://prove2.me/submissions/0d198744-c2ad-4b2d-a3b2-7e48cd2e03b2

import Mathlib
import Definitions.hex_a1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThFamMono
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfSpan
import Definitions.hex_ae.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralFourierCoeffClassIndicatorLevelPoint
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_TransUnit_LiftLaws_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovInt
open IsDedekindDomain
theorem _root_.solution (v : ℕ → ℤ) (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) (h0 : ∀ a, 0 ≤ v a)
    {N : ℕ} (hN : N ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, (padicValNat p N : ℤ) * v p ≤ v N := by
  have v1 : v 1 = 0 := by
    have := hv 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this; linarith
  have vpow : ∀ p k : ℕ, p ≠ 0 → v (p ^ k) = k * v p := by
    intro p k hp
    induction k with
    | zero => simp [v1]
    | succ k ih => rw [pow_succ, hv _ _ (pow_ne_zero _ hp) hp, ih]; push_cast; ring
  have main : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ N : ℕ, N ≠ 0 →
      ∑ p ∈ s, (padicValNat p N : ℤ) * v p ≤ v N := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ N _; simp [h0]
    | @insert p s hps ih =>
      intro hs N hN
      rw [Finset.sum_insert hps]
      have hp : p.Prime := hs p (Finset.mem_insert_self _ _)
      haveI := Fact.mk hp
      obtain ⟨M, hM⟩ : p ^ padicValNat p N ∣ N := pow_padicValNat_dvd
      have hpa0 : p ^ padicValNat p N ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hM0 : M ≠ 0 := by
        rintro rfl; rw [mul_zero] at hM; exact hN hM
      have key : ∀ q ∈ s, (padicValNat q N : ℤ) * v q = (padicValNat q M : ℤ) * v q := by
        intro q hq
        have hqp : q.Prime := hs q (Finset.mem_insert_of_mem hq)
        have hne : q ≠ p := fun h => hps (h ▸ hq)
        haveI := Fact.mk hqp
        have : padicValNat q N = padicValNat q M := by
          conv_lhs => rw [hM]
          rw [padicValNat.mul hpa0 hM0, padicValNat.pow, padicValNat_primes hne]
          simp
        rw [this]
      rw [Finset.sum_congr rfl key]
      have ihM := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) M hM0
      have hvN : v N = (padicValNat p N : ℤ) * v p + v M := by
        conv_lhs => rw [hM]
        rw [hv _ _ hpa0 hM0, vpow _ _ hp.ne_zero]
      rw [hvN]; linarith
  exact main s hs N hN
