-- Prove2me | solution 1 for GlobalTheory.PowGerm.UnivJets.univ_of_dirs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:51.345801+00:00
-- url     : https://prove2.me/submissions/cbdcc0fe-6abc-4ace-b065-8d49f78de59d

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveOfKerLeMapSupSq
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Theorems.hex_39.hex_57.Thm_GlobalTheory_PowGerm_UnivJets_bij_of_first_order
import Theorems.hex_81.hex_11.Thm_GlobalTheory_PowGerm_UnivJets_exists_lin
import Theorems.hex_83.hex_9d.Thm_GlobalTheory_PowGerm_UnivJets_mem_sq_of_toFirst
import Theorems.hex_7d.hex_1a.Thm_GlobalTheory_PowGerm_UnivJets_toFirst_comp
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_9c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_dualLift
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_c2.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_zR_mem_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.UnivJets
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
open Chart (JetR zR jetAug_zR jet_ext ker_jetAug_pow zR_mem_ker jetTruncR dualLift dualLift_zR fstD kerD_sq)
namespace GlobalTheory.PowGerm.UnivJets
theorem _root_.solution {d : ℕ} {κ : Type} [Fintype κ] (β : Fin d ≃ κ)
    {x : ∀ m, Chart.sp (R₀ := V) (JetR V (Fin d) m) ⟶ G} (hx : Chart.IsUnivChart G d x)
    (z : ∀ m, Chart.sp (R₀ := V) (JetR V κ m) ⟶ G)
    (htr : ∀ m, Chart.spMap (jetTruncR V κ m) ≫ z (m + 1) = z m)
    (haug : ∀ m, Chart.spMap (Chart.jetAug V κ m) ≫ z m = 1)
    (t : Fin d → (JetR V κ 1 →ₐ[V] DualNumber V))
    (ht : ∀ j k, t j (zR 1 (β k)) = if k = j then DualNumber.eps else 0)
    (hdir : ∀ j, Chart.spMap (t j) ≫ z 1 = Chart.spMap (dualLift (Pi.single j 1)) ≫ x 1)
    (A : Type) [CommRing A] [Algebra V A] (aug : A →ₐ[V] V) (m : ℕ) (hA : RingHom.ker aug ^ (m + 1) = ⊥)
    (y : Chart.sp (R₀ := V) A ⟶ G) (hy : Chart.spMap aug ≫ y = 1) :
    ∃! ψ : JetR V κ m →ₐ[V] A, aug.comp ψ = Chart.jetAug V κ m ∧ y = Chart.spMap ψ ≫ z m := by
  choose ψ hψ using fun m => (hx.2.2 _ (Chart.jetAug V κ m) m (ker_jetAug_pow κ m) (z m) (haug m)).exists
  have hψ0 : ∀ m i, Chart.jetAug V κ m (ψ m (zR m i)) = 0 := fun m i =>
    (AlgHom.congr_fun (hψ m).1 (zR m i)).trans (jetAug_zR m i)
  have htf : ∀ j, (fstD V).comp (t j) = Chart.jetAug V κ 1 := fun j => jet_ext fun k => by
    obtain ⟨k, rfl⟩ := β.surjective k
    rw [AlgHom.comp_apply, ht, jetAug_zR]
    split_ifs <;> rfl
  have h1 : ∀ j, (t j).comp (ψ 1) = dualLift (Pi.single j 1) := fun j => by
    refine (hx.2.2 _ (fstD V) 1 kerD_sq _ (Chart.isTan_dualLift hx (Pi.single j 1))).unique ⟨?_, ?_⟩
      ⟨Chart.fstD_comp_dualLift _, rfl⟩
    · rw [← AlgHom.comp_assoc, htf, (hψ 1).1]
    · rw [← hdir, ← Chart.spMap_comp, Category.assoc, ← (hψ 1).2]
  have h2 : ∀ i, ψ 1 (zR 1 i) = zR 1 (β i) := fun i => by
    obtain ⟨c, hc⟩ := exists_lin _ (hψ0 1 i)
    have hcj : ∀ j, c (β j) = if j = i then 1 else 0 := fun j => by
      have e := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun (h1 j) (zR 1 i))
      rw [AlgHom.comp_apply, hc, dualLift_zR, TrivSqZeroExt.snd_inr, ← β.sum_comp, map_sum, TrivSqZeroExt.snd_sum,
        Finset.sum_eq_single j] at e
      · rw [map_smul, ht, if_pos rfl, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, _root_.mul_one,
          Pi.single_apply] at e
        rw [e]
        simp only [eq_comm]
      · intro k _ hk
        rw [map_smul, ht, if_neg hk, smul_zero, TrivSqZeroExt.snd_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hc, ← β.sum_comp, Finset.sum_eq_single i]
    · rw [hcj, if_pos rfl, one_smul]
    · intro k _ hk
      rw [hcj, if_neg hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h3 : ∀ m, (toFirst κ m).comp (ψ (m + 1)) = (ψ 1).comp (toFirst (Fin d) m) := fun m => by
    have hp : RingHom.ker (Chart.jetAug V κ 1) ^ (m + 1 + 1) = ⊥ :=
      le_bot_iff.1 ((Ideal.pow_le_pow_right (by omega)).trans (ker_jetAug_pow κ 1).le)
    have ha : ∀ κ' : Type, (Chart.jetAug V κ' 1).comp (toFirst κ' m) = Chart.jetAug V κ' (m + 1) := fun κ' =>
      jet_ext fun k => (jetAug_zR (R := V) 1 k).trans (jetAug_zR (R := V) (m + 1) k).symm
    refine (hx.2.2 _ (Chart.jetAug V κ 1) (m + 1) hp (z 1) (haug 1)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [← AlgHom.comp_assoc, ha, (hψ _).1]
    · rw [← Chart.spMap_comp, Category.assoc, ← (hψ _).2, toFirst_comp z htr]
    · rw [← AlgHom.comp_assoc, (hψ _).1, ha]
    · rw [← Chart.spMap_comp, Category.assoc, toFirst_comp x hx.1, ← (hψ _).2]
  have h4 : ∀ m i, ψ m (zR m i) - zR m (β i) ∈ RingHom.ker (Chart.jetAug V κ m) ^ 2 := by
    intro m i
    cases m with
    | zero =>
      have hb : RingHom.ker (Chart.jetAug V κ 0) = ⊥ := (pow_one _).symm.trans (ker_jetAug_pow κ 0)
      have : ψ 0 (zR 0 i) - zR 0 (β i) ∈ RingHom.ker (Chart.jetAug V κ 0) :=
        Ideal.sub_mem _ (hψ0 0 i) (zR_mem_ker 0 _)
      rw [hb, Ideal.mem_bot] at this
      rw [this]
      exact Ideal.zero_mem _
    | succ m =>
      apply mem_sq_of_toFirst
      rw [map_sub, sub_eq_zero]
      exact (AlgHom.congr_fun (h3 m) (zR (m + 1) i)).trans (h2 i)
  let e := AlgEquiv.ofBijective (ψ m) (bij_of_first_order β (ψ m) (h4 m))
  have he : (e.symm : JetR V κ m →ₐ[V] JetR V (Fin d) m).comp (ψ m) = AlgHom.id V _ :=
    AlgHom.ext fun w => e.symm_apply_apply w
  have he' : (ψ m).comp (e.symm : JetR V κ m →ₐ[V] JetR V (Fin d) m) = AlgHom.id V _ :=
    AlgHom.ext fun w => e.apply_symm_apply w
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hu⟩ := hx.2.2 A aug m hA y hy
  refine ⟨φ.comp e.symm, ⟨?_, ?_⟩, ?_⟩
  · rw [← AlgHom.comp_assoc, hφ1, ← (hψ m).1, AlgHom.comp_assoc, he', AlgHom.comp_id]
  · rw [(hψ m).2, ← Category.assoc, Chart.spMap_comp, AlgHom.comp_assoc, he, AlgHom.comp_id]
    exact hφ2
  · rintro φ' ⟨h5, h6⟩
    rw [(hψ m).2, ← Category.assoc, Chart.spMap_comp] at h6
    have := hu (φ'.comp (ψ m)) ⟨by rw [← AlgHom.comp_assoc, h5, (hψ m).1], h6⟩
    rw [← this, AlgHom.comp_assoc, he', AlgHom.comp_id]
end GlobalTheory.PowGerm.UnivJets
