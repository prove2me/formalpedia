-- Prove2me | solution 1 for GlobalTheory.SplitHecke.om_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:17.130393+00:00
-- url     : https://prove2.me/submissions/44b150c9-f531-40b6-918f-77a23892b283

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolutionStatement
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_96.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCardStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChartStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplitStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponentStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCosetStatement
import Definitions.hex_e4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorankStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidueStatement
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Theorems.hex_5a.hex_ce.Thm_GlobalTheory_SplitHecke_existsUnique_yw
import Theorems.hex_e9.hex_7c.Thm_GlobalTheory_SplitHecke_isDetAt_detU
import Theorems.hex_ba.hex_5a.Thm_GlobalTheory_SplitHecke_phi_sub
import Theorems.hex_9b.hex_91.Thm_GlobalTheory_SplitHecke_phi_actO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_SW_HaarLevel_intM_iff
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_SplitHecke_intM_iff
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_15.hex_4f.Thm_GlobalTheory_SplitHecke_om_eq_sum
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke
open IsLocalRing GlobalTheory.SplitScalar GlobalTheory.AdelicLatMove
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
variable {S T : HSp D}
variable {βS : GL (Fin S.rank) (Fv D.host.F v)} {βT : GL (Fin T.rank) (Fv D.host.F v)} {c : Fv D.host.F v}
variable {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
open Classical
namespace GlobalTheory.SplitHecke
theorem _root_.solution [Fintype (ResidueField (Ov D v))] (hW : IsWeilDatumO ψ S T χS χT om) (he : IsSplitIdem D e)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hfix : ∀ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), IsHalf e u ∨ IsHalf (cA D e) u → heisO ψ S T u f = f)
    (hΛ : ∀ u : WO S T, IsHalf e u →
      (u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True) ↔ IntM (Ov D v) (phi π βS βT c u)))
    {p : Ov D v} (hp : Irreducible p)
    {U : Matrix (Fin T.rank) (Fin S.rank) (ResidueField (Ov D v)) → WO S T} (hU1 : ∀ w, IsHalf e (U w))
    (hU2 : ∀ w, phi π βS βT c (U w) = yw (Fv D.host.F v) p w)
    {g : GA D S} {h : GA D T} (hg : SuppAt e S g) (hh : SuppAt e T h)
    (Q : Matrix (Fin T.rank) (Fin S.rank) (Fv D.host.F v) → Prop)
    (hQ : ∀ y, IntM (Ov D v) (((rho T π βT h)⁻¹).1 * y * (rho S π βS g).1) ↔ Q y)
    (h1 : ∀ y, IntM (Ov D v) y → Q y)
    (h2 : ∀ y, Q y → IntM (Ov D v) (algebraMap (Ov D v) (Fv D.host.F v) p • y)) :
    om (g, h) f = ((splitFacO χS χT (detU he.1 S g) (detU he.1 T h) : ℂ) *
      ((Real.sqrt (Nat.card {w // Q (yw (Fv D.host.F v) p w)} : ℝ) : ℝ) : ℂ)⁻¹) •
        ∑ w, if Q (yw (Fv D.host.F v) p w) then heisO ψ S T (U w) f else 0 := by
  have hact : ∀ u, IsHalf e u → (actO S T g⁻¹ h⁻¹ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True) ↔
      Q (phi π βS βT c u)) := fun u hu => by rw [hΛ _ (isHalf_actO _ _ hu), phi_actO, hQ]
  have hinj : Function.Injective U := fun w w' hw => by
    have e1 : IntM (Ov D v) (algebraMap (Ov D v) (Fv D.host.F v) p • yw (Fv D.host.F v) p w) := by
      rw [yw, smul_smul, mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hp.ne_zero), one_smul]
      exact intM_iff.2 ⟨_, rfl⟩
    have e0 : IntM (Ov D v) (0 : Matrix (Fin T.rank) (Fin S.rank) (Fv D.host.F v)) := fun _ _ => ⟨0, map_zero _⟩
    exact (existsUnique_yw hp e1).unique (by rwa [sub_self]) (by rwa [← hU2, ← hU2, hw, sub_self])
  have := om_eq_sum hW he hf hfix hg hh (isDetAt_detU he.1 S g) (isDetAt_detU he.1 T h)
    (R := (Finset.univ.filter fun w => Q (yw (Fv D.host.F v) p w)).image U) (fun u hu => ?_) (fun u hu hue => ?_)
    fun u hu hue => (hact u hue).2 (h1 _ ((hΛ u hue).1 hu))
  · rw [this, Finset.card_image_of_injective _ hinj, Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_filter,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨(hact _ (hU1 w)).2 (by rw [hU2]; exact (Finset.mem_filter.1 hw).2), hU1 w⟩
  · have hq := (hact u hue).1 hu
    obtain ⟨w, hw, hwu⟩ := existsUnique_yw hp (h2 _ hq)
    refine ⟨U w, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), ?_⟩, ?_⟩
    · have := ((hQ _).2 hq).sub ((hQ _).2 (h1 _ hw))
      rwa [← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_cancel, hQ] at this
    · rwa [hΛ _ (isHalf_sub hue (hU1 w)), phi_sub, hU2]
    · rintro _ ⟨hu', hm⟩
      obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 hu'
      rw [hΛ _ (isHalf_sub hue (hU1 w')), phi_sub, hU2] at hm
      rw [hwu w' hm]
end GlobalTheory.SplitHecke
