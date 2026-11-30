-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:38.441415+00:00
-- url     : https://prove2.me/submissions/e1c79f8f-4ee1-44eb-8ac5-1484ea319385

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_exists_coords
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
theorem _root_.solution {A Ω L Li V T I : Type} [CommRing A] [Field Ω] [Field L] [AddCommGroup Li] [Module Ω Li]
    [AddCommGroup V] [Module L V] [AddCommGroup T] [Module A T] [Fintype I] [DecidableEq I]
    (g : A →+* Ω) (hg : Function.Injective g) (v : A →+* L) (i : T →+ Li) (hi : ∀ (a : A) t, i (a • t) = g a • i t)
    (β : T →+ V) (hβ : ∀ (a : A) t, β (a • t) = v a • β t)
    (hlift : ∀ ψ : T →+ L, (∀ (a : A) t, ψ (a • t) = v a * ψ t) → ∃ F : V →ₗ[L] L, ∀ t, F (β t) = ψ t)
    (hgen : ∀ P : Submodule L V, (∀ t, β t ∈ P) → P = ⊤)
    (Vg : I → Submodule Ω Li) (hVg : iSupIndep Vg) (W : I → Submodule L V) (hW : iSupIndep W)
    (hdec : ∀ t, ∃ f : I → T, (∀ j, i (f j) ∈ Vg j) ∧ t = ∑ j, f j)
    (hβW : ∀ j t, i t ∈ Vg j → β t ∈ W j)
    (lab : I) {m : ℕ} (b : Fin m → T) (hb : LinearIndependent Ω fun k => i (b k))
    (hbV : ∀ k, i (b k) ∈ Vg lab)
    (hsp : ∀ t, i t ∈ Vg lab → ∃ r : Fin m → A, t = ∑ k, r k • b k) :
    LinearIndependent L (fun k => β (b k)) ∧ Submodule.span L (Set.range fun k => β (b k)) = W lab := by

  have hdisj : Disjoint (Submodule.span Ω (Set.range fun k => i (b k))) (⨆ j, ⨆ (_ : j ≠ lab), Vg j) :=
    (hVg lab).mono_left (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hbV k))
  obtain ⟨π, hπ, hπ0⟩ := exists_coords _ hb _ hdisj
  have hπV : ∀ j, j ≠ lab → ∀ t, i t ∈ Vg j → π (i t) = 0 := fun j hj t ht =>
    hπ0 _ (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ht))

  have key : ∀ t, ∃ r : Fin m → A, ∀ k, π (i t) k = g (r k) := by
    intro t
    obtain ⟨f, hf, rfl⟩ := hdec t
    obtain ⟨r, hr⟩ := hsp _ (hf lab)
    refine ⟨r, fun k => ?_⟩
    have h1 : π (i (∑ j, f j)) = π (i (f lab)) := by
      rw [map_sum, map_sum, Finset.sum_eq_single lab (fun j _ hj => hπV j hj _ (hf j)) (by simp)]
    rw [h1, hr, map_sum, map_sum]
    simp only [hi, map_smul, hπ]
    simp [Finset.sum_apply, Pi.single_apply]
  choose c hc using key
  have hcb : ∀ j k, c (b j) k = if k = j then 1 else 0 := fun j k => hg (by
    rw [← hc, hπ, Pi.single_apply]
    split_ifs <;> simp)
  have hadd : ∀ t t' k, c (t + t') k = c t k + c t' k := fun t t' k => hg (by
    rw [← hc, map_add, map_add, map_add, ← hc, ← hc]; rfl)
  have hsm : ∀ (a : A) t k, c (a • t) k = a * c t k := fun a t k => hg (by
    rw [← hc, hi, map_smul, map_mul, ← hc]; rfl)
  have hF : ∀ k, ∃ F : V →ₗ[L] L, ∀ t, F (β t) = v (c t k) := fun k =>
    hlift (AddMonoidHom.mk' (fun t => v (c t k)) fun t t' => by simp [hadd]) fun a t => by simp [hsm]
  choose F hFβ using hF
  refine ⟨Fintype.linearIndependent_iff.2 fun w hw k => ?_, le_antisymm ?_ fun x hx => ?_⟩
  · have := congrArg (F k) hw
    simp only [map_sum, map_smul, hFβ, hcb, map_zero, smul_eq_mul] at this
    simpa using this
  · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hβW _ _ (hbV k))
  · set S := Submodule.span L (Set.range fun k => β (b k)) with hS
    have hSle : S ≤ W lab := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hβW _ _ (hbV k))
    have htop : S ⊔ (⨆ j, ⨆ (_ : j ≠ lab), W j) = ⊤ := hgen _ fun t => by
      obtain ⟨f, hf, rfl⟩ := hdec t
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j = lab
      · subst hj
        refine Submodule.mem_sup_left ?_
        obtain ⟨r, hr⟩ := hsp _ (hf j)
        rw [hr, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [hβ]
        exact S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hβW j _ (hf j))))
    have hx' : x ∈ S ⊔ (⨆ j, ⨆ (_ : j ≠ lab), W j) := by rw [htop]; trivial
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hx'
    have hw' : w ∈ W lab := by
      have := (W lab).sub_mem hx (hSle ha)
      simpa using this
    have h0 : w = 0 := (Submodule.disjoint_def.1 (hW lab)) w hw' hw
    simpa [h0] using ha
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
