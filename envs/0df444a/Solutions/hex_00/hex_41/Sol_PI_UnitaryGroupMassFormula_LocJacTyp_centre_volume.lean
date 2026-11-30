-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.centre_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:33:02.080277+00:00
-- url     : https://prove2.me/submissions/cd0a1941-f2a0-405f-bc3d-63457dca2e2c

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
import Definitions.hex_dc.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitShear
import Definitions.hex_ac.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_CentreVolume
import Theorems.hex_f0.hex_1f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_box_measure_mul
import Theorems.hex_a1.hex_c2.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_locallyCompact_Fv
import Theorems.hex_1f.hex_d3.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_secondCountable_Fv
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_67.hex_f6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_isUnit_pt
import Theorems.hex_8a.hex_29.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_mem_iff
import Theorems.hex_bc.hex_08.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_norm_pt
import Theorems.hex_45.hex_65.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_p_pt
import Theorems.hex_81.hex_bb.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_p_sc
import Theorems.hex_55.hex_2a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_p_sig
import Theorems.hex_cc.hex_9c.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_shear_box
import Theorems.hex_6c.hex_5a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_shear_first_coordinate
import Theorems.hex_9e.hex_e3.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_shear_second_coordinate
import Theorems.hex_dd.hex_93.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_inv
import Theorems.hex_d8.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_mul
import Theorems.hex_18.hex_fd.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pos
import Theorems.hex_11.hex_be.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pow
import Theorems.hex_fd.hex_ea.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_alp_ne_zero
import Theorems.hex_92.hex_4f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_exists_SD
import Theorems.hex_0d.hex_b7.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_haar_shear
import Theorems.hex_ef.hex_2f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_natCast_ne_zero
import Theorems.hex_0f.hex_06.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_obox_compact
import Theorems.hex_4e.hex_c8.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_obox_nonempty
import Theorems.hex_a8.hex_63.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_obox_open
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain PI.LocJacTyp
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv
attribute [local instance] Sd.finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace PI.UnitaryGroupMassFormula.LocJacTyp
theorem _root_.solution : VolZZ σ v := by
  intro g r TF TF' m hS hg hTF hTF' hdiff μ hμ hm
  haveI := hμ
  obtain ⟨D⟩ := exists_SD hS
  have hp0 : ∀ s t, D.p 0 (D.pt s t) = s := fun s t => (D.p_pt s t).1
  have hp1 : ∀ s t, D.p 1 (D.pt s t) = t := fun s t => (D.p_pt s t).2
  have hg0 : (g : Fv F v) ≠ 0 := natCast_ne_zero v hg
  have hgO : (g : Fv F v) ∈ v.adicCompletionIntegers F := natCast_mem _ g
  have hT1 : ∀ a b, sigR (Fv F v) σ (TF b a) = TF a b := hTF
  have hT1' : ∀ a b, sigR (Fv F v) σ (TF' b a) = TF' a b := hTF'
  have hf : ∀ a b, D.p 1 (TF a b) = D.p 0 (TF b a) := fun a b => by rw [← hT1 a b, (D.p_sig _).2]
  have hf' : ∀ a b, D.p 1 (TF' a b) = D.p 0 (TF' b a) := fun a b => by rw [← hT1' a b, (D.p_sig _).2]
  obtain ⟨t, ht⟩ : ∃ t : Fin (r + 1) × Fin (r + 1) → Fv F v, ∀ k, t k = alp v r k.1 * alp v r k.2 :=
    ⟨_, fun _ => rfl⟩
  have ht0 : ∀ k, t k ≠ 0 := fun k => by rw [ht]; exact mul_ne_zero (alp_ne_zero v r _) (alp_ne_zero v r _)
  obtain ⟨y, hy⟩ : ∃ y : Fin (r + 1) × Fin (r + 1) → Fv F v ⊗[F] E,
      ∀ k, y k = D.pt (((g : Fv F v)⁻¹) ^ 2 * t k) ((g : Fv F v)⁻¹ * t k) := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (r + 1) × Fin (r + 1) → Fv F v ⊗[F] E,
      ∀ k, κ k = D.pt (-(D.p 0 (TF k.1 k.2) + D.p 0 (TF' k.1 k.2)) / t k) (-(D.p 0 (TF k.2 k.1)) / t k) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ i j, (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F := by
    intro i j
    have := hdiff i j
    rw [D.mem_iff] at this
    simpa only [map_mul, map_sub, D.p_sc] using this.1
  have hset : ZZTyp σ v g r TF TF' = (D.shear Prod.swap) ⁻¹' ((fun w => w + κ) ⁻¹'
      Set.univ.pi fun k => {c | y k * c ∈ OEv (E := E) v}) := by
    ext z
    simp only [ZZTyp, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Pi.add_apply]
    have hR : ∀ i j, y (i, j) * ((D.shear Prod.swap) z (i, j) + κ (i, j)) ∈ OEv (E := E) v ↔
        ((g : Fv F v)⁻¹) ^ 2 * t (i, j) * (D.p 0 (z (i, j)) + D.p 1 (z (j, i)) +
            -(D.p 0 (TF i j) + D.p 0 (TF' i j)) / t (i, j)) ∈ v.adicCompletionIntegers F ∧
          (g : Fv F v)⁻¹ * t (i, j) * (D.p 1 (z (i, j)) + -(D.p 0 (TF j i)) / t (i, j)) ∈
            v.adicCompletionIntegers F := by
      intro i j
      rw [D.mem_iff, hy, hκ, map_mul, map_mul, map_add, map_add, D.shear_first_coordinate, D.shear_second_coordinate, hp0, hp1, hp0, hp1]
      rfl
    have hL : ∀ i j, ((locZ v z i j - TF i j) * sc (E := E) v (g : Fv F v)⁻¹ ∈ OEv (E := E) v ∧
        ((locZ v z i j - TF i j) * sc (E := E) v (g : Fv F v)⁻¹ +
          sigR (Fv F v) σ ((locZ v z j i - TF j i) * sc (E := E) v (g : Fv F v)⁻¹) -
          (TF' i j - TF i j) * sc (E := E) v (g : Fv F v)⁻¹) * sc (E := E) v (g : Fv F v)⁻¹ ∈ OEv (E := E) v) ↔
        (((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ ∈
            v.adicCompletionIntegers F ∧
          ((alp v r i * alp v r j) * D.p 1 (z (i, j)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ ∈
            v.adicCompletionIntegers F) ∧
        ((((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹ ∈
            v.adicCompletionIntegers F ∧
          (((alp v r i * alp v r j) * D.p 1 (z (i, j)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 0 (z (j, i)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' j i) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹ ∈
            v.adicCompletionIntegers F) := by
      intro i j
      rw [D.mem_iff, D.mem_iff]
      simp only [locZ, map_mul, map_sub, map_add, D.p_sc, (D.p_sig _).1, (D.p_sig _).2, hf, hf']
    constructor
    · intro hz k
      obtain ⟨i, j⟩ := k
      have ai := alp_ne_zero v r i
      have aj := alp_ne_zero v r j
      rw [hR]
      have h1 := (hL i j).1 (hz i j)
      refine ⟨?_, ?_⟩
      · convert h1.2.1 using 1
        rw [ht]
        field_simp
        ring
      · convert h1.1.2 using 1
        rw [ht]
        field_simp
        ring
    · intro hz i j
      have ai := alp_ne_zero v r i
      have aj := alp_ne_zero v r j
      rw [hL]
      have r1 := (hR i j).1 (hz (i, j))
      have r2 := (hR j i).1 (hz (j, i))
      have e1 : ((alp v r i * alp v r j) * D.p 1 (z (i, j)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ =
          (g : Fv F v)⁻¹ * t (i, j) * (D.p 1 (z (i, j)) + -(D.p 0 (TF j i)) / t (i, j)) := by
        have := ht0 (i, j)
        rw [ht] at this ⊢
        field_simp
        ring
      have e2 : (((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹ =
          ((g : Fv F v)⁻¹) ^ 2 * t (i, j) * (D.p 0 (z (i, j)) + D.p 1 (z (j, i)) +
            -(D.p 0 (TF i j) + D.p 0 (TF' i j)) / t (i, j)) := by
        have := ht0 (i, j)
        rw [ht] at this ⊢
        field_simp
        ring
      have e3 : (((alp v r i * alp v r j) * D.p 1 (z (i, j)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 0 (z (j, i)) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' j i) - D.p 0 (TF j i)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹ =
          ((g : Fv F v)⁻¹) ^ 2 * t (j, i) * (D.p 0 (z (j, i)) + D.p 1 (z (i, j)) +
            -(D.p 0 (TF j i) + D.p 0 (TF' j i)) / t (j, i)) := by
        have := ht0 (j, i)
        rw [ht] at this ⊢
        field_simp
        ring
      have e4 : ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ =
          (g : Fv F v)⁻¹ * t (j, i) * (D.p 1 (z (j, i)) + -(D.p 0 (TF i j)) / t (j, i)) := by
        have := ht0 (j, i)
        rw [ht] at this ⊢
        field_simp
        ring
      have e5 : ((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ =
          (g : Fv F v) * ((((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹) -
          ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ +
          (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ := by
        field_simp
        ring
      have c2 : (((alp v r i * alp v r j) * D.p 0 (z (i, j)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ +
            ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ -
            (D.p 0 (TF' i j) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹) * (g : Fv F v)⁻¹ ∈
            v.adicCompletionIntegers F := by rw [e2]; exact r1.1
      have c4 : ((alp v r j * alp v r i) * D.p 1 (z (j, i)) - D.p 0 (TF i j)) * (g : Fv F v)⁻¹ ∈
          v.adicCompletionIntegers F := by rw [e4]; exact r2.2
      refine ⟨⟨?_, by rw [e1]; exact r1.2⟩, c2, by rw [e3]; exact r2.1⟩
      rw [e5]
      exact add_mem (sub_mem (mul_mem hgO c2) c4) (hd i j)
  have hsh := haar_shear μ (D.shear Prod.swap) (Obox (E := E) v _) (obox_compact _) (obox_open _)
    (obox_nonempty _) (D.shear_box Prod.swap)
  have hu : ∀ k, IsUnit (y k) := fun k => by
    rw [hy]
    exact D.isUnit_pt (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg0)) (ht0 k)) (mul_ne_zero (inv_ne_zero hg0) (ht0 k))
  rw [hset, hsh, measure_preimage_add_right, BM.box_measure_mul (E := E) v _ μ y hu, hm]
  have hk : ∀ k : Fin (r + 1) × Fin (r + 1), (absV v (Algebra.norm (Fv F v) (y k)))⁻¹ =
      absV v (g : Fv F v) ^ 3 * ((absV v (alp v r k.1) * absV v (alp v r k.2)) ^ 2)⁻¹ := by
    intro k
    rw [hy, D.norm_pt, ht]
    simp only [absV_mul, absV_pow, absV_inv]
    have h1 := absV_pos v (alp_ne_zero v r k.1)
    have h2 := absV_pos v (alp_ne_zero v r k.2)
    have hG := absV_pos v hg0
    field_simp
  rw [Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ← Fintype.prod_prod_type' (f := fun i j =>
      ((absV v (alp v r i) * absV v (alp v r j)) ^ 2)⁻¹), pow_mul]
  ring
end PI.UnitaryGroupMassFormula.LocJacTyp
