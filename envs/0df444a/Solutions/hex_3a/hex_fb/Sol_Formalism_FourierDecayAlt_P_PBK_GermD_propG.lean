-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBK.GermD.propG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:50.018156+00:00
-- url     : https://prove2.me/submissions/abd83797-572c-4c61-95e5-950452388943

import Definitions.hex_55.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLpBzOfSup
import Definitions.hex_bf.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralInnerGermMoving
import Definitions.hex_ea.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoRatioPow
import Theorems.hex_18.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_bz
import Theorems.hex_14.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_abar
import Theorems.hex_ff.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_mainD
import Theorems.hex_e1.hex_b8.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_tendsto_cross
import Theorems.hex_47.hex_93.Thm_Formalism_FourierDecayAlt_P_PBK_blockPSD_gramL
import Theorems.hex_8b.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBK_cvec_sub
import Theorems.hex_12.hex_22.Thm_Formalism_FourierDecayAlt_P_PBK_eventually_ne_zero_add
import Theorems.hex_63.hex_56.Thm_Formalism_FourierDecayAlt_P_PBK_integrable_inner_of_memLp
import Theorems.hex_a1.hex_67.Thm_Formalism_FourierDecayAlt_P_PBK_integral_norm_cvec_sq
import Theorems.hex_31.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_abar
import Theorems.hex_9d.hex_08.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_cvec
import Theorems.hex_e1.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_mainD
import Theorems.hex_a3.hex_25.Thm_Formalism_FourierDecayAlt_P_PBK_norm_mainD_le
import Theorems.hex_95.hex_e1.Thm_Formalism_FourierDecayAlt_P_PBK_pairD_of_cvec
import Theorems.hex_01.hex_00.Thm_Formalism_FourierDecayAlt_P_PBK_tendsto_pairD
import Theorems.hex_44.hex_59.Thm_Formalism_FourierDecayAlt_P_PBK_tendsto_rhoR
import Theorems.hex_a9.hex_96.Thm_Formalism_FourierDecayAlt_P_PBK_tendsto_shift
import Theorems.hex_e7.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBK_tendsto_shift_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {s : ℕ} {β ε : ℂ} {Y : Finset ι} {ut : ι → ℂ → ℂ → H} {bt : ι → ℂ → H} {SS : ℝ}
namespace Formalism.FourierDecayAlt.P.PBK
namespace GermD
theorem _root_.solution (hG : GermD s β ε Y ut bt SS) :
    (∀ h ∈ Y, MemLp (bz s (bt h)) 2 volume ∧ ∫ z, ‖bz s (bt h) z‖ ^ 2 ≤ SS) ∧
    (∀ Xs : Finset ℂ, (∀ x ∈ Xs, x ≠ 0) →
      KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (gramL volume (Uc s ut) (Uc s ut)) (gramL volume (Uc s ut) (Ac s β ε bt))
        (gramL volume (Ac s β ε bt) (Ac s β ε bt))) ∧
    (∃ B' : ℝ, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h, x)‖ ≤ B') ∧
    ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
      Tendsto (fun x => gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h', x + σ)) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) ∧
      Tendsto (fun x => gramL volume (Uc s ut) (Ac s β ε bt) (h, x) (h', x + σ)) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) ∧
      Tendsto (fun x => conj (gramL volume (Uc s ut) (Ac s β ε bt) (h', x + σ) (h, x))) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) := by
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hG.hs
  have memUc : ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → MemLp (Uc s ut (h, x)) 2 volume := fun h hh x hx =>
    (memLp_cvec s (ut h) x hx).1 (hG.memU h hh x hx)
  have memAc : ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → MemLp (Ac s β ε bt (h, x)) 2 volume := fun h hh x hx =>
    (memLp_cvec s (fun x D => mainD s β ε (bt h) x D) x hx).1 (hG.memLp_mainD hh x)
  refine ⟨fun h hh => hG.memLp_bz hh, fun Xs hXs => blockPSD_gramL volume Y _ _ memUc memAc Xs hXs, ?_, ?_⟩
  ·
    refine ⟨s * SS, fun h hh x hx => ?_⟩
    obtain ⟨hab, habS⟩ := hG.memLp_abar hh
    have hmD := hG.memLp_mainD hh x
    have i1 : Integrable (fun D => ‖mainD s β ε (bt h) x D‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hmD.1).1 hmD
    have i2 : Integrable (fun D => abar s ε (bt h) D ^ 2) := (memLp_two_iff_integrable_sq hab.1).1 hab
    calc ‖gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h, x)‖
        ≤ ∫ c, ‖⟪Ac s β ε bt (h, x) c, Ac s β ε bt (h, x) c⟫_ℂ‖ := norm_integral_le_integral_norm _
      _ = ∫ c, ‖Ac s β ε bt (h, x) c‖ ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun c => ?_)
          simp only
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
          exact abs_of_nonneg (sq_nonneg _)
      _ = ∫ D, ‖mainD s β ε (bt h) x D‖ ^ 2 := integral_norm_cvec_sq s _ x hx
      _ ≤ ∫ D, abar s ε (bt h) D ^ 2 := by
          refine integral_mono i1 i2 fun D => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_mainD_le s β ε (bt h) x D) 2
      _ ≤ s * SS := habS
  · intro h hh h' hh' σ

    have hAA : Tendsto (fun x => gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h', x + σ)) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) := by
      have hρ0 : ∀ᶠ x in cocompact ℂ, rhoR s σ x ≠ 0 :=
        (tendsto_rhoR s σ).eventually_ne one_ne_zero
      have hT := tendsto_pairD hG.hs hG.hβ hG.hε (hG.memLp_bz hh).1 (hG.memLp_bz hh').1 (l := cocompact ℂ)
        id (fun x => x + σ) (rhoR s σ) σ hρ0 (tendsto_rhoR s σ) (tendsto_shift s hs1 σ)
        (fun ζ _ hζ => tendsto_shift_ne s hs1 σ ζ hζ)
      refine hT.congr' ?_
      filter_upwards [eventually_ne_zero_add σ] with x hx
      exact (pairD_of_cvec hG.hs β ε (bt h) (bt h') σ x hx.1 hx.2).symm
    refine ⟨hAA, ?_, ?_⟩
    · have hR := hG.tendsto_cross hh hh' 0 σ
      simp only [add_zero] at hR
      have hsum := hAA.add hR
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ne_zero_add σ] with x hx
      have iA := integrable_inner_of_memLp (memAc h hh x hx.1) (memAc h' hh' _ hx.2)
      have iR : Integrable (fun c => ⟪cvec s (fun x D => ut h x D - mainD s β ε (bt h) x D) x c,
          cvec s (fun x D => mainD s β ε (bt h') x D) (x + σ) c⟫_ℂ) := by
        refine integrable_inner_of_memLp ?_ (memAc h' hh' _ hx.2)
        exact (memLp_cvec s _ x hx.1).1 ((hG.memU h hh x hx.1).sub (hG.memLp_mainD hh x))
      simp only [gramL]
      rw [← integral_add iA iR]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [Uc, Ac]
      rw [← cvec_sub, inner_sub_left]
      ring
    · have hR := hG.tendsto_cross hh' hh σ 0
      simp only [add_zero] at hR
      have hRc := ((Complex.continuous_conj.tendsto 0).comp hR)
      simp only [map_zero] at hRc
      have hsum := hAA.add hRc
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ne_zero_add σ] with x hx
      have iA := integrable_inner_of_memLp (memAc h hh x hx.1) (memAc h' hh' _ hx.2)
      have iR : Integrable (fun c => ⟪cvec s (fun x D => mainD s β ε (bt h) x D) x c,
          cvec s (fun x D => ut h' x D - mainD s β ε (bt h') x D) (x + σ) c⟫_ℂ) := by
        refine integrable_inner_of_memLp (memAc h hh x hx.1) ?_
        exact (memLp_cvec s _ _ hx.2).1 ((hG.memU h' hh' _ hx.2).sub (hG.memLp_mainD hh' _))
      simp only [gramL, Function.comp_apply]
      rw [← integral_conj, ← integral_conj]
      simp only [inner_conj_symm]
      rw [← integral_add iA iR]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      simp only [Uc, Ac]
      rw [← cvec_sub, inner_sub_right]
      ring
end GermD
end Formalism.FourierDecayAlt.P.PBK
