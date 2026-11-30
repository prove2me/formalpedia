-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.heatKernel_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:35.030755+00:00
-- url     : https://prove2.me/submissions/721a2089-5bb2-4149-ab03-d8a74ff11cb9

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Theorems.hex_e0.hex_5a.Thm_GlobalTheory_TorsionForm_Gauge_phi_slice_contDiff
import Theorems.hex_eb.hex_f0.Thm_GlobalTheory_TorsionForm_Gauge_curv_const_smul
import Theorems.hex_9b.hex_58.Thm_GlobalTheory_TorsionForm_Gauge_curv_gauge
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    {M : Submodule ℤ (Fl g)} {j j' : Fl g → Pt E g → ℂ} {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ}
    (hd : IsDatum B τ M j h) (hd' : IsDatum B τ M j' h') (hiso : IsBundleIso B τ M j j' φ)
    (hisom : IsIsometry B h h' φ) (β : Fin n → E) {b : E} (hb : b ∈ B) {u : ℝ}
    {D : Set (Fl g)}
    {K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g)}
    (hK : IsHeatKernel τ M j h β b u D K) :
    IsHeatKernel τ M j' h' β b u D (fun t z z' => (φ (b, z) * (φ (b, z'))⁻¹) • K t z z') := by
  obtain ⟨hτ, -, hj, hh⟩ := hd
  obtain ⟨-, -, hj', hh'⟩ := hd'
  have hB : IsOpen B := hτ.1
  have hc : ∀ y, ((b, y) : Pt E g) ∈ cov B g := fun y => ⟨hb, trivial⟩
  have hφ0 : ∀ y, φ (b, y) ≠ 0 := fun y => hiso.2.1 _ (hc y)
  have hφs : ContDiff ℝ ∞ (fun y => φ (b, y)) := phi_slice_contDiff hB hb hiso.1
  have hφi : ContDiff ℝ ∞ (fun y => (φ (b, y))⁻¹) := hφs.inv hφ0
  have hφl : ∀ l ∈ M, ∀ y, φ (b, y + per (τ b) l) * j l (b, y) = j' l (b, y) * φ (b, y) :=
    fun l hl y => hiso.2.2 l hl _ (hc y)
  obtain ⟨hK1, hK2, hK3, hK4⟩ := hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) =>
        φ (b, a.2.1) * (φ (b, a.2.2))⁻¹) :=
      (hφs.comp (contDiff_fst.comp contDiff_snd)).mul (hφi.comp (contDiff_snd.comp contDiff_snd))
    exact h1.contDiffOn.smul hK1
  · intro t ht l hl z z'
    obtain ⟨e1, e2⟩ := hK2 t ht l hl z z'
    have hj'0 : j' l (b, z') ≠ 0 := (hj'.1 l hl).2 _ (hc z')
    have hA : φ (b, z' + per (τ b) l) ≠ 0 := hφ0 _
    have k1 := hφl l hl z
    have k2 := hφl l hl z'
    constructor
    · simp only [e1, smul_smul]
      congr 1
      linear_combination (φ (b, z'))⁻¹ * k1
    · show j' l (b, z') • ((φ (b, z) * (φ (b, z' + per (τ b) l))⁻¹) • K t z (z' + per (τ b) l)) =
        (φ (b, z) * (φ (b, z'))⁻¹) • K t z z'
      rw [← e2]
      simp only [smul_smul]
      congr 1
      have hinv : (φ (b, z' + per (τ b) l))⁻¹ = j l (b, z') * (j' l (b, z') * φ (b, z'))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hj'0 (hφ0 z')), ← k2, inv_mul_cancel_left₀ hA]
      rw [hinv]
      field_simp
  · intro t ht z z' w
    have hKt : ContDiff ℝ ∞ (fun y => K t y z' w) := by
      have : ContDiffOn ℝ ∞ (fun y : Fin g → ℂ => K t y z') univ :=
        hK1.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
          (fun y _ => ⟨ht, trivial⟩)
      exact ((ContinuousLinearMap.apply ℂ (Ext (n + n + g)) w).restrictScalars ℝ).contDiff.comp
        (contDiffOn_univ.1 this)
    have hkey := curv_gauge hτ hh.1 hh.2.1 hh'.1 hh'.2.1 hiso.1 hiso.2.1 hisom β u hb
      (f := fun y => (φ (b, z'))⁻¹ • K t y z' w) (hKt.const_smul _) z
    have hlin := curv_const_smul hτ hh.1 hh.2.1 β u hb hKt (φ (b, z'))⁻¹ z
    have hd3 := (hK3 t ht z z' w).const_smul (φ (b, z) * (φ (b, z'))⁻¹)
    simp only [ContinuousLinearMap.smul_apply]
    rw [show (fun y => (φ (b, y) * (φ (b, z'))⁻¹) • K t y z' w) =
        fun y => φ (b, y) • ((φ (b, z'))⁻¹ • K t y z' w) from funext fun y => (smul_smul _ _ _).symm,
      hkey, hlin]
    have e4 : -(φ (b, z) • (φ (b, z'))⁻¹ • curv τ h β b u (fun y => K t y z' w) z) =
        (φ (b, z) * (φ (b, z'))⁻¹) • -curv τ h β b u (fun y => K t y z' w) z := by
      rw [smul_neg, smul_smul]
    rw [e4]
    exact hd3
  · intro f hf
    set f₀ : (Fin g → ℂ) → Ext (n + n + g) := fun y => (φ (b, y))⁻¹ • f y with hf₀def
    have hf₀ : IsSec τ M j b f₀ := by
      refine ⟨hφi.smul hf.1, fun l hl z => ?_⟩
      simp only [hf₀def, hf.2 l hl z, smul_smul]
      congr 1
      have hA : φ (b, z + per (τ b) l) ≠ 0 := hφ0 _
      rw [inv_mul_eq_iff_eq_mul₀ hA, ← mul_assoc, hφl l hl z, mul_assoc, mul_inv_cancel₀ (hφ0 z),
        mul_one]
    have hT := hK4 f₀ hf₀
    have e : (fun t z => ∫ x in D, ((φ (b, z) * (φ (b, per (τ b) x))⁻¹) • K t z (per (τ b) x))
        (f (per (τ b) x))) = fun t z => φ (b, z) • ∫ x in D, K t z (per (τ b) x) (f₀ (per (τ b) x)) := by
      funext t z
      rw [← integral_smul]
      congr 1
      funext x
      simp [hf₀def, smul_smul, map_smul]
    have ef : f = fun z => φ (b, z) • f₀ z := by
      funext z; simp [hf₀def, smul_smul, mul_inv_cancel₀ (hφ0 z)]
    show TendstoLocallyUniformly (fun t z => ∫ x in D, ((φ (b, z) * (φ (b, per (τ b) x))⁻¹) •
      K t z (per (τ b) x)) (f (per (τ b) x))) f (𝓝[>] 0)
    rw [e]
    conv => enter [2]; rw [ef]
    have hc0 : TendstoLocallyUniformly (fun (_ : ℝ) (z : Fin g → ℂ) => φ (b, z))
        (fun z => φ (b, z)) (𝓝[>] 0) :=
      fun s hs x => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hs⟩
    exact hc0.smul₀ hT hφs.continuous hf₀.1.continuous
end GlobalTheory.TorsionForm.Gauge
