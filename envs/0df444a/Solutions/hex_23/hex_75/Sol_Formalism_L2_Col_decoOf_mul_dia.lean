-- Prove2me | solution 1 for Formalism.L2.Col.decoOf_mul_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:28.690578+00:00
-- url     : https://prove2.me/submissions/ff94c5d0-afb6-4e85-b312-5eff3ae056b8

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_0c.hex_b7.Thm_Formalism_L2_Col_vdil_decoRaw_mul
import Theorems.hex_b1.hex_aa.Thm_Formalism_L2_Col_vdil_eq_put
import Theorems.hex_9b.hex_5f.Thm_Formalism_L2_Col_vdil_int
import Theorems.hex_18.hex_4e.Thm_Formalism_L2_Col_vdil_row
import Theorems.hex_2d.hex_71.Thm_Formalism_L2_Col_vdil_put
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f2.hex_a6.Thm_Formalism_L2_Col_rll_fLoc_eq_zero
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_Col_rll_put_red
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) {π : 𝓞 E} (h : BasePi ST π)
  (v : HeightOneSpectrum (𝓞 F))
include h
namespace Formalism.L2.Col
theorem _root_.solution (P : ST) (hov : IsOver v P.1) (hG : v ∉ plUnder F SG) (k : ℤ) (c : DiaG E ST)
    (hcP : ((c P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = (k : 𝓞 E ⧸ P.1.asIdeal)) (hcne : ∀ P' : ST, P' ≠ P → c P' = 1)
    (x δ : UAd hc n)
    (h1 : ∀ v', v' ≠ v → bc (prV (E := E) v') (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hL : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hD : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (baseDualV hc n ST v))
    (hf : ∀ z : baseDualV hc n ST v, k • fLoc hc n ST v
      ⟨(bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1 *ᵥ z.1, (hD z.1).1 z.2⟩ = fLoc hc n ST v z) :
    decoOf ST SG ((x * δ : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
      (decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).dia c := by
  set g := bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hg
  have hLi : g⁻¹ ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)) := Subgroup.inv_mem _ hL
  have hDi : g⁻¹ ∈ stabGL (baseDualV hc n ST v) := Subgroup.inv_mem _ hD
  have hi := vdil_int n v h (g := g) (by rw [← rll_baseLb_eq n h]; exact fun z hz => (hL z).1 hz)
    (by rw [← rll_dualV_eq hc n v h]; exact fun z hz => (hD z).1 hz)
  have hi' := vdil_int n v h (g := g⁻¹) (by rw [← rll_baseLb_eq n h]; exact fun z hz => (hLi z).1 hz)
    (by rw [← rll_dualV_eq hc n v h]; exact fun z hz => (hDi z).1 hz)
  have hrow := vdil_row n v h (g := g⁻¹) hi' k (by
    rw [← rll_dualV_eq hc n v h, ← rll_baseKer_eq n h]
    intro z hz
    have h2 := hf ⟨(g⁻¹).1 *ᵥ z, (hDi z).1 hz⟩
    have e : (⟨g.1 *ᵥ ((g⁻¹).1 *ᵥ z), (hD _).1 ((hDi z).1 hz)⟩ : baseDualV hc n ST v) = ⟨z, hz⟩ := by
      apply Subtype.ext
      show g.1 *ᵥ ((g⁻¹).1 *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [e, ← map_zsmul, eq_comm, ← sub_eq_zero, ← map_sub, rll_fLoc_eq_zero] at h2
    exact h2)
  obtain ⟨hS, hred⟩ := vdil_put n v h (g := g⁻¹) hi' (by rw [inv_inv]; exact hi) k hrow
  have hδ : (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ = rll_put n v g⁻¹ := by
    have := vdil_eq_put v (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ (fun v' hv' => by rw [map_inv, h1 v' hv', inv_one])
    rwa [map_inv] at this
  have key := vdil_decoRaw_mul ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) hS c
    (by
      intro P' j
      by_cases hP' : IsOver v P'.1
      · have e : P' = P := Subtype.ext (h.over_unique hc P.2 hov P'.1 P'.2 hP')
        subst e
        rw [hred P'.1 P'.2 hP' j, hcP]
      · rw [rll_put_red n v _ hS P'.1 hP', hcne P' (fun e => hP' (e ▸ hov))]
        show (1 : Matrix (Fin n) (Fin n) (kP P'.1)) (lastIdx n) j = _
        rw [Matrix.one_apply]
        by_cases hj : j = lastIdx n
        · rw [if_pos hj.symm, if_pos hj]; rfl
        · rw [if_neg (Ne.symm hj), if_neg hj])
    (fun w => rll_put_red n v _ hS w.1 (fun hw => hG ⟨w.1, w.2, hw⟩))
  rw [← hδ, inv_inv] at key
  apply Subtype.ext
  rw [rlc_decoOf_val hc n ST SG (x * δ).2]
  show _ = (decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1.dia c
  rw [rlc_decoOf_val hc n ST SG x.2]
  exact key
end Formalism.L2.Col
