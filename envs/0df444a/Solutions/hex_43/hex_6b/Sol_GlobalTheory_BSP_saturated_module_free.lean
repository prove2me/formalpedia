-- Prove2me | solution 1 for GlobalTheory.BSP.saturated_module_free
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:26:08.025503+00:00
-- url     : https://prove2.me/submissions/57bd5dbc-2096-4597-8784-277c37fbf4dc

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_6e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmodEqIffDvd
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimit
import Theorems.hex_8d.hex_39.Thm_GlobalTheory_BSP_AinfDiv_dvd_iff
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_BSP_BK_flat_ne_zero
import Theorems.hex_49.hex_08.Thm_GlobalTheory_BSP_SatMod_abstract
import Theorems.hex_0c.hex_b7.Thm_GlobalTheory_BSP_SatMod_eo_X
import Theorems.hex_01.hex_63.Thm_GlobalTheory_BSP_SatMod_eo_injective
import Theorems.hex_2b.hex_ad.Thm_GlobalTheory_BSP_SatMod_eo_red
import Theorems.hex_0b.hex_09.Thm_GlobalTheory_BSP_SatMod_exists_pow_mul
import Theorems.hex_7b.hex_71.Thm_GlobalTheory_BSP_SatMod_lim_S
import Theorems.hex_11.hex_04.Thm_GlobalTheory_BSP_SatMod_mem_range_eo
import Theorems.hex_cc.hex_6e.Thm_GlobalTheory_BSP_SatMod_sep_A
import Theorems.hex_fe.hex_27.Thm_GlobalTheory_BSP_oe_mod_l
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
namespace GlobalTheory.BSP.SatMod
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
end GlobalTheory.BSP.SatMod
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory.BSP.SatMod
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (mem : (Fin d → Ainf l) → Prop), mem 0 → (∀ y z, mem y → mem z → mem (y + z)) → (∀ (c : bk.S) y, mem y → mem (fun a => bk.ev c * y a)) → (∀ y, mem (fun a => (l : Ainf l) * y a) → mem y) → (∀ y : ℕ → Fin d → Ainf l, (∀ n, mem (y n)) → (∀ n a, (l : Ainf l) ^ n ∣ y (n + 1) a - y n a) → ∀ z : Fin d → Ainf l, (∀ n a, (l : Ainf l) ^ n ∣ z a - y n a) → mem z) → ∀ (Y1 : Matrix (Fin d) (Fin d) (Ainf l)) (Y' : Matrix (Fin d) (Fin d) (WCb l)), (Y1.map (inclW l)).det ≠ 0 → IsUnit Y' → (∀ c : Fin d → bk.S, mem (Y1 *ᵥ fun a => bk.ev (c a))) → (∀ y, mem y → ∃ w : Fin d → WCb l, (∀ i, w i ∈ bk.OE) ∧ (fun a => inclW l (y a)) = Y' *ᵥ w) → ∃ Y : Matrix (Fin d) (Fin d) (Ainf l), IsUnit (Y.map (inclW l)) ∧ ∀ y, mem y ↔ ∃ c : Fin d → bk.S, y = Y *ᵥ fun a => bk.ev (c a) := by
  intro l _ K bk d mem h0 hadd hsm hsat _ Y1 Y' hY1 hY' hm1 hOE
  classical
  let al := algebraMap (OCb l) (Cb l)
  have hal : Function.Injective al := IsFractionRing.injective _ _
  let cW := WittVector.constantCoeff (p := l) (R := Cb l)
  let cA := WittVector.constantCoeff (p := l) (R := OCb l)
  have hcc : ∀ x, cW (inclW l x) = al (cA x) := fun x => by
    simp [cW, cA, al, inclW, WittVector.constantCoeff_apply, WittVector.map_coeff]
  obtain ⟨U, rfl⟩ := hY'
  let Q : Matrix (Fin d) (Fin d) (Cb l) := (↑U⁻¹ : Matrix (Fin d) (Fin d) (WCb l)).map cW
  have hQ : Q.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 ((U⁻¹).isUnit.map cW.mapMatrix)).ne_zero
  choose c o ho using fun p : Fin d × Fin d => exists_pow_mul bk (Q p.1 p.2)
  let N := Finset.univ.sup c
  have hf : al bk.flat ≠ 0 := (map_ne_zero_iff _ hal).2 bk.flat_ne_zero
  have hP : ∀ i j, ∃ o', al bk.flat ^ N * Q i j = al o' := fun i j => by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := c) (Finset.mem_univ (i, j)))
    refine ⟨bk.flat ^ e * o (i, j), ?_⟩
    rw [map_mul, map_pow, ← ho (i, j), show N = c (i, j) + e from he]
    ring
  choose o' ho' using hP
  obtain ⟨Y, hY, hYm⟩ := abstract l bk.ev (red bk) (red_surj bk) (al.comp cA) (al.comp (eo bk))
    (hal.comp (eo_injective bk)) (fun s => by rw [RingHom.comp_apply, RingHom.comp_apply, eo_red]; rfl)
    (fun x hx => (AinfDiv.dvd_iff x).2 (hal (by rw [map_zero]; exact hx))) mem h0 hadd hsm hsat sep_A (lim_S bk)
    Y1 (fun h => hY1 (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero])) hm1
    (al bk.flat ^ N • Q) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hf)) hQ)
    (fun y hy => by
      obtain ⟨w, hw, hyw⟩ := hOE y hy
      have e1 : (↑U⁻¹ : Matrix (Fin d) (Fin d) (WCb l)) *ᵥ (fun a => inclW l (y a)) = w := by
        rw [hyw, mulVec_mulVec, Units.inv_mul, one_mulVec]
      have : ∀ i, ∃ r, ((al bk.flat ^ N • Q) *ᵥ fun a => (al.comp cA) (y a)) i = al (eo bk r) := fun i => by
        have e2 : (Q *ᵥ fun a => (al.comp cA) (y a)) i = cW (w i) := by
          rw [← e1]
          simp [mulVec, dotProduct, Q, hcc]
        have e3 : ((al bk.flat ^ N • Q) *ᵥ fun a => (al.comp cA) (y a)) i = al (∑ a, o' i a * cA (y a)) := by
          simp [mulVec, dotProduct, ho']
        obtain ⟨m, s, hs⟩ := ((GlobalTheory.BSP.oe_mod_l l K bk).1 (cW (w i))).1 ⟨w i, hw i, rfl⟩
        have e4 : bk.flat ^ m * (∑ a, o' i a * cA (y a)) = eo bk (X ^ N * red bk s) := by
          apply hal
          rw [map_mul, ← e3, smul_mulVec, Pi.smul_apply, e2, map_mul, map_pow, map_pow, eo_X, eo_red, map_mul,
            map_pow, smul_eq_mul, mul_left_comm, hs]
          rfl
        obtain ⟨r, hr⟩ := mem_range_eo bk m _ _ e4
        exact ⟨r, by rw [e3, hr]⟩
      choose r hr using this
      exact ⟨r, funext hr⟩)
  refine ⟨Y, ?_, hYm⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change cW _ ≠ 0
  rw [RingHom.map_det]
  have e : cW.mapMatrix (Y.map (inclW l)) = Y.map (al.comp cA) := Matrix.ext fun i j => hcc _
  rw [e]
  exact hY
