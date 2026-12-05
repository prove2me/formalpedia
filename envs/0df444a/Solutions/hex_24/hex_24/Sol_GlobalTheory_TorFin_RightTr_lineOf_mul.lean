-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.lineOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:29:11.200757+00:00
-- url     : https://prove2.me/submissions/e32aa73f-1618-4a07-b11c-e0c1a382ca7b

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
import Theorems.hex_36.hex_13.Thm_GlobalTheory_TorFin_RightTr_isSkew_inv_conj
import Theorems.hex_18.hex_c8.Thm_GlobalTheory_TorFin_RightTr_isSkew_smul
import Theorems.hex_bf.hex_99.Thm_GlobalTheory_TorFin_RightTr_isUni_exp
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_TorFin_RightTr_isUnit_det_of_isUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
theorem solution (hJ : IsUnit J.det) (hs : IsMulOn J s) {u : Matrix (Fin n) (Fin n) ℂ} {b : G} (hu : IsUni J u)
    (hb : ∀ v, IsUni J v → b * s v = s v * b) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (t : ℝ) :
    lineOf s Z t * (s u * b) = (s u * b) * lineOf s (u⁻¹ * Z * u) t := by
  have hd := isUnit_det_of_isUni hJ hu
  have h1 := isUni_exp hJ (isSkew_smul hZ t)
  have h2 := isUni_exp hJ (isSkew_smul (isSkew_inv_conj hJ hu hZ) t)
  have e : t • (u⁻¹ * Z * u) = u⁻¹ * (t • Z) * u := by rw [mul_smul_comm, smul_mul_assoc]
  unfold lineOf
  rw [mul_assoc (s u), hb _ h2, ← mul_assoc, ← mul_assoc, ← hs _ _ h1 hu, ← hs _ _ hu h2, e,
    Matrix.exp_conj' _ _ ((isUnit_iff_isUnit_det u).2 hd), mul_assoc u⁻¹, mul_nonsing_inv_cancel_left _ _ hd]
