-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.basicLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:29.503589+00:00
-- url     : https://prove2.me/submissions/518ab007-b11c-429a-a8cf-2f71c3ac1035

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_c4.hex_13.Thm_Formalism_FourierDecayAlt_TL_bFromCap
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_FourierDecayAlt_TL_Eff_smul
import Theorems.hex_1b.hex_5f.Thm_Formalism_FourierDecayAlt_TL_aFromB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution : BasicLift := by
  intro A _ _ _ _ r n L st Lf hA hS hn Y hY hm1 h0 hp1
  have hpow : ∀ {a : A} {κ : ℕ}, Lf 0 κ a → ∀ s : ℕ, Lf 0 (κ * s) (a ^ s) := by
    intro a κ ha s
    induction s with
    | zero => simpa using hS.one
    | succ s ih =>
      rw [pow_succ]
      exact hS.mono le_rfl (by simp [Nat.mul_succ]) (hS.mul ih ha)
  have hsum : ∀ {κ : ℕ} (f : Fin (r + 2) → A) (c : Fin (r + 2) → ℂ), (∀ s, Lf n κ (f s)) →
      Lf n κ (∑ s, c s • f s) := by
    intro κ f c hf
    refine Finset.sum_induction _ (fun x => Lf n κ x) (fun a b ha hb => hS.add ha hb) (hS.zero n κ) ?_
    intro s _
    exact hS.smul (c s) (hf s)
  obtain ⟨hD, hDb, hDr, hDrb, hDi, hDbi, hgI⟩ := hS.fns
  have hN : r + 1 ≤ (r + 1) * n := Nat.le_mul_of_pos_right _ (by omega)
  have hterm : ∀ {u v : A} (hu : Lf 0 0 u) (hv : Lf 0 (r + 1) v) (Z : ℂ), star Z = Z →
      ∀ s : Fin (r + 2), Lf n (3 * (r + 1) * n) (u ^ (s : ℕ) * cst L st Z * v ^ (s : ℕ)) := by
    intro u v hu hv Z hZ s
    have h1 := hS.mul (hS.mul (hpow hu (s : ℕ)) (hS.cap Z hZ)) (hpow hv (s : ℕ))
    have hs : (s : ℕ) ≤ r + 1 := Nat.lt_succ_iff.1 s.isLt
    have hb : (r + 1) * (s : ℕ) ≤ (r + 1) * n := Nat.mul_le_mul_left _ (by omega)
    refine hS.mono (by simp) ?_ h1
    simp only [zero_mul, add_zero, zero_add, Nat.mul_zero]
    nlinarith
  have hB : ∀ Z : ℂ, star Z = Z → Z ∈ st.inv → (Z - 1 ∈ st.inv ∨ Z + 1 ∈ st.inv) →
      Lf n (3 * (r + 1) * n) (bP L st Z) ∧ Lf n (3 * (r + 1) * n) (bM L st Z) := by
    intro Z hZ hZi hZo
    obtain ⟨e1, e2⟩ := bFromCap A r L st hA Z hZ hZi hZo
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact hS.smul _ (hsum _ _ fun s => hterm hDbi hDb Z hZ s)
    · rw [e2]
      have h3 := hS.smul (-1 : ℂ) (hsum _ (fun s => ((F7.lagCo (fun j : Fin (r + 2) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ))
        fun s => hterm hDi hD Z hZ s)
      rwa [neg_one_smul] at h3
  obtain ⟨hbP, hbM⟩ := hB Y hY h0 (Or.inl hm1)
  have hstar1 : star (Y - 1) = Y - 1 := by rw [star_sub, hY, star_one]
  have hstar2 : star (Y + 1) = Y + 1 := by rw [star_add, hY, star_one]
  obtain ⟨hbP', -⟩ := hB (Y - 1) hstar1 hm1 (Or.inr (by simpa using h0))
  obtain ⟨-, hbM'⟩ := hB (Y + 1) hstar2 hp1 (Or.inl (by simpa using h0))
  obtain ⟨ha1, -⟩ := aFromB A r L st hA (Y - 1) hstar1 hm1
  obtain ⟨-, ha2⟩ := aFromB A r L st hA (Y + 1) hstar2 hp1
  rw [sub_add_cancel] at ha1
  rw [add_sub_cancel_right] at ha2
  have hx1 := hS.xi (Y - 1) hm1 hstar1
  have hx2 := hS.xi (Y + 1) hp1 hstar2
  refine ⟨hbP, hbM, ?_, ?_⟩
  · rw [ha1]
    have t1 := hS.mul hbP' hDr
    have t2 := hS.mul (hS.mul (hS.mul hDr hDi) hbP') hD
    have t3 : Lf n (3 * (r + 1) * n + (r + 1) + (2 * r + 2) * n + r)
        (bP L st (Y - 1) * L.Dr - L.Dr * L.Di * bP L st (Y - 1) * L.D) := by
      rw [sub_eq_add_neg]
      have t2' := hS.smul (-1 : ℂ) t2
      rw [neg_one_smul] at t2'
      refine hS.add (hS.mono (by simp) (by omega) t1) (hS.mono (by simp) ?_ t2')
      simp only [zero_add, add_zero, Nat.mul_zero]
      omega
    have t4 := hS.mul (hS.mul (hS.mul hDb hgI) hx1) t3
    refine hS.mono (by simp) ?_ t4
    simp only [zero_add, add_zero, Nat.mul_zero]
    nlinarith
  · rw [ha2]
    have t1 := hS.mul hbM' hDrb
    have t2 := hS.mul (hS.mul (hS.mul hDrb hDbi) hbM') hDb
    have t3 : Lf n (3 * (r + 1) * n + (r + 1) + (2 * r + 2) * n + r)
        (bM L st (Y + 1) * L.Drb - L.Drb * L.Dbi * bM L st (Y + 1) * L.Db) := by
      rw [sub_eq_add_neg]
      have t2' := hS.smul (-1 : ℂ) t2
      rw [neg_one_smul] at t2'
      refine hS.add (hS.mono (by simp) (by omega) t1) (hS.mono (by simp) ?_ t2')
      simp only [zero_add, add_zero, Nat.mul_zero]
      omega
    have t4 := hS.mul (hS.mul (hS.mul hD hgI) hx2) t3
    have t5 := hS.smul (-1 : ℂ) t4
    rw [neg_one_smul] at t5
    refine hS.mono (by simp) ?_ t5
    simp only [zero_add, add_zero, Nat.mul_zero]
    nlinarith
end Formalism.FourierDecayAlt.TL
