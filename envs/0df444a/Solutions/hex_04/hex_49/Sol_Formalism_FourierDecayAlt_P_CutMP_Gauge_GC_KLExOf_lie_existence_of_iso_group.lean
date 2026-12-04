-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf.lie_existence_of_iso_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:45:26.879653+00:00
-- url     : https://prove2.me/submissions/40fce702-cd43-4df9-a5f5-eb4223d2f974

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
import Theorems.hex_4c.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExOf_side
import Theorems.hex_9c.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExOf_labels
import Theorems.hex_c3.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_geom_fr
import Theorems.hex_71.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_cap_resE
import Theorems.hex_9d.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_glRel_resE
import Theorems.hex_d1.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_irr_resE
import Theorems.hex_b1.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_projI_comm
import Theorems.hex_5a.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_projI_self
import Theorems.hex_f8.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_qdet_int
import Theorems.hex_6c.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_resE_apply
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_92.hex_b5.Thm_Formalism_FourierDecayAlt_P_capelli_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf
noncomputable section
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExA
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf
theorem _root_.solution : KLExistsOf := by
  intro hIso hLG Wp Wq _ _ _ _ _ _ P
  obtain ⟨k, r, T, T', u, u'⟩ := P
  intro z z' π π' hPl hk
  have hk' : 2 ≤ k := hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  intro g hg hGG Fr hFr ρ
  obtain ⟨hOK, hz, hz', hTz, hTz', hπ, hπ'⟩ := id hPl
  have hT : 0 < Tz (n + 1) r z := by
    have h2 : Tz (n + 1) r z = T := hTz
    rw [h2]; exact hOK.T_pos
  have hT' : 0 < Tz (n + 1) r z' := by
    have h2 : Tz (n + 1) r z' = T' := hTz'
    rw [h2]; exact hOK.T'_pos
  obtain ⟨-, hrep, hcont, -, -, -⟩ := id hπ
  obtain ⟨-, hrep', hcont', -, -, -⟩ := id hπ'
  obtain ⟨e', f, -, -, -, -, -, -, -, -, ⟨he'W, he'z, he'e⟩, ⟨hfW, hfz, hff⟩, hFr1, hFr2⟩ :=
    KLAM.geom_fr hz hz' hT hT' hg hGG hFr

  have hIcc : ∀ j : Fin (n + 1), (j : ℕ) + 1 ∈ Finset.Icc 1 (n + 1) := fun j =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  choose L hL using fun j : Fin (n + 1) => hOK.int_u ((j : ℕ) + 1) (hIcc j)
  choose L' hL' using fun j : Fin (n + 1) => hOK.int_u' ((j : ℕ) + 1) (hIcc j)
  have hL2 : ∀ j : Fin (n + 1), u ((j : ℕ) + 1) - u 1 = (L j : ℝ) := hL
  have hL2' : ∀ j : Fin (n + 1), u' ((j : ℕ) + 1) - u 1 = (L' j : ℝ) := hL'
  have hgap : ∀ j : Fin n, max (u ((j : ℕ) + 1 + 1)) (u' ((j : ℕ) + 1 + 1)) + 1 / 2 ≤
      min (u ((j : ℕ) + 1)) (u' ((j : ℕ) + 1)) - 1 / 2 := fun j =>
    hOK.gap ((j : ℕ) + 1) (Finset.mem_Icc.2 ⟨by omega, by show (j : ℕ) + 1 ≤ n + 1 - 1; omega⟩)
  have hanti : StrictAnti L := Fin.strictAnti_iff_succ_lt.2 fun j => by
    have h1 := hL2 j.castSucc
    have h2 := hL2 j.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    have h3 := hgap j
    have h5 := le_max_left (u ((j : ℕ) + 1 + 1)) (u' ((j : ℕ) + 1 + 1))
    have h6 := min_le_left (u ((j : ℕ) + 1)) (u' ((j : ℕ) + 1))
    have : (L j.succ : ℝ) < (L j.castSucc : ℝ) := by linarith
    exact_mod_cast this
  have hanti' : StrictAnti L' := Fin.strictAnti_iff_succ_lt.2 fun j => by
    have h1 := hL2' j.castSucc
    have h2 := hL2' j.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    have h3 := hgap j
    have h5 := le_max_right (u ((j : ℕ) + 1 + 1)) (u' ((j : ℕ) + 1 + 1))
    have h6 := min_le_right (u ((j : ℕ) + 1)) (u' ((j : ℕ) + 1))
    have : (L' j.succ : ℝ) < (L' j.castSucc : ℝ) := by linarith
    exact_mod_cast this
  set β : ℂ := (u 1 : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 with hβ
  have hrel : ∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L j : ℂ) := fun j => by
    have h : (u ((j : ℕ) + 1) : ℂ) - (u 1 : ℂ) = (L j : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hL2 j)
    rw [hβ, ← h]
    ring
  have hrel' : ∀ j : Fin (n + 1), (u' ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L' j : ℂ) := fun j => by
    have h : (u' ((j : ℕ) + 1) : ℂ) - (u 1 : ℂ) = (L' j : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hL2' j)
    rw [hβ, ← h]
    ring
  obtain ⟨M, hbox, hbox', hsd, hcp⟩ := labels hOK ρ L L' hL2 hL2'
  have hfin : Finite {M : Fin n → ℤ // Box L' M} := by
    refine Finite.of_injective (β := ∀ j : Fin n, Finset.Ioc (L' j.succ) (L' j.castSucc))
      (fun M j => ⟨M.1 j, Finset.mem_Ioc.2 (M.2 j)⟩) ?_
    intro M₁ M₂ h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  letI : Fintype {M : Fin n → ℤ // Box L' M} := Fintype.ofFinite _

  obtain ⟨hgl', hint', hS'⟩ := side hz' hT' hπ' hanti' hrel' he'W he'z he'e hFr1
  obtain ⟨hgl, -, hS⟩ := side hz hT hπ hanti hrel hfW hfz hff hFr2
  set Mb : {M : Fin n → ℤ // Box L M} := ⟨M, hbox⟩ with hMb
  set Mb' : {M : Fin n → ℤ // Box L' M} := ⟨M, hbox'⟩ with hMb'
  set E := EB π (fun a => g *ᵥ Fr a) with hE
  set E' := EB π' Fr with hE'
  have hstabs' : ∀ (j : {M : Fin n → ℤ // Box L' M}) (a b : Fin n), ∀ v ∈ CapSp E' (shf β j.1), E' a b v ∈ CapSp E' (shf β j.1) :=
    fun j a b => (capelli_stabilizer Wq n E' (shf β j.1) hgl').1 a b
  have hstab : Stab E (CapSp E (shf β M)) := (capelli_stabilizer Wp n E (shf β M) hgl).1
  have hstab' : Stab E' (CapSp E' (shf β M)) := (capelli_stabilizer Wq n E' (shf β M) hgl').1
  obtain ⟨A, hA0, hAi⟩ := hIso (CapSp E (shf β M)) (CapSp E' (shf β M)) n (resE E _ hstab) (resE E' _ hstab')
    (shf β M) (glRel_resE hgl _ hstab) (glRel_resE hgl' _ hstab') (irr_resE _ hstab (hS Mb).1 (hS Mb).2)
    (irr_resE _ hstab' (hS' Mb').1 (hS' Mb').2) hsd (cap_resE (shf β M) hstab) (cap_resE (shf β M) hstab')

  set p : Wq →ₗ[ℂ] CapSp E' (shf β M) := projI hint' Mb' with hp
  have hpE : ∀ a b v, p (E' a b v) = resE E' _ hstab' a b (p v) := fun a b v =>
    projI_comm hint' (E' a b) (fun j => hstabs' j a b) Mb' v
  set Xl : Wq →ₗ[ℂ] Wp := (CapSp E (shf β M)).subtype ∘ₗ (A ∘ₗ p) with hXl
  set X : Wq →L[ℂ] Wp := LinearMap.toContinuousLinearMap Xl with hX
  have hXv : ∀ v, X v = (A (p v) : Wp) := fun v => by
    rw [hX, LinearMap.coe_toContinuousLinearMap']
    rfl
  have hAv : ∀ a b x, A (resE E' _ hstab' a b x) = resE E _ hstab a b (A x) := fun a b x =>
    LinearMap.congr_fun (hAi a b) x
  have hXint : ∀ (a b : Fin n) (v : Wq), X (EB π' Fr a b v) = EB π (fun i => g *ᵥ Fr i) a b (X v) := by
    intro a b v
    rw [hXv, hXv]
    change (A (p (E' a b v)) : Wp) = E a b (A (p v) : Wp)
    rw [hpE, hAv, resE_apply]
  refine ⟨X, hLG Wp Wq (n + 1) r z z' π π' hz hz' hT hT' ⟨hrep, hcont⟩ ⟨hrep', hcont'⟩ g hg hGG Fr hFr X hXint, ?_, ?_⟩
  · intro Y v
    rw [hXv, hXv]
    change (A (p (qdet E' (Y + (((n + 1 : ℕ) : ℂ) - 2) / 2) v)) : Wp) = Formalism.FourierDecayAlt.M.xC ⟨n + 1, r, T, T', u, u'⟩ ρ Y • (A (p v) : Wp)
    rw [qdet_int p hpE, cap_resE (shf β M) hstab', map_smul, Submodule.coe_smul, hcp Y]
  · intro hX0
    obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA0 (LinearMap.ext hc)
    apply hx
    have h1 : X (x : Wq) = 0 := by rw [hX0]; rfl
    rw [hXv, hp, projI_self hint' (i := Mb') x] at h1
    exact_mod_cast h1
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf
