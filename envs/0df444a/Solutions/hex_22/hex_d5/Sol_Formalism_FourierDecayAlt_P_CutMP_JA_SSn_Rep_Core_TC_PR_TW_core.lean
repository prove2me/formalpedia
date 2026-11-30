-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:20:46.945122+00:00
-- url     : https://prove2.me/submissions/33458ff5-fb43-467d-bbe2-993f13545a92

import Definitions.hex_2b.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlgSt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Theorems.hex_cb.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_zvec
import Theorems.hex_e1.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_cpol_down_self
import Theorems.hex_62.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_z_main
import Theorems.hex_38.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_fam_of_hw
import Theorems.hex_4f.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_fam_zero
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f8.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExA_qdet_int
import Theorems.hex_f7.hex_f3.Thm_Formalism_FourierDecayAlt_P_HighestWeightPolynomials_sdec_inj
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_30.hex_09.Thm_Formalism_FourierDecayAlt_P_capelli_singular
import Theorems.hex_92.hex_b5.Thm_Formalism_FourierDecayAlt_P_capelli_stabilizer
import Theorems.hex_5e.hex_76.Thm_Formalism_FourierDecayAlt_P_exists_singular_maximal_vector
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_multiplicity_one
import Theorems.hex_40.hex_a6.Thm_Formalism_FourierDecayAlt_P_submodule_relations
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
section lemmas
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end lemmas
section inj
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
end inj
section core
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
private theorem capSp_family_eq_zero_above_index {n : ℕ} (F : Fin n → Fin n → Module.End ℂ V) (hF : GlRel F) (m : Fin n → ℂ)
    (hm : SDec m) (i : Fin n) (Φ : Fin n → V) (hmem : ∀ c, Φ c ∈ CapSp F m)
    (hd : ∀ a c, F a a (Φ c) = (m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) - if a = c then 1 else 0) • Φ c)
    (hr : ∀ a b c, a < b → F a b (Φ c) = if a = c then -(Φ b) else 0) : ∀ c, i < c → Φ c = 0 := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨c0, hic0, hc0⟩ := hne
  let S := Finset.univ.filter (fun c => i < c ∧ Φ c ≠ 0)
  have hS : S.Nonempty := ⟨c0, by simp [S, hic0, hc0]⟩
  have hmS := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hbig : ∀ b, S.max' hS < b → Φ b = 0 := by
    intro b hb
    by_contra hb0
    exact absurd (S.le_max' b (by simp [S, hb0, hmS.1.trans hb])) (not_le.mpr hb)
  have hHW : IsHW F (fun a => m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) -
      if a = S.max' hS then 1 else 0) (Φ (S.max' hS)) := by
    refine ⟨fun a => hd a _, fun a b hab => ?_⟩
    rw [hr a b _ hab]
    split_ifs with hac
    · subst hac
      rw [hbig b hab, neg_zero]
    · rfl
  have hne' : CapSp F m ≠ ⊥ := by
    intro h
    have hm0 := hmem (S.max' hS)
    rw [h] at hm0
    exact hmS.2 ((Submodule.mem_bot ℂ).mp hm0)
  have hw := (Formalism.FourierDecayAlt.P.capelli_singular V n F m hF hne').2 hm _ _ (hmem _) hmS.2 hHW (S.max' hS)
  have hci : S.max' hS ≠ i := ne_of_gt hmS.1
  simp [hci] at hw
private theorem exists_highest_weight_in_capSp_of_ne_bot {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
    (F : Fin n → Fin n → Module.End ℂ W) (hF : GlRel F) (p : Fin n → ℂ) (hp : SDec p) (hne : CapSp F p ≠ ⊥) :
    ∃ v, v ∈ CapSp F p ∧ v ≠ 0 ∧ IsHW F (fun a => p a + ((a : ℕ) : ℂ)) v := by
  obtain ⟨ν, v, hvS, hv0, hHW, -⟩ := Formalism.FourierDecayAlt.P.exists_singular_maximal_vector W n F hF (CapSp F p)
    (Formalism.FourierDecayAlt.P.capelli_stabilizer W n F p hF).1 hne
  have hν := (Formalism.FourierDecayAlt.P.capelli_singular W n F p hF hne).2 hp ν v hvS hv0 hHW
  have hνe : ν = fun a => p a + ((a : ℕ) : ℂ) := funext hν
  exact ⟨v, hvS, hv0, hνe ▸ hHW⟩
private theorem fam_props_lemma_2 (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (l : Fin (n + 1) → ℂ)
    (hE : GlRel E) (hcap : ∀ (w : ℂ) (v : V), qdet E w v = cpol l w • v) (m p : Fin n → ℂ) (i : Fin n)
    (hm : SDec m) (hp : SDec p) (hpm : m = Function.update p i (p i - 1)) (hl : ∀ j, p i - 1 ≠ l j) (v : V)
    (hv : v ∈ CapSp (subA E) p) (hv0 : v ≠ 0) (hHW : IsHW (subA E) (fun a => p a + ((a : ℕ) : ℂ)) v) :
    (∀ c, qdet (subA E) (-p i) (yK E c v) ∈ CapSp (subA E) m) ∧
      (∀ a c, subA E a a (qdet (subA E) (-p i) (yK E c v)) =
        (m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) - if a = c then 1 else 0) •
          qdet (subA E) (-p i) (yK E c v)) ∧
      (∀ a b c, a < b → subA E a b (qdet (subA E) (-p i) (yK E c v)) =
        if a = c then -(qdet (subA E) (-p i) (yK E b v)) else 0) ∧
      (∃ t : ℂ, t ≠ 0 ∧ ∑ x, etaK E x (qdet (subA E) (-p i) (yK E x v)) = t • v) ∧
      qdet (subA E) (-p i) (yK E i v) ≠ 0 := by
  obtain ⟨hsGl, -, hsVec, -, -, -⟩ := Formalism.FourierDecayAlt.P.submodule_relations (Module.End ℂ V) n E hE
  have hpinj : Function.Injective p := Formalism.FourierDecayAlt.P.HighestWeightPolynomials.sdec_inj hp
  have hmp : ∀ a, m a + (if a = i then 1 else 0) = p a := by
    intro a
    subst hpm
    by_cases h : a = i
    · subst h
      simp
    · simp [h]
  obtain ⟨hmemw, t, ht, hsumw⟩ := z_main n E l hE hcap p hpinj i hl v hv
  obtain ⟨hdw, hrw⟩ := fam_of_hw (zvec hsGl hsVec (-p i)) _ v hHW
  have hmem' : ∀ c, qdet (subA E) (-p i) (yK E c v) ∈ CapSp (subA E) m := by
    intro c
    rw [hpm]
    exact hmemw c
  have hd' : ∀ a c, subA E a a (qdet (subA E) (-p i) (yK E c v)) =
      (m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) - if a = c then 1 else 0) •
        qdet (subA E) (-p i) (yK E c v) := by
    intro a c
    have h := hdw a c
    simp only [Module.End.mul_apply] at h
    rw [h]
    congr 1
    linear_combination (hmp a).symm
  have hr' : ∀ a b c, a < b → subA E a b (qdet (subA E) (-p i) (yK E c v)) =
      if a = c then -(qdet (subA E) (-p i) (yK E b v)) else 0 := by
    intro a b c hab
    have h := hrw a b c hab
    simp only [Module.End.mul_apply] at h
    exact h
  refine ⟨hmem', hd', hr', ⟨t, ht, hsumw⟩, fun h0 => hv0 ?_⟩
  have hall := fam_zero (subA E) hsGl m hm i (fun c => qdet (subA E) (-p i) (yK E c v)) hmem' hd' hr' h0
  have hall' : ∀ c, qdet (subA E) (-p i) (yK E c v) = 0 := fun c => hall c
  have htv : t • v = 0 := by
    rw [← hsumw]
    simp [hall']
  exact (smul_eq_zero.mp htv).resolve_left ht
end core
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
end
end

set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
theorem _root_.solution (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (E' : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V')
    (l l' : Fin (n + 1) → ℂ) (hE : GlRel E) (hIrr : Irr E) (hcap : ∀ (w : ℂ) (v : V), qdet E w v = cpol l w • v)
    (hE' : GlRel E') (hcap' : ∀ (w : ℂ) (v : V'), qdet E' w v = cpol l' w • v) (m p : Fin n → ℂ) (i : Fin n)
    (hm : SDec m) (hp : SDec p) (hpm : m = Function.update p i (p i - 1)) (hl : ∀ j, p i - 1 ≠ l j)
    (hl' : ∀ j, p i - 1 ≠ l' j) (hne : CapSp (subA E) p ≠ ⊥) (hne' : CapSp (subA E') p ≠ ⊥) (J : V' →ₗ[ℂ] V)
    (hJ : ∀ a b v, J (subA E' a b v) = subA E a b (J v)) (hJr : ∀ v, J v ∈ CapSp (subA E) m)
    (hinj : ∀ x ∈ CapSp (subA E') m, x ≠ 0 → J x ≠ 0) :
    ∃ v' : V', (∑ c, etaK E c (J (yK E' c v'))) ≠ 0 ∧ (∑ c, etaK E c (J (yK E' c v'))) ∈ CapSp (subA E) p := by
  obtain ⟨hsGl, -⟩ := Formalism.FourierDecayAlt.P.submodule_relations (Module.End ℂ V) n E hE
  obtain ⟨hsGl', -⟩ := Formalism.FourierDecayAlt.P.submodule_relations (Module.End ℂ V') n E' hE'
  have hpinj := Formalism.FourierDecayAlt.P.HighestWeightPolynomials.sdec_inj hp
  obtain ⟨v', hv'S, hv'0, hv'HW⟩ := exists_highest_weight_in_capSp_of_ne_bot (subA E') hsGl' p hp hne'
  obtain ⟨v, hvS, hv0, hvHW⟩ := exists_highest_weight_in_capSp_of_ne_bot (subA E) hsGl p hp hne
  obtain ⟨hmem', hd', hr', -, hwi'⟩ := fam_props_lemma_2 n E' l' hE' hcap' m p i hm hp hpm hl' v' hv'S hv'0 hv'HW
  obtain ⟨hmem, hd, hr, ⟨t, ht, hsum⟩, hwi⟩ := fam_props_lemma_2 n E l hE hcap m p i hm hp hpm hl v hvS hv0 hvHW

  have hΨmem : ∀ c, J (qdet (subA E') (-p i) (yK E' c v')) ∈ CapSp (subA E) m := fun c => hJr _
  have hΨd : ∀ a c, subA E a a (J (qdet (subA E') (-p i) (yK E' c v'))) =
      (m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) - if a = c then 1 else 0) •
        J (qdet (subA E') (-p i) (yK E' c v')) := by
    intro a c
    rw [← hJ, hd' a c, map_smul]
  have hΨr : ∀ a b c, a < b → subA E a b (J (qdet (subA E') (-p i) (yK E' c v'))) =
      if a = c then -(J (qdet (subA E') (-p i) (yK E' b v'))) else 0 := by
    intro a b c hab
    rw [← hJ, hr' a b c hab]
    split_ifs <;> simp
  have hΨi : J (qdet (subA E') (-p i) (yK E' i v')) ≠ 0 := hinj _ (hmem' i) hwi'

  have hHWof : ∀ Φ : Fin n → V, (∀ c, Φ c ∈ CapSp (subA E) m) →
      (∀ a c, subA E a a (Φ c) =
        (m a + ((a : ℕ) : ℂ) + (if a = i then 1 else 0) - if a = c then 1 else 0) • Φ c) →
      (∀ a b c, a < b → subA E a b (Φ c) = if a = c then -(Φ b) else 0) →
      IsHW (subA E) (fun a => m a + ((a : ℕ) : ℂ)) (Φ i) := by
    intro Φ h1 h2 h3
    have habove := capSp_family_eq_zero_above_index (subA E) hsGl m hm i Φ h1 h2 h3
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [h2 a i]
      congr 1
      split_ifs <;> ring
    · rw [h3 a b i hab]
      split_ifs with hai
      · subst hai
        rw [habove b hab, neg_zero]
      · rfl
  obtain ⟨κ, hκ⟩ := Formalism.FourierDecayAlt.P.multiplicity_one V n E _ _ _ hE hIrr
    (hHWof (fun c => qdet (subA E) (-p i) (yK E c v)) hmem hd hr)
    (hHWof (fun c => J (qdet (subA E') (-p i) (yK E' c v'))) hΨmem hΨd hΨr) hwi

  have hdiff : ∀ c, J (qdet (subA E') (-p i) (yK E' c v')) = κ • qdet (subA E) (-p i) (yK E c v) := by
    have hz := fam_zero (subA E) hsGl m hm i
      (fun c => J (qdet (subA E') (-p i) (yK E' c v')) - κ • qdet (subA E) (-p i) (yK E c v))
      (fun c => Submodule.sub_mem _ (hΨmem c) (Submodule.smul_mem _ _ (hmem c)))
      (fun a c => by
        rw [map_sub, map_smul, hΨd a c, hd a c, smul_sub, smul_comm κ])
      (fun a b c hab => by
        rw [map_sub, map_smul, hΨr a b c hab, hr a b c hab]
        split_ifs <;> module)
      (by rw [hκ, sub_self])
    intro c
    exact sub_eq_zero.mp (hz c)
  have hcm : cpol m (-p i) ≠ 0 := by
    rw [hpm]
    exact cpol_down_self p hpinj i
  have hΨJ : ∀ c, J (qdet (subA E') (-p i) (yK E' c v')) = cpol m (-p i) • J (yK E' c v') := by
    intro c
    rw [Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExA.qdet_int J hJ (-p i) (yK E' c v'), (mem_CapSp.mp (hJr _)) (-p i)]
  have hs : ∑ c, etaK E c (J (yK E' c v')) = ((cpol m (-p i))⁻¹ * κ * t) • v := by
    calc ∑ c, etaK E c (J (yK E' c v'))
        = (cpol m (-p i))⁻¹ • ∑ c, etaK E c (J (qdet (subA E') (-p i) (yK E' c v'))) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hΨJ c, map_smul, smul_smul, inv_mul_cancel₀ hcm, one_smul]
      _ = ((cpol m (-p i))⁻¹ * κ * t) • v := by
          simp only [hdiff, map_smul]
          rw [← Finset.smul_sum, hsum, smul_smul, smul_smul]
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    apply hΨi
    rw [hκ, zero_smul]
  refine ⟨v', ?_, ?_⟩
  · rw [hs]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hcm) hκ0) ht) hv0
  · rw [hs]
    exact Submodule.smul_mem _ _ hvS
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
