-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafDescOSep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:24.329074+00:00
-- url     : https://prove2.me/submissions/af105e23-66ec-4b7c-873b-66cdb1ac567e

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf
import Theorems.hex_00.hex_58.Thm_LateralTheory_CohomologicalPurity_Cl_sres_comp
import Theorems.hex_1e.hex_91.Thm_LateralTheory_CohomologicalPurity_Cl_sres_zero
import Theorems.hex_de.hex_ad.Thm_LateralTheory_CohomologicalPurity_Cl_smap_zero
import Theorems.hex_b3.hex_c8.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_le_comp__d0de2709c8cd
import Theorems.hex_f6.hex_24.Thm_LateralTheory_CohomologicalPurity_Cl_zc_res
import Theorems.hex_d0.hex_f6.Thm_LateralTheory_CohomologicalPurity_Cl_res_inj
import Theorems.hex_30.hex_b5.Thm_LateralTheory_CohomologicalPurity_Cl_res_neg
import Theorems.hex_be.hex_3d.Thm_LateralTheory_CohomologicalPurity_Cl_Hs_pull_id
import Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LeafDescOSep := by
  intro hD hF q X U m i hL s hs
  have h1 : ∀ n < m, ∀ (W : X.Opens), ∀ a ∈ Zc (res _ (tw q i)) (W.ι ⁻¹ᵁ U) n, ∀ x ∈ W,
      ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ Bd (res _ (tw q i)) (V.ι ⁻¹ᵁ U) n (rs h a) := by
    intro n hn W a ha x hx
    obtain ⟨V, hVW, hxV, hV⟩ := hL x W hx
    obtain ⟨cls, -, hker, -⟩ := hD q n i
    have hz : rs hVW a ∈ Zc (res _ (tw q i)) (V.ι ⁻¹ᵁ U) n :=
      zc_res _ _ _ (le_comp' _ _ U _ (Scheme.homOfLE_ι _ _) le_rfl) a ha
    refine ⟨V, hVW, hxV, (hker _ ⟨_, hz⟩).1 ?_⟩
    have := hV n hn
    exact Subsingleton.elim _ _
  obtain ⟨cls, hsurj, hker, hnat⟩ := hD q m i
  obtain ⟨a, rfl⟩ := hsurj U s
  have hFl := (hF _ (res _ (tw q i)) (res_inj q i) (res_neg q i) X U m h1).1
  have hza' : Sec.res (⊤ : X.Opens).ι a.1 ∈ Zc (res _ (tw q i)) ((⊤ : X.Opens).ι ⁻¹ᵁ U) m :=
    zc_res _ _ _ le_rfl a.1 a.2
  have hB : Bd (res _ (tw q i)) ((⊤ : X.Opens).ι ⁻¹ᵁ U) m (Sec.res (⊤ : X.Opens).ι a.1) := by
    apply hFl ⊤
    intro x _
    by_cases hxU : x ∈ U
    · refine ⟨U, le_top, hxU, ⟨0, sres_zero _, ?_⟩⟩
      have e : rs (le_top : U ≤ ⊤) (Sec.res (⊤ : X.Opens).ι a.1) = 0 := by
        unfold rs; rw [sres_comp, Scheme.homOfLE_ι]; exact a.2.1
      rw [e]; exact smap_zero _
    · obtain ⟨V, hxV, hV0⟩ := hs x hxU
      refine ⟨V, le_top, hxV, ?_⟩
      have e : rs (le_top : V ≤ ⊤) (Sec.res (⊤ : X.Opens).ι a.1) = Sec.res V.ι a.1 := by
        unfold rs; rw [sres_comp, Scheme.homOfLE_ι]
      have hz : Sec.res V.ι a.1 ∈ Zc (res _ (tw q i)) (V.ι ⁻¹ᵁ U) m := zc_res _ _ _ le_rfl a.1 a.2
      rw [e]
      refine (hker _ (⟨_, hz⟩ : Zc _ _ _)).1 ?_
      rw [← hnat V.ι (V.ι ⁻¹ᵁ U) U le_rfl a ⟨_, hz⟩ rfl]
      exact hV0
  have h0 := (hker _ (⟨_, hza'⟩ : Zc _ _ _)).2 hB
  rw [← hnat (⊤ : X.Opens).ι _ U le_rfl a ⟨_, hza'⟩ rfl] at h0
  have hle : U ≤ X.topIso.inv ⁻¹ᵁ ((⊤ : X.Opens).ι ⁻¹ᵁ U) :=
    le_comp' _ _ U (𝟙 X) (Scheme.toIso_inv_ι X) (fun x hx => hx)
  have hid : U ≤ (𝟙 X) ⁻¹ᵁ U := fun x hx => hx
  have key := pull_pull X.topIso.inv (⊤ : X.Opens).ι (Scheme.toIso_inv_ι X) U _ U hle le_rfl hid m i (cls U a)
  rw [h0, map_zero, Hs_pull_id] at key
  exact key.symm
end LateralTheory.CohomologicalPurity.Cl
