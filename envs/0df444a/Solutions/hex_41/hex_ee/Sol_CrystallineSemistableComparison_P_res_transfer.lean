-- Prove2me | solution 1 for CrystallineSemistableComparison.P.res_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:44.807673+00:00
-- url     : https://prove2.me/submissions/4ef9fecc-b060-4463-939d-7a3516cdb349

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_6d.hex_01.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_smul
import Theorems.hex_cb.hex_9e.Thm_CrystallineSemistableComparison_CechClassBoundaries_class_zero_eq_zero_iff
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R)) {M : Type w''} [AddCommGroup M] [Module R M] (ε : M →ₗ[R] K.X 0) (s s' : R), (∀ n, UpTo s' (φ.mapH n)) → (K.ResUpTo s ε → L.ResUpTo (s * s') (φ.f 0 ∘ₗ ε)) ∧ ((∀ x, K.d 0 (ε x) = 0) → L.ResUpTo s (φ.f 0 ∘ₗ ε) → K.ResUpTo (s * s') ε) := by
  intro R _ K L φ M _ _ ε s s' hφ
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
    · simp only [LinearMap.comp_apply]; rw [φ.comm, h0, map_zero]
    · simp only [LinearMap.comp_apply] at hx
      have e1 : φ.mapH 0 (K.cls (ε x) (h0 x)) = 0 := by
        rw [mapH_cls' φ _ _ (cyc φ _ (h0 x)), class_zero_eq_zero_iff]; exact hx
      have e2 := (hφ 0).1 _ e1
      rw [← cls_smul (h := by rw [map_smul, h0, smul_zero]), class_zero_eq_zero_iff, ← map_smul] at e2
      rw [mul_smul]; exact h1 _ e2
    · obtain ⟨z, hz⟩ := (hφ 0).2 (L.cls y hy)
      obtain ⟨a, ha, rfl⟩ := clsSurj z
      rw [mapH_cls' φ _ _ (cyc φ _ ha), ← cls_smul (h := by rw [map_smul, hy, smul_zero])] at hz
      have e := (cls_eq _ _ _ _).mp hz
      rw [mem_boundaries_zero_iff, sub_eq_zero] at e
      obtain ⟨x, hx⟩ := h2 a ha
      refine ⟨x, ?_⟩
      simp only [LinearMap.comp_apply]
      rw [hx, map_smul, e, mul_smul]
    · obtain ⟨z, hz⟩ := (hφ (n + 1)).2 (L.cls y hy)
      obtain ⟨a, ha, rfl⟩ := clsSurj z
      rw [mapH_cls' φ _ _ (cyc φ _ ha), ← cls_smul (h := by rw [map_smul, hy, smul_zero])] at hz
      obtain ⟨v, hv⟩ := (mem_Bs _).mp ((cls_eq _ _ _ _).mp hz)
      obtain ⟨u, hu⟩ := h3 n a ha
      refine ⟨φ.f n u - s • v, ?_⟩
      rw [map_sub, map_smul, hv, φ.comm, hu, map_smul, smul_sub, mul_smul]
      abel
  · rintro hd0 ⟨h0, h1, h2, h3⟩
    refine ⟨hd0, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
    · have := h1 x (by simp only [LinearMap.comp_apply]; rw [hx, map_zero])
      rw [mul_comm, mul_smul, this, smul_zero]
    · obtain ⟨x, hx⟩ := h2 (φ.f 0 y) (cyc φ _ hy)
      simp only [LinearMap.comp_apply] at hx
      have hc : K.d 0 (ε x - s • y) = 0 := by rw [map_sub, map_smul, hd0, hy, smul_zero, sub_zero]
      have e1 : φ.mapH 0 (K.cls (ε x - s • y) hc) = 0 := by
        rw [mapH_cls' φ _ hc (cyc φ _ hc), class_zero_eq_zero_iff, map_sub, map_smul, hx, sub_self]
      have e2 := (hφ 0).1 _ e1
      rw [← cls_smul (h := by rw [map_smul, hc, smul_zero]), class_zero_eq_zero_iff, smul_sub, sub_eq_zero] at e2
      refine ⟨s' • x, ?_⟩
      rw [map_smul, e2, mul_comm, mul_smul]
    · obtain ⟨u, hu⟩ := h3 n (φ.f (n + 1) y) (cyc φ _ hy)
      have e1 : φ.mapH (n + 1) (K.cls (s • y) (by rw [map_smul, hy, smul_zero])) = 0 := by
        rw [mapH_cls' φ _ _ (cyc φ _ (by rw [map_smul, hy, smul_zero])), cls_eq_zero, mem_Bs, map_smul]
        exact ⟨u, hu⟩
      have e2 := (hφ (n + 1)).1 _ e1
      rw [← cls_smul (h := by rw [map_smul, map_smul, hy, smul_zero, smul_zero]), cls_eq_zero, mem_Bs] at e2
      obtain ⟨x, hx⟩ := e2
      refine ⟨x, ?_⟩
      rw [hx, mul_comm, mul_smul]
end CrystallineSemistableComparison.P
