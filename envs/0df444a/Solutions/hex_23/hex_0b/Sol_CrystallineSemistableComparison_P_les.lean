-- Prove2me | solution 1 for CrystallineSemistableComparison.P.les
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:13.306393+00:00
-- url     : https://prove2.me/submissions/42da51f3-23e2-45b4-a98c-d789da505720

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_cb.hex_9e.Thm_CrystallineSemistableComparison_CechClassBoundaries_class_zero_eq_zero_iff
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_52.hex_7b.Thm_CrystallineSemistableComparison_CechClassBoundaries_gf
import Theorems.hex_0c.hex_c9.Thm_CrystallineSemistableComparison_CechClassBoundaries_dH_char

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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)), ∃ δ : ∀ n, M.H n →ₗ[R] K.H (n + 1), (∀ n (y : L.X n) (x : K.X (n + 1)) hz hx, f.f (n + 1) x = L.d n y → δ n (M.cls (g.f n y) hz) = K.cls x hx) ∧ Function.Injective (f.mapH 0) ∧ (∀ n, Function.Exact (f.mapH n) (g.mapH n)) ∧ (∀ n, Function.Exact (g.mapH n) (δ n)) ∧ ∀ n, Function.Exact (δ n) (f.mapH (n + 1)) := by
  intro R _ K L M f g hf hfg hg
  have char := dH_char f g hf hfg hg
  refine ⟨dH f g hf hfg hg, char, ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨a, ha, rfl⟩ := clsSurj z
    rw [mapH_cls' f _ ha (cyc f _ ha), class_zero_eq_zero_iff] at hz
    rw [class_zero_eq_zero_iff]
    exact hf 0 (by rw [hz, map_zero])
  · intro z
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := clsSurj z
      rw [mapH_cls' g _ hy (cyc g _ hy), cls_eq_zero] at h
      cases n with
      | zero =>
        rw [mem_boundaries_zero_iff] at h
        obtain ⟨x, rfl⟩ := (hfg 0 y).1 h
        have hxc : K.d 0 x = 0 := hf 1 (by rw [← f.comm, hy, map_zero])
        exact ⟨K.cls x hxc, rfl⟩
      | succ k =>
        obtain ⟨m₀, hm₀⟩ := (mem_Bs _).1 h
        obtain ⟨y₀, rfl⟩ := hg k m₀
        have e : g.f (k + 1) (y - L.d k y₀) = 0 := by rw [map_sub, ← g.comm, hm₀, sub_self]
        obtain ⟨x, hx⟩ := (hfg _ _).1 e
        have hxc : K.d (k + 1) x = 0 := hf _ (by rw [← f.comm, hx, map_sub, hy, L.dd, sub_self, map_zero])
        refine ⟨K.cls x hxc, ?_⟩
        rw [mapH_cls' f _ hxc (cyc f _ hxc), cls_eq, mem_Bs]
        exact ⟨-y₀, by rw [hx, map_neg]; abel⟩
    · rintro ⟨z', rfl⟩
      obtain ⟨x, hx, rfl⟩ := clsSurj z'
      rw [mapH_cls' f _ hx (cyc f _ hx), mapH_cls' g _ (cyc f _ hx) (cyc g _ (cyc f _ hx)), cls_eq_zero,
        gf f g hfg]
      exact zero_mem _
  · intro w
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := clsSurj w
      obtain ⟨y, rfl⟩ := hg n m
      obtain ⟨x, hx⟩ := conn_ex f g hfg y hm
      rw [char n y x hm (conn_cyc f hf y x hx) hx, cls_eq_zero, mem_Bs] at h
      obtain ⟨u, hu⟩ := h
      have hc : L.d n (y - f.f n u) = 0 := by rw [map_sub, f.comm, hu, hx, sub_self]
      refine ⟨L.cls _ hc, ?_⟩
      rw [mapH_cls' g _ hc (cyc g _ hc), cls_eq, map_sub, gf f g hfg, sub_zero, sub_self]
      exact zero_mem _
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy, rfl⟩ := clsSurj z
      rw [mapH_cls' g _ hy (cyc g _ hy), char n y 0 _ (map_zero _) (by rw [map_zero, hy])]
      rfl
  · intro k
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := clsSurj k
      rw [mapH_cls' f _ hx (cyc f _ hx), cls_eq_zero, mem_Bs] at h
      obtain ⟨y, hy⟩ := h
      have hz : M.d n (g.f n y) = 0 := by rw [g.comm, hy, gf f g hfg]
      exact ⟨M.cls _ hz, char n y x hz hx hy.symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨m, hm, rfl⟩ := clsSurj w
      obtain ⟨y, rfl⟩ := hg n m
      obtain ⟨x, hx⟩ := conn_ex f g hfg y hm
      have hxc := conn_cyc f hf y x hx
      rw [char n y x hm hxc hx, mapH_cls' f _ hxc (cyc f _ hxc), cls_eq_zero, mem_Bs]
      exact ⟨y, hx.symm⟩
end CrystallineSemistableComparison.P
