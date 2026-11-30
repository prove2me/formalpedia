-- Prove2me | solution 1 for CrystallineSemistableComparison.P.res_2of3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:24:00.185517+00:00
-- url     : https://prove2.me/submissions/4c422e48-d4f0-4b2e-9a8f-1d7ff4fe507c

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_6d.hex_01.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_smul
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_52.hex_7b.Thm_CrystallineSemistableComparison_CechClassBoundaries_gf
import Theorems.hex_6e.hex_09.Thm_CrystallineSemistableComparison_CechClassBoundaries_pow3
import Theorems.hex_85.hex_70.Thm_CrystallineSemistableComparison_CechClassBoundaries_kill_iff
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les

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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)) {A : Type t} {B : Type t'} {D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [Module R A] [Module R B] [Module R D] (i : A →ₗ[R] B) (p : B →ₗ[R] D) (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) (a : A →ₗ[R] K.X 0) (b : B →ₗ[R] L.X 0) (c : D →ₗ[R] M.X 0) (hab : ∀ x, b (i x) = f.f 0 (a x)) (hbc : ∀ x, c (p x) = g.f 0 (b x)) (hb : ∀ x, L.d 0 (b x) = 0) (s : R), (K.ResUpTo s a → M.ResUpTo s c → L.ResUpTo (s ^ 3) b) ∧ (L.ResUpTo s b → M.ResUpTo s c → K.ResUpTo (s ^ 3) a) ∧ (K.ResUpTo s a → L.ResUpTo s b → M.ResUpTo (s ^ 3) c) := by
  intro R _ K L M f g hf hfg hg A B D _ _ _ _ _ _ i p hi hip hp a b c hab hbc hb s
  obtain ⟨δ, hδ, i0, e1, e2, e3⟩ := CrystallineSemistableComparison.P.les f g hf hfg hg
  have ha0 : ∀ x, K.d 0 (a x) = 0 := fun x => hf 1 (by rw [map_zero, ← f.comm, ← hab, hb])
  have hc0 : ∀ x, M.d 0 (c x) = 0 := by
    intro x
    obtain ⟨x', rfl⟩ := hp x
    rw [hbc, g.comm, hb, map_zero]
  refine ⟨fun ⟨_, ka1, ka2, ka3⟩ ⟨_, mc1, mc2, mc3⟩ => ⟨hb, fun x hx => ?_, fun y hy => ?_, fun n => (kill_iff _ _).2 fun z => ?_⟩,
    fun ⟨_, lb1, lb2, lb3⟩ ⟨_, mc1, mc2, mc3⟩ => ⟨ha0, fun x hx => ?_, fun k hk => ?_, fun n => (kill_iff _ _).2 fun z => ?_⟩,
    fun ⟨_, ka1, ka2, ka3⟩ ⟨_, lb1, lb2, lb3⟩ => ⟨hc0, fun e he => ?_, fun m hm => ?_, fun n => (kill_iff _ _).2 fun w => ?_⟩⟩
  · have h1 : c (p x) = 0 := by rw [hbc, hx, map_zero]
    have h2 := mc1 _ h1
    rw [← map_smul p] at h2
    obtain ⟨y, hy⟩ := (hip _).1 h2
    have h3 : f.f 0 (a y) = 0 := by rw [← hab, hy, map_smul, hx, smul_zero]
    have h4 : a y = 0 := (injective_iff_map_eq_zero _).1 (hf 0) _ h3
    have h5 := ka1 _ h4
    rw [pow3, ← hy, ← map_smul i, h5, map_zero, smul_zero]
  · obtain ⟨e, he⟩ := mc2 (g.f 0 y) (cyc g _ hy)
    obtain ⟨x', rfl⟩ := hp e
    rw [hbc] at he
    obtain ⟨k, hk⟩ := (hfg 0 (s • y - b x')).1 (by rw [map_sub, map_smul, he, sub_self])
    have hkc : K.d 0 k = 0 := hf 1 (by rw [map_zero, ← f.comm, hk, map_sub, map_smul, hy, hb, smul_zero, sub_zero])
    obtain ⟨a0, ha0'⟩ := ka2 k hkc
    have e1 : b (i a0) = s • (s • y - b x') := by rw [hab, ha0', map_smul, hk]
    refine ⟨s • i a0 + s • s • x', ?_⟩
    simp only [map_add, map_smul]
    rw [e1, pow3, smul_sub, smul_sub, sub_add_cancel]
  · have hMk := (kill_iff _ _).1 (mc3 n) (g.mapH (n + 1) z)
    rw [← map_smul (g.mapH (n + 1))] at hMk
    obtain ⟨k, hk⟩ := (e1 (n + 1) _).1 hMk
    have h1 := (kill_iff _ _).1 (ka3 n) k
    rw [pow3, ← hk, ← map_smul (f.mapH (n + 1)), h1, map_zero, smul_zero]
  · have h1 : b (i x) = 0 := by rw [hab, hx, map_zero]
    have h2 := lb1 _ h1
    rw [← map_smul i] at h2
    have h3 : s • x = 0 := (injective_iff_map_eq_zero _).1 hi _ h2
    rw [pow3, h3, smul_zero, smul_zero]
  · obtain ⟨x, hx⟩ := lb2 (f.f 0 k) (cyc f _ hk)
    have h1 : c (p x) = 0 := by rw [hbc, hx, map_smul, gf f g hfg, smul_zero]
    have h2 := mc1 _ h1
    rw [← map_smul p] at h2
    obtain ⟨y, hy⟩ := (hip _).1 h2
    have e : f.f 0 (a y) = f.f 0 (s • s • k) := by
      rw [← hab, hy]
      simp only [map_smul, hx]
    refine ⟨s • y, ?_⟩
    rw [map_smul, hf 0 e, pow3]
  · have h1 := (kill_iff _ _).1 (lb3 n) (f.mapH (n + 1) z)
    rw [← map_smul (f.mapH (n + 1))] at h1
    obtain ⟨w, hw⟩ := (e3 n _).1 h1
    have h2 : δ n (s • w) = 0 := by
      cases n with
      | zero =>
        obtain ⟨m, hm, rfl⟩ := clsSurj w
        obtain ⟨e, he⟩ := mc2 m hm
        obtain ⟨x, rfl⟩ := hp e
        have hsm : M.d 0 (s • m) = 0 := by rw [map_smul, hm, smul_zero]
        rw [← cls_smul (h := hsm)]
        have e' : M.cls (s • m) hsm = M.cls (g.f 0 (b x)) (cyc g _ (hb x)) :=
          (cls_eq _ _ _ _).2 (by rw [← hbc, he, sub_self]; exact zero_mem _)
        rw [e', hδ 0 (b x) 0 _ (map_zero _) (by rw [map_zero, hb])]
        rfl
      | succ j =>
        rw [(kill_iff _ _).1 (mc3 j) w, map_zero]
    rw [pow3, ← hw, ← map_smul (δ n), h2, smul_zero]
  · obtain ⟨x, rfl⟩ := hp e
    rw [hbc] at he
    obtain ⟨k, hk⟩ := (hfg 0 _).1 he
    have hkc : K.d 0 k = 0 := hf 1 (by rw [map_zero, ← f.comm, hk, hb])
    obtain ⟨y, hy⟩ := ka2 k hkc
    have h1 : b (s • x - i y) = 0 := by rw [map_sub, map_smul, hab, hy, map_smul, hk, sub_self]
    have h2 := lb1 _ h1
    rw [smul_sub, sub_eq_zero] at h2
    rw [pow3, ← map_smul p, ← map_smul p, h2, map_smul, (hip _).2 ⟨y, rfl⟩, smul_zero, smul_zero]
  · have h1 := (kill_iff _ _).1 (ka3 0) (δ 0 (M.cls m hm))
    rw [← map_smul (δ 0)] at h1
    obtain ⟨z, hz⟩ := (e2 0 _).1 h1
    obtain ⟨y, hy, rfl⟩ := clsSurj z
    rw [mapH_cls' g _ hy (cyc g _ hy), ← cls_smul (h := by rw [map_smul, hm, smul_zero]), cls_eq, mem_boundaries_zero_iff,
      sub_eq_zero] at hz
    obtain ⟨x, hx⟩ := lb2 y hy
    refine ⟨s • p x, ?_⟩
    rw [map_smul, hbc, hx, map_smul, hz, pow3]
  · have h1 := (kill_iff _ _).1 (ka3 (n + 1)) (δ (n + 1) w)
    rw [← map_smul (δ (n + 1))] at h1
    obtain ⟨z, hz⟩ := (e2 (n + 1) _).1 h1
    have h2 := (kill_iff _ _).1 (lb3 n) z
    rw [pow3, ← hz, ← map_smul (g.mapH (n + 1)), h2, map_zero, smul_zero]
end CrystallineSemistableComparison.P
