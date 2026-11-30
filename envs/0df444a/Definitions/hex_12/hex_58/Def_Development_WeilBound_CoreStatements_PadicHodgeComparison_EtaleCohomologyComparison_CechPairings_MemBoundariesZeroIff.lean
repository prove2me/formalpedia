-- Prove2me | Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:06:18.226312+00:00
-- url     : https://prove2.me/theorems/12589ff7-fd3a-5b9e-b0b6-706af60e14fe
-- title:
--   Mem Boundaries Zero Iff
-- statement:
--   Definitions and structural lemmas for Mem Boundaries Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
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
namespace CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
theorem cls_eq {K : Cx.{w} R} {n : ℕ} (a b : K.X n) (ha : K.d n a = 0) (hb : K.d n b = 0) :
    K.cls a ha = K.cls b hb ↔ a - b ∈ K.B n := by
  unfold Cx.cls
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
theorem mem_boundaries_zero_iff {K : Cx.{w} R} (a : K.X 0) : a ∈ K.B 0 ↔ a = 0 := by
  show a ∈ (⊥ : Submodule R (K.X 0)) ↔ _
  exact Submodule.mem_bot R
theorem mem_Bs {K : Cx.{w} R} {n : ℕ} (a : K.X (n + 1)) : a ∈ K.B (n + 1) ↔ ∃ b, K.d n b = a := Iff.rfl
end CrystallineSemistableComparison.CechClassBoundaries
open CrystallineSemistableComparison.CechClassBoundaries
namespace CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
section LES
variable {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R}
theorem conn_ex (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) {n : ℕ} (y : L.X n) (hz : M.d n (g.f n y) = 0) :
    ∃ x : K.X (n + 1), f.f (n + 1) x = L.d n y :=
  (hfg (n + 1) _).1 (by rw [← g.comm, hz])
theorem conn_cyc (f : Cx.Hom K L (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) {n : ℕ}
    (y : L.X n) (x : K.X (n + 1)) (hx : f.f (n + 1) x = L.d n y) : K.d (n + 1) x = 0 := by
  apply hf (n + 2); rw [← f.comm, hx, L.dd, map_zero]
theorem conn_wd (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) {n : ℕ}
    (y y' : L.X n) (x x' : K.X (n + 1)) (hx : K.d (n + 1) x = 0) (hx' : K.d (n + 1) x' = 0)
    (e : g.f n y = g.f n y') (h : f.f (n + 1) x = L.d n y) (h' : f.f (n + 1) x' = L.d n y') :
    K.cls x hx = K.cls x' hx' := by
  rw [cls_eq, mem_Bs]
  obtain ⟨u, hu⟩ := (hfg n (y - y')).1 (by rw [map_sub, e, sub_self])
  refine ⟨u, hf (n + 1) ?_⟩
  rw [← f.comm, hu, map_sub, map_sub, h, h']
theorem lift_ex (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)) {n : ℕ}
    (m : M.X n) (hm : M.d n m = 0) : ∃ y : L.X n, ∃ x : K.X (n + 1), g.f n y = m ∧ f.f (n + 1) x = L.d n y := by
  obtain ⟨y, rfl⟩ := hg n m
  obtain ⟨x, hx⟩ := conn_ex f g hfg y hm
  exact ⟨y, x, rfl, hx⟩
noncomputable def dfun (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) {n : ℕ} (m : M.X n) (hm : M.d n m = 0) : K.H (n + 1) :=
  K.cls (lift_ex f g hfg hg m hm).choose_spec.choose
    (conn_cyc f hf _ _ (lift_ex f g hfg hg m hm).choose_spec.choose_spec.2)
theorem dfun_spec (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) {n : ℕ} (m : M.X n) (hm : M.d n m = 0)
    (y : L.X n) (x : K.X (n + 1)) (hx : K.d (n + 1) x = 0) (hy : g.f n y = m) (h : f.f (n + 1) x = L.d n y) :
    dfun f g hf hfg hg m hm = K.cls x hx :=
  conn_wd f g hf hfg _ _ _ _ _ _ (by rw [(lift_ex f g hfg hg m hm).choose_spec.choose_spec.1, hy])
    (lift_ex f g hfg hg m hm).choose_spec.choose_spec.2 h
noncomputable def dZ (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) (n : ℕ) : M.Z n →ₗ[R] K.H (n + 1) where
  toFun m := dfun f g hf hfg hg m.1 m.2
  map_add' m₁ m₂ := by
    obtain ⟨y₁, x₁, e₁, h₁⟩ := lift_ex f g hfg hg m₁.1 m₁.2
    obtain ⟨y₂, x₂, e₂, h₂⟩ := lift_ex f g hfg hg m₂.1 m₂.2
    have c₁ := conn_cyc f hf _ _ h₁
    have c₂ := conn_cyc f hf _ _ h₂
    rw [dfun_spec f g hf hfg hg _ _ y₁ x₁ c₁ e₁ h₁, dfun_spec f g hf hfg hg _ _ y₂ x₂ c₂ e₂ h₂,
      dfun_spec f g hf hfg hg _ _ (y₁ + y₂) (x₁ + x₂) (by rw [map_add, c₁, c₂, add_zero])
        (by rw [map_add, e₁, e₂]; rfl) (by rw [map_add, map_add, h₁, h₂])]
    rfl
  map_smul' r m := by
    obtain ⟨y, x, e, h⟩ := lift_ex f g hfg hg m.1 m.2
    have c := conn_cyc f hf _ _ h
    rw [dfun_spec f g hf hfg hg _ _ y x c e h,
      dfun_spec f g hf hfg hg _ _ (r • y) (r • x) (by rw [map_smul, c, smul_zero])
        (by rw [map_smul, e]; rfl) (by rw [map_smul, map_smul, h])]
    rfl
theorem dZ_B (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) (n : ℕ) (m : M.Z n) (hm : m.1 ∈ M.B n) :
    dZ f g hf hfg hg n m = 0 := by
  show dfun f g hf hfg hg m.1 m.2 = 0
  cases n with
  | zero =>
    rw [mem_boundaries_zero_iff] at hm
    rw [dfun_spec f g hf hfg hg _ _ 0 0 (map_zero _) (by rw [map_zero, hm]) (by rw [map_zero, map_zero])]
    rfl
  | succ k =>
    obtain ⟨m₀, hm₀⟩ := (mem_Bs _).1 hm
    obtain ⟨y₀, rfl⟩ := hg k m₀
    rw [dfun_spec f g hf hfg hg _ _ (L.d k y₀) 0 (map_zero _) (by rw [← g.comm, hm₀]) (by rw [map_zero, L.dd])]
    rfl
noncomputable def dH (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) (n : ℕ) : M.H n →ₗ[R] K.H (n + 1) :=
  Submodule.liftQ _ (dZ f g hf hfg hg n) (fun m hm => by
    rw [LinearMap.mem_ker]; exact dZ_B f g hf hfg hg n m hm)
end LES
end CrystallineSemistableComparison.CechClassBoundaries


