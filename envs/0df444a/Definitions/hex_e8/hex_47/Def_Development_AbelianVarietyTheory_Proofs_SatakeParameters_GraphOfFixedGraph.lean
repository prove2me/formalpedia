-- Prove2me | Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:04.627787+00:00
-- url     : https://prove2.me/theorems/e84700f5-b828-426e-864f-6833ea60383e
-- title:
--   Graph Of Fixed Graph
-- statement:
--   Definitions and structural lemmas for Graph Of Fixed Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
section Avg
def avgN (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] : Module.End ℂ V :=
  ((Fintype.card (G ⧸ N) : ℂ)⁻¹) • ∑ q : G ⧸ N, ρ q.out
structure IsAvg (ρ : G →* Module.End ℂ V) (K : Subgroup G) (P : Module.End ℂ V) : Prop where
  fix : ∀ x, ∀ k ∈ K, ρ k (P x) = P x
  self : ∀ x, (∀ k ∈ K, ρ k x = x) → P x = x
  tr : ∀ x, ∀ k ∈ K, P (ρ k x) = P x
  pair : ∀ x y, ∃ (ι : Type) (_ : Fintype ι) (k : ι → G) (c : ℂ), (∀ i, k i ∈ K) ∧
    P x = c • ∑ i, ρ (k i) x ∧ P y = c • ∑ i, ρ (k i) y
variable {ρ : G →* Module.End ℂ V} {K : Subgroup G} {P : Module.End ℂ V}
theorem IsAvg.mem (h : IsAvg ρ K P) (S : Submodule ℂ V) (hS : ∀ k ∈ K, ∀ x ∈ S, ρ k x ∈ S) {x : V}
    (hx : x ∈ S) : P x ∈ S := by
  obtain ⟨ι, _, k, c, hk, e1, -⟩ := h.pair x x
  rw [e1]
  exact S.smul_mem _ (S.sum_mem fun i _ => hS _ (hk i) x hx)
theorem IsAvg.comm (h : IsAvg ρ K P) (T : Module.End ℂ V) (hT : ∀ k ∈ K, ∀ x, T (ρ k x) = ρ k (T x)) (x : V) :
    P (T x) = T (P x) := by
  obtain ⟨ι, _, k, c, hk, e1, e2⟩ := h.pair x (T x)
  rw [e1, e2, map_smul, map_sum]
  simp only [hT _ (hk _)]
end Avg
structure Irr (ρ : G →* Module.End ℂ V) (S : Submodule ℂ V) : Prop where
  stab : ∀ g, ∀ x ∈ S, ρ g x ∈ S
  simple : ∀ T ≤ S, (∀ g, ∀ x ∈ T, ρ g x ∈ T) → T = ⊥ ∨ T = S
structure IsGraph (ρ : G →* Module.End ℂ V) (H : Subgroup G) (S₁ S₂ : Submodule ℂ V) (X : Submodule ℂ (V × V)) :
    Prop where
  ne : X ≠ ⊥
  mem : ∀ z ∈ X, z.1 ∈ S₁ ∧ z.2 ∈ S₂
  stab : ∀ x ∈ H, ∀ z ∈ X, (ρ x z.1, ρ x z.2) ∈ X
  inj₁ : ∀ u, ((0 : V), u) ∈ X → u = 0
  inj₂ : ∀ u, (u, (0 : V)) ∈ X → u = 0
variable {ρ : G →* Module.End ℂ V}
section Places
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
def locAlg (A B : Subgroup G) : Subalgebra ℂ (Module.End ℂ V) where
  carrier := {d | (∀ y ∈ B, ∀ s, d (ρ y s) = ρ y (d s)) ∧
    ∀ X : Submodule ℂ (V × V), (∀ x ∈ A, ∀ z ∈ X, (ρ x z.1, ρ x z.2) ∈ X) → ∀ z ∈ X, (d z.1, d z.2) ∈ X}
  mul_mem' := fun {a b} ha hb => ⟨fun y hy s => by simp [ha.1 y hy, hb.1 y hy],
    fun X hX z hz => ha.2 X hX _ (hb.2 X hX z hz)⟩
  add_mem' := fun {a b} ha hb => ⟨fun y hy s => by simp [ha.1 y hy, hb.1 y hy],
    fun X hX z hz => X.add_mem (ha.2 X hX z hz) (hb.2 X hX z hz)⟩
  algebraMap_mem' := fun c => ⟨fun y hy s => by simp, fun X hX z hz => X.smul_mem c hz⟩
def fixAlg : Subalgebra ℂ (Module.End ℂ V) where
  carrier := {d | ∀ f, (∀ k ∈ J, ρ k f = f) → ∀ k ∈ J, ρ k (d f) = d f}
  mul_mem' := fun {a b} ha hb f hf => ha _ (hb f hf)
  add_mem' := fun {a b} ha hb f hf k hk => by simp [ha f hf k hk, hb f hf k hk]
  algebraMap_mem' := fun c f hf k hk => by simp [hf k hk]
def fixIn (S : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | x ∈ S ∧ ∀ k ∈ J, ρ k x = x}
  add_mem' := fun {x y} hx hy => ⟨S.add_mem hx.1 hy.1, fun k hk => by rw [map_add, hx.2 k hk, hy.2 k hk]⟩
  zero_mem' := ⟨S.zero_mem, fun k _ => map_zero _⟩
  smul_mem' := fun c x hx => ⟨S.smul_mem c hx.1, fun k hk => by rw [map_smul, hx.2 k hk]⟩
structure PlaceSys : Prop where
  comm : ∀ v, ∀ x ∈ Gv v, ∀ y ∈ Gc v, x * y = y * x
  le : ∀ v w, v ≠ w → Gv w ≤ Gc v
  dec : ∀ v g, ∃ x ∈ Gv v, ∃ y ∈ Gc v, g = x * y
  decJ : ∀ v, ∀ k ∈ J, ∃ x ∈ Gv v ⊓ J, ∃ y ∈ Gc v ⊓ J, k = x * y
  ind : ∀ p : G → Prop, (∀ k ∈ J, p k) → (∀ v, ∀ x ∈ Gv v, ∀ y ∈ Gc v, p y → p (x * y)) → ∀ g, p g
variable {ρ Gv Gc J}
end Places
section Sub
def res (ρ : G →* Module.End ℂ V) (C : Submodule ℂ V) (hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C) : G →* Module.End ℂ C where
  toFun g := (ρ g).restrict (hC g)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
variable {C : Submodule ℂ V} {hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C}
theorem Irr.res {S : Submodule ℂ V} (h : Irr ρ S) (hS : S ≤ C) : Irr (res ρ C hC) (S.comap C.subtype) where
  stab := fun g x hx => h.stab g _ hx
  simple := fun T hT hst => by
    rcases h.simple (T.map C.subtype) (by rintro _ ⟨x, hx, rfl⟩; exact hT hx)
      (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hst g x hx, rfl⟩) with e | e
    · left
      rw [← Submodule.comap_map_eq_of_injective C.injective_subtype T, e, Submodule.comap_bot, Submodule.ker_subtype]
    · right
      rw [← e, Submodule.comap_map_eq_of_injective C.injective_subtype]
theorem IsGraph.res {H : Subgroup G} {S₁ S₂ : Submodule ℂ V} {X : Submodule ℂ (V × V)} (h : IsGraph ρ H S₁ S₂ X)
    (h₁ : S₁ ≤ C) (h₂ : S₂ ≤ C) :
    IsGraph (res ρ C hC) H (S₁.comap C.subtype) (S₂.comap C.subtype) (X.comap (C.subtype.prodMap C.subtype)) where
  ne := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne
    refine (Submodule.ne_bot_iff _).2 ⟨(⟨z.1, h₁ (h.mem z hz).1⟩, ⟨z.2, h₂ (h.mem z hz).2⟩), hz, fun e => hz0 ?_⟩
    exact Prod.ext (congrArg (fun p : C × C => (p.1 : V)) e) (congrArg (fun p : C × C => (p.2 : V)) e)
  mem := fun z hz => h.mem _ hz
  stab := fun x hx z hz => h.stab x hx _ hz
  inj₁ := fun u hu => Subtype.ext (h.inj₁ _ hu)
  inj₂ := fun u hu => Subtype.ext (h.inj₂ _ hu)
end Sub
end GlobalTheory.HeckeIso


