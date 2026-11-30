-- Prove2me | Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
-- name    : Development_EtaleCohomology_WeilConjectures_ContinCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:56.613909+00:00
-- url     : https://prove2.me/theorems/4dc6f6d0-0b78-5780-a5b7-ce649cd8e0fc
-- title:
--   Contin Cut
-- statement:
--   Definitions and structural lemmas for Contin Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/ContinCut.lean

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
namespace LateralTheory.EWeil.ContinCut
universe u v
def Chev : Prop := ∀ (l : ℕ) [Fact l.Prime] (M : Type u) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M]
  (K : ℕ → Submodule ℤ_[l] M), Antitone K → (∀ x, (∀ k, x ∈ K k) → x = 0) →
  ∀ N : ℕ, ∃ k, ∀ y ∈ K k, ∃ z : M, y = (l : ℤ_[l]) ^ N • z
def AbsCont : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type u) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M] (ρ : Representation ℤ_[l] G M)
  (K : ℕ → Submodule ℤ_[l] M), Antitone K → (∀ x, (∀ k, x ∈ K k) → x = 0) →
  (∀ (x : M) (k : ℕ), IsOpen {g : G | ρ g x - x ∈ K k}) →
  ∀ (φ : M →ₗ[ℤ_[l]] ℚ_[l]) (x : M), Continuous fun g => φ (ρ g x)
def Stab : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K], (l : K) ≠ 0 →
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K), IsProper p → ∀ (n : ℤ) (x : Hl l (sch.obj (geom (AlgebraicClosure K) p)) n 0)
    (k : ℕ), IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K |
      (galHl l (AlgebraicClosure K) p n 0 σ x).1 k = x.1 k}
def FinGen : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K], (l : K) ≠ 0 →
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K), IsProper p → ∀ n : ℤ,
    Module.Finite ℤ_[l] (Hl l (sch.obj (geom (AlgebraicClosure K) p)) n 0)
def evk (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) (k : ℕ) : Hl l E n i →ₗ[ℤ_[l]] HtL l k E n i :=
  (LinearMap.proj (R := ℤ_[l]) (φ := fun k => HtL l k E n i) k).comp (HlSub l E n i).subtype
end LateralTheory.EWeil.ContinCut


