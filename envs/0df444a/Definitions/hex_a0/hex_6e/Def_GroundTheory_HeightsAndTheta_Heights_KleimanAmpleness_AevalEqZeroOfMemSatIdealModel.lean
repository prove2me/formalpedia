-- Prove2me | Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:55:38.975504+00:00
-- url     : https://prove2.me/theorems/a06e9c0d-32f3-57f1-8b47-abfed099b706
-- title:
--   Aeval Eq Zero Of Mem Sat Ideal Model
-- statement:
--   Definitions and structural lemmas for Aeval Eq Zero Of Mem Sat Ideal Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver mIdealOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
section Objects
variable (S : Type) [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω]
def dehom (y : (Σ k, ι k) → Ω) (J : Ideal (MRingOver S ι)) (d : ∀ k, ι k) : Set Ω :=
  {u | ∃ (g : MRingOver S ι) (a : K → ℕ), g ∈ J ∧ IsMultiHomog g a ∧
    u = aeval y g * ∏ k, y ⟨k, d k⟩ ^ (-(a k : ℤ))}
def satIdeal (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) (J : Ideal (MRingOver S ι)) :
    Ideal (Kleiman.Poly S N) :=
  Ideal.span {f | ∃ n : ℕ, f.IsHomogeneous n ∧ ∀ i, baseVec y k₀ e i ≠ 0 → ∀ d : ∀ k, ι k,
    (∀ k, y ⟨k, d k⟩ ≠ 0) → aeval (fun j => baseVec y k₀ e j / baseVec y k₀ e i) f ∈
      Submodule.span (overRing (S := S) y k₀ e d i) (dehom S y J d)}
end Objects
section Facts
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
  {J : Ideal (MRingOver S ι)}
end Facts
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


