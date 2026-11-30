-- Prove2me | Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:08.240752+00:00
-- url     : https://prove2.me/theorems/285afaeb-d7c6-570d-aa4b-c03d3c9aa013
-- title:
--   Comp P
-- statement:
--   Definitions and structural lemmas for Comp P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/CompP.lean

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
namespace PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def PhiP : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    ∃ Φ Φ' : (Sp k n → ℂ) →ₗ[ℂ] (Sp k n → ℂ),
      (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), Φ f ∈ supportedIn (Set.univ : Set (Sp k n))) ∧
      (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), Φ' f ∈ supportedIn (Set.univ : Set (Sp k n))) ∧
      (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ∀ y, (∀ p ∈ Fib Z y, f p = 0) → ∀ p ∈ Fib Z y, Φ f p = 0) ∧
      (∀ g ∈ Gz Z, ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ∀ p ∈ Bz Z ×ˢ Set.univ,
        Φ (fun q => f (act g q)) p = Φ f (act g p)) ∧
      (∀ f ∈ supportedIn (UU : Set (Sp k n)), Φ f ∈ supportedIn (UU : Set (Sp k n))) ∧
      (∀ f ∈ supportedIn (UU : Set (Sp k n)), Φ' f ∈ supportedIn (UU : Set (Sp k n))) ∧
      (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ∀ p ∈ Bz Z ×ˢ Set.univ, Φ (Φ' f) p = f p) ∧
      (∀ (t : kˣ), ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ∀ p ∈ Bz Z ×ˢ Set.univ,
        Φ f (sig Z t p) = ((((nabs k t)⁻¹ ^ dB0 Z : ℝ)) : ℂ) * Φ (fun q => f (sig Z t⁻¹ q)) p)
def CompP : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    (∀ (t : kˣ), ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), (fun q => f (sig Z t q)) ∈ supportedIn (Set.univ : Set (Sp k n))) ∧
    (∀ (g : GL (Fin n) k), ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), (fun q => f (act g q)) ∈ supportedIn (Set.univ : Set (Sp k n))) ∧
    (∀ (t : kˣ) p, p ∈ Bz Z ×ˢ Set.univ → sig Z t p ∈ Bz Z ×ˢ Set.univ) ∧
    (∀ g ∈ Gz Z, ∀ p, p ∈ Bz Z ×ˢ Set.univ → act g p ∈ Bz Z ×ˢ Set.univ)
end PositivityTheory.RgUd.T.Nil.Four


