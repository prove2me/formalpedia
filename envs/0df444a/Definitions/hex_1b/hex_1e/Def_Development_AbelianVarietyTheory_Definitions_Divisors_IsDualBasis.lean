-- Prove2me | Definitions.hex_1b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDualBasis
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsDualBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:31.816626+00:00
-- url     : https://prove2.me/theorems/1b1e9c08-1ae1-5d6d-8780-d78e62cf702e
-- title:
--   Is Dual Basis
-- statement:
--   Definitions and structural lemmas for Is Dual Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsDualBasis.lean

import Mathlib
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProdFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PD
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
  [AddCommGroup E''] [Module k E'']
def diagL : ι → ι ×ₗ ι := fun i => toLex (i, i)
def cupμ (μ : E →ₗ[k] E' →ₗ[k] E'') (x : Finset ι → E) (y : Finset ι → E') : Finset ι → E'' :=
  pullIdx diagL (crossC μ x y)
def IsDualBasis [Fintype ι] (β : E →ₗ[k] E' →ₗ[k] k) (A : Finset ι → Submodule k E) (A' : Finset ι → Submodule k E') (N : ℤ)
    {m : ℕ} (p : Fin m → ℤ) (e : Fin m → Finset ι → E) (f : Fin m → Finset ι → E') : Prop :=
  (∀ i, e i ∈ (cech A).Z (p i) ∧ f i ∈ (cech A').Z (N - p i)) ∧
  (∀ i j, cupPair β (e i) (f j) = if i = j then 1 else 0) ∧
  ∀ (q : ℤ), ∀ x ∈ (cech A).Z q, ∃ c : Fin m → k, x - ∑ i ∈ Finset.univ.filter (fun i => p i = q), c i • e i ∈ (cech A).B q
def diagC {m : ℕ} (μ : E' →ₗ[k] E →ₗ[k] E'') (e : Fin m → Finset ι → E) (f : Fin m → Finset ι → E') : Finset (ι ×ₗ ι) → E'' :=
  ∑ i, crossC μ (f i) (e i)
end GlobalTheory.PD


