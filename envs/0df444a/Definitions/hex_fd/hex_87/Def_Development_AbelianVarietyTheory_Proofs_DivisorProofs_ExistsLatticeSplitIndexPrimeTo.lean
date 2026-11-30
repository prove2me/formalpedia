-- Prove2me | Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:05:15.506253+00:00
-- url     : https://prove2.me/theorems/fd87aa89-7dd0-51a7-a220-f1d8683c24d8
-- title:
--   Exists Lattice Split Index Prime To
-- statement:
--   Definitions and structural lemmas for Exists Lattice Split Index Prime To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
namespace GlobalTheory.LatSplitPrime
section Real
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
noncomputable def sesqC (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (FD.hermC τ G)
    (fun x y z => by simp [FD.hermC, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [FD.hermC, Finset.mul_sum, mul_assoc])
    (fun x y z => by simp [FD.hermC, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [FD.hermC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
end Real
section Abstract
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {σ : O →+* O} (h : M →ₗ[O] M →ₛₗ[σ] O)
def perp {k : ℕ} (v : Fin k → M) : Submodule O M where
  carrier := {x | ∀ i, h x (v i) = 0}
  zero_mem' := fun i => by simp
  add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]
  smul_mem' := fun c x hx i => by simp [hx i]
end Abstract
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  {σ : 𝓞 E →+* 𝓞 E} {r : ℕ}
end GlobalTheory.LatSplitPrime


