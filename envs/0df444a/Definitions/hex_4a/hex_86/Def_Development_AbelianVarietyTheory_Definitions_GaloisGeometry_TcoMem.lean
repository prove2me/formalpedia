-- Prove2me | Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:34.04358+00:00
-- url     : https://prove2.me/theorems/4a863daf-74f7-524b-b382-bc188d41e848
-- title:
--   Tco Mem
-- statement:
--   Definitions and structural lemmas for Tco Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TcoMem.lean

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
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
open KaehlerDifferential GlobalTheory.CechDR
namespace GlobalTheory.PD
variable (k K : Type) [Field k] [Field K] [Algebra k K] {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  {d : ℕ} (x : Fin (d + 1) → F)
theorem tco_mem (j : Fin d) : algebraMap F K (x j.succ / x 0) ∈ rB k K x {0} := by
  have hA : x j.succ / x 0 ∈ rA k x {0} := by
    unfold rA
    exact Algebra.subset_adjoin ⟨0, Finset.mem_singleton_self 0, j.succ, rfl⟩
  unfold rB
  rw [Subalgebra.mem_restrictScalars]
  exact isIntegral_algebraMap (R := rA k x {0}) (A := K) (x := ⟨_, hA⟩)
def fib : Type := {e : rB k K x {0} →ₐ[k] k // ∀ j, e ⟨_, tco_mem k K x j⟩ = 0}
def locCoch (h : K) : Finset (Fin (d + 1)) → DR k K := fun s => if s = Finset.univ then h • vol0 k K x else 0
end GlobalTheory.PD


