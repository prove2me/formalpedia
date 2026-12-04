-- Prove2me | Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:41:26.405609+00:00
-- url     : https://prove2.me/theorems/636b26e3-9174-5d1e-a137-b36f34554b2b
-- title:
--   Rows Eq Of Stabilizer Conjugate Lattices
-- statement:
--   Definitions and structural lemmas for Rows Eq Of Stabilizer Conjugate Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.Uniq
section Gen
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) {r : ℕ}
def mix (c d : Fin r → V) : V →ₗ[K] V := ∑ a, (h (c a)).smulRight (d a)
def P (e c : Fin r → V) : V →ₗ[K] V := LinearMap.id - mix h c e
variable {h}
end Gen
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Gen2
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ}
variable (h) in

def pi (e f : Fin r → V) : V →ₗ[K] V := LinearMap.id - mix h f e - mix h e f
end Gen2
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Gam
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}
variable (h e fY f1 f2 W) in

def gam (hcod : ∀ v, P h e fY (pi h e f1 v) ∈ W) (g : W ≃ₗ[K] W) : V →ₗ[K] V :=
  mix h f1 e + mix h e f2 +
    (P h e f2 ∘ₗ W.subtype ∘ₗ g.toLinearMap ∘ₗ LinearMap.codRestrict W (P h e fY ∘ₗ pi h e f1) hcod)
end Gam
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Gam2
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}
end Gam2
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Spec
variable {D : D7}
end Spec
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Spec2
variable {D : D7}
end Spec2
end GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb.Uniq
section Spec3
variable {D : D7}
end Spec3
end GlobalTheory.RowsOrb.Uniq


