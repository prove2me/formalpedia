-- Prove2me | Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:19.196254+00:00
-- url     : https://prove2.me/theorems/7ca448ea-3c97-5683-9b88-1b2733ac6d10
-- title:
--   Exists Derivation Tower Level Algebra Prescribed
-- statement:
--   Definitions and structural lemmas for Exists Derivation Tower Level Algebra Prescribed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
namespace GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
section Gen
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
def sqEv (z q : S) (μ ν : M) : Polynomial (Polynomial A) →+* TrivSqZeroExt S M :=
  eval₂RingHom (eval₂RingHom ((inlHom S M).comp (algebraMap A S)) (inl z + inr μ)) (inl q + inr ν)
def ev2 (z q : S) : Polynomial (Polynomial A) →+* S :=
  eval₂RingHom (eval₂RingHom (algebraMap A S) z) q
end Gen
end LevDer
end GlobalTheory.AlmostEt
noncomputable section
namespace GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
section Gen2
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
end Gen2
end LevDer
end GlobalTheory.AlmostEt
noncomputable section
namespace GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
abbrev ev (T : Tower p Ω) (n : ℕ) :
    Polynomial (Polynomial (O0 p)) →+* integralClosure (O0 p) Ω :=
  ev2 (zS T n) (qS T n)
theorem zS_prim (T : Tower p Ω) (n : ℕ) : IsPrimitiveRoot (zS T n) (p ^ n) :=
  IsPrimitiveRoot.of_map_of_injective (f := (integralClosure (O0 p) Ω).val.toRingHom)
    (T.prim n) Subtype.val_injective
theorem qS_pow (T : Tower p Ω) (n : ℕ) :
    qS T n ^ p ^ n = algebraMap (O0 p) (integralClosure (O0 p) Ω) (qO p) :=
  Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact GlobalTheory.AlmostEt.qq_pow T n)
theorem aeval_cyc (T : Tower p Ω) (n : ℕ) :
    eval₂ (algebraMap (O0 p) (integralClosure (O0 p) Ω)) (zS T n) (cyclotomic (p ^ n) (O0 p)) = 0 := by
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have := (zS_prim T n).isRoot_cyclotomic hpos
  rw [eval₂_eq_eval_map, map_cyclotomic]
  exact this
theorem le_ker_ev (T : Tower p Ω) (n : ℕ) : towerIdeal p n ≤ RingHom.ker (ev T n) := by
  rw [towerIdeal, Ideal.span_le]
  rintro b (rfl | rfl)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, ev, ev2, coe_eval₂RingHom, eval₂_C]
    exact aeval_cyc T n
  · simp only [SetLike.mem_coe, RingHom.mem_ker, ev, ev2, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow,
      eval₂_C, qS_pow, sub_self]
def kap (T : Tower p Ω) (n : ℕ) : On p n →+* integralClosure (O0 p) Ω :=
  Ideal.Quotient.lift _ (ev T n) (le_ker_ev T n)
end LevDer
end GlobalTheory.AlmostEt
namespace GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
end LevDer
end GlobalTheory.AlmostEt


