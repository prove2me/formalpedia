-- Prove2me | Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
-- name    : Formalism_LocalToGlobal_InertKernelTheory_StatementCc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:46:41.093437+00:00
-- url     : https://prove2.me/theorems/86a46140-e366-419f-a777-5f0450aa7df2
-- title:
--   Statement Cc
-- statement:
--   Definitions and structural lemmas for Statement Cc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/StatementCc.lean

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
namespace Formalism.L2.KerInert
open Formalism.MainNotions
def CcPrime : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (p : ℕ) [Fact p.Prime], jacobiSym (-(D.host.d : ℤ)) p = -1 →
      ∃ (cc' : Ideal (𝓞 D.host.K)) (δ' : ℂ), TaylorLogMetric.IsCurveIdeal D cc' ∧ TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc' δ' ∧
        Nat.Coprime (Ideal.absNorm cc') p ∧ TaylorLogMetric.lamOf D cc δ = TaylorLogMetric.lamOf D cc' δ'
def CcPrimeReduce : Prop :=
  ∀ (D : D7) (Q : AddSubgroup ℂ → Prop) (p : ℕ) [Fact p.Prime], jacobiSym (-(D.host.d : ℤ)) p = -1 →
    (∀ (cc' : Ideal (𝓞 D.host.K)) (δ' : ℂ), TaylorLogMetric.IsCurveIdeal D cc' → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc' δ' →
        Nat.Coprime (Ideal.absNorm cc') p → Q (TaylorLogMetric.lamOf D cc' δ')) →
      ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → Q (TaylorLogMetric.lamOf D cc δ)
end Formalism.L2.KerInert


