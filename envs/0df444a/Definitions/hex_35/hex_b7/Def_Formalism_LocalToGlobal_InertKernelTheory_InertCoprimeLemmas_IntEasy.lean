-- Prove2me | Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:47:07.108557+00:00
-- url     : https://prove2.me/theorems/35b7369f-e349-5a35-83d0-15147595f5e1
-- title:
--   Int Easy
-- statement:
--   Definitions and structural lemmas for Int Easy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
section Comb
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime]
end Comb
section Lin
variable {D : D7} {N N' : ℕ}
variable {p : ℕ} [Fact p.Prime]
end Lin
section Pull
variable {D : D7}
variable {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
theorem ie_tPull_add (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) (x y : VC D N N') :
    tPull D (tor0 D cc δ) γ γ' (x + y) = tPull D (tor0 D cc δ) γ γ' x + tPull D (tor0 D cc δ) γ γ' y := by
  funext τ
  show _ * (Matrix.of (x τ) + Matrix.of (y τ)) * _ = _
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl
def ieTPullHom (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) :
    VC D N N' →+ VC D N N' :=
  AddMonoidHom.mk' (tPull D (tor0 D cc δ) γ γ') (ie_tPull_add cc δ γ γ')
end Pull
section Pair
variable {D : D7} {N N' : ℕ}
end Pair
end Formalism.L2.KerInert


