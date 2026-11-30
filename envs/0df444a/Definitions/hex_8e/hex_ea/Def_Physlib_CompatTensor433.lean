-- Prove2me | Definitions.hex_8e.hex_ea.Def_Physlib_CompatTensor433
-- name    : Physlib_CompatTensor433
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:11:18.361639+00:00
-- url     : https://prove2.me/theorems/8eea58db-7a78-5aae-9692-438be202764e
-- title:
--   Tensor product induction from pure tensors
-- statement:
--   A property of the tensor product follows if it holds for every pure tensor and is closed under addition. The pure tensor of two zeros supplies the zero case.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L135-L149

import Mathlib.LinearAlgebra.TensorProduct.Defs

open scoped TensorProduct

namespace TensorProduct

@[elab_as_elim]
protected theorem physlib_inductionOn {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

end TensorProduct


