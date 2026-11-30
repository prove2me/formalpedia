-- Prove2me | solution 1 for NRR.IsPrimeEquivariant.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:36.992168+00:00
-- url     : https://prove2.me/submissions/fed4078a-7af4-4669-b21a-7d451dcb8ed5

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
namespace NRR
namespace IsPrimeEquivariant
theorem _root_.solution
    [MulAction (PrimeSymmetry hp) X]
    [MulAction (PrimeSymmetry hp) Y]
    [MulAction (PrimeSymmetry hp) Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsPrimeEquivariant (hp := hp) g)
    (hf : IsPrimeEquivariant (hp := hp) f) :
    IsPrimeEquivariant (hp := hp) (g ∘ f) := by
  intro a x
  change g (f (a • x)) = a • g (f x)
  rw [hf a x, hg a (f x)]
end IsPrimeEquivariant
end NRR
