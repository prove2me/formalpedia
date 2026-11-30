-- Prove2me | Definitions.hex_0b.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_AdditionAdditionRing
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_AdditionAdditionRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T07:57:40.631078+00:00
-- url     : https://prove2.me/theorems/0ba84baf-a5da-5110-a78b-f175ba410d8e
-- title:
--   Addition Addition Ring
-- statement:
--   Definitions and structural lemmas for Addition Addition Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/AdditionAdditionRing.lean

import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
namespace Formalism.L2.Th1.A
namespace PlusR
abbrev P7 : Type := MvPolynomial (Fin 7) ℤ
abbrev dX : P7 := MvPolynomial.X 3 - MvPolynomial.X 5
abbrev Univ : Type := Localization.Away dX
theorem dX_ne_zero : dX ≠ 0 :=
  sub_ne_zero.mpr fun h => absurd (MvPolynomial.X_injective h) (by decide)
theorem powers_le : Submonoid.powers dX ≤ nonZeroDivisors P7 :=
  powers_le_nonZeroDivisors_of_noZeroDivisors dX_ne_zero
instance : IsDomain Univ := IsLocalization.isDomain_localization powers_le
instance : CharZero Univ :=
  charZero_of_injective_algebraMap (IsLocalization.injective Univ powers_le)
def v (i : Fin 7) : Univ := algebraMap P7 Univ (MvPolynomial.X i)
def T : Univ := IsLocalization.Away.invSelf dX
def e (x y : Univ) : Univ := y ^ 2 + v 0 * x * y + v 2 * y - x ^ 3 - v 1 * x ^ 2
def WU : WeierstrassCurve Univ :=
  ⟨v 0, v 1, v 2, T * (e (v 3) (v 4) - e (v 5) (v 6)),
    e (v 3) (v 4) - T * (e (v 3) (v 4) - e (v 5) (v 6)) * v 3⟩
end PlusR
end Formalism.L2.Th1.A


