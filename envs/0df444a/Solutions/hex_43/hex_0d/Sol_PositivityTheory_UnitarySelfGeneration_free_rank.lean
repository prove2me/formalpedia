-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.free_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:45:26.178413+00:00
-- url     : https://prove2.me/submissions/3d9b168d-a3ea-4e89-a66d-bfb7978f3578

import Mathlib
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
attribute [local instance] Algebra.TensorProduct.rightAlgebra
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (B K L : Type) [CommRing B] [IsDomain B] [Field K] [Algebra B K] [AddCommGroup L] [Module B L]
    [Module.Finite B L] [Module.Projective B L] : Module.finrank K (K ⊗[B] L) = Module.finrank B L := by
  haveI : Module.Flat B L := Module.Flat.of_projective
  haveI : Module.Free K (K ⊗[B] L) := Module.Free.of_divisionRing K _
  have hstalk : ∀ q : PrimeSpectrum B, Module.rankAtStalk L q = Module.finrank B L := by
    intro q
    have hle := Ideal.primeCompl_le_nonZeroDivisors q.asIdeal
    show Module.finrank (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl L) = _
    rw [IsLocalization.finrank_eq (Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl hle,
      IsLocalizedModule.finrank_eq q.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap q.asIdeal.primeCompl L) hle]
  have hK := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := K ⊗[B] L))
    (IsLocalRing.closedPoint K)
  rw [Module.rankAtStalk_baseChange, hstalk] at hK
  simp only [Pi.natCast_apply, Nat.cast_id] at hK
  exact hK.symm
end PositivityTheory.UnitarySelfGeneration
