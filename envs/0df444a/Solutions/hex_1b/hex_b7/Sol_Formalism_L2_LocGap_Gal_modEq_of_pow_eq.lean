-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.modEq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:37.699828+00:00
-- url     : https://prove2.me/submissions/6f987228-b2b3-4dd0-b59d-d4a141d14e46

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution {k : ℕ} (hk : 0 < k) {ζ : Om l} (hz : IsPrimitiveRoot ζ k) {a b : ℕ}
    (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD k] := by
  obtain ⟨U, rfl⟩ := hz.isUnit hk.ne'
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, ← orderOf_units, ← hz.eq_orderOf] at h
  exact h
end Formalism.L2.LocGap.Gal
