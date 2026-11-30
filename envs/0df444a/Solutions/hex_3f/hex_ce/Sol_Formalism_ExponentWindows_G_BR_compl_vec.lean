-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.compl_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:13.487616+00:00
-- url     : https://prove2.me/submissions/a5e6db5c-b28d-4c84-87ae-161e69d84d53

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution {ρ : PowerSeries O →+* PowerSeries Ks} {p : PowerSeries O}
    (hC : ∀ (k : ℕ) (a : PowerSeries O), PowerSeries.X ^ k ∣ ρ a →
      ∃ (N : ℕ) (z : PowerSeries O), PowerSeries.C (ϖ ^ N) * a = p ^ k * z)
    (m : ℕ) (y : Fin r → PowerSeries O) (h : ∀ k, PowerSeries.X ^ m ∣ ρ (y k)) :
    ∃ (N : ℕ) (z : Fin r → PowerSeries O), PowerSeries.C (ϖ ^ N) • y = p ^ m • z := by
  choose N z hz using fun k => hC m (y k) (h k)
  refine ⟨Finset.univ.sup N, fun k => PowerSeries.C (ϖ ^ (Finset.univ.sup N - N k)) * z k, ?_⟩
  funext k
  have hle : N k ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ k)
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ϖ ^ Finset.univ.sup N = ϖ ^ (Finset.univ.sup N - N k) * ϖ ^ N k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [this, map_mul, mul_assoc, hz k]
  ring
end Formalism.ExponentWindows.G.BR
