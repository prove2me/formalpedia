-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_idem_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:14:15.184654+00:00
-- url     : https://prove2.me/submissions/f87eb453-32c3-4d59-a3f9-aefb1d59ced4

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution {S : Type} [CommRing S] {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : ∀ q : PrimeSpectrum S, a ∉ q.asIdeal ↔ b ∉ q.asIdeal) : a = b := by
  have key : ∀ x y : S, IsIdempotentElem x → IsIdempotentElem y →
      (∀ q : PrimeSpectrum S, x ∉ q.asIdeal → y ∉ q.asIdeal) → x = x * y := by
    intro x y hx hy hxy
    have hid : x * (1 - y) * (x * (1 - y)) = x * (1 - y) := by
      linear_combination (1 - y) ^ 2 * hx.eq + x * hy.eq
    have hmem : x * (1 - y) ∈ nilradical S := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro J hJ
      by_cases hxJ : x ∈ J
      · exact J.mul_mem_right _ hxJ
      · have hyJ : y ∉ J := hxy ⟨J, hJ⟩ hxJ
        apply J.mul_mem_left
        have h0 : y * (1 - y) = 0 := by linear_combination -hy.eq
        have h1 : y * (1 - y) ∈ J := by rw [h0]; exact J.zero_mem
        exact (hJ.mem_or_mem h1).resolve_left hyJ
    obtain ⟨n, hn⟩ := mem_nilradical.mp hmem
    have hpow : ∀ k : ℕ, (x * (1 - y)) ^ (k + 1) = x * (1 - y) := by
      intro k
      induction k with
      | zero => rw [zero_add, pow_one]
      | succ k ih => rw [pow_succ, ih, hid]
    have h0 : x * (1 - y) = 0 := by rw [← hpow n, pow_succ, hn, zero_mul]
    linear_combination h0
  calc a = a * b := key a b ha hb (fun q h => (hab q).mp h)
    _ = b * a := mul_comm a b
    _ = b := (key b a hb ha (fun q h => (hab q).mpr h)).symm
end Formalism.L2.Pj.CompSplitPfB
