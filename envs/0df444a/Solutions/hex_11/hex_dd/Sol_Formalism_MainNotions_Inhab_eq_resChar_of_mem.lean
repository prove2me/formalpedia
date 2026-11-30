-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.eq_resChar_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:52:24.482143+00:00
-- url     : https://prove2.me/submissions/88def90d-9cab-4d46-9df1-ae985f1cf19c

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (w : D.what₂.places.Pl) (p : ℕ) (hp : p.Prime)
    (h : (p : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal) : D.what₂.places.resChar w = p := by
  by_contra hne
  have hl := resChar_mem D w
  have hcop : Nat.Coprime (D.what₂.places.resChar w) p :=
    (Nat.coprime_primes (D.what₂.places.resChar_prime w) hp).2 hne
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : ((u : 𝓞 D.what₂.LL) * ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) +
      (v : 𝓞 D.what₂.LL) * (p : 𝓞 D.what₂.LL)) ∈ (D.plEq w).asIdeal :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ h)
  have h2 : ((u : 𝓞 D.what₂.LL) * ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) +
      (v : 𝓞 D.what₂.LL) * (p : 𝓞 D.what₂.LL)) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 D.what₂.LL) huv
    push_cast at this
    exact this
  rw [h2] at h1
  exact (D.plEq w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
end Formalism.MainNotions.Inhab
