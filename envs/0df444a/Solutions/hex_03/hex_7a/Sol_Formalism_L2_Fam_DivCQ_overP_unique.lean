-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.overP_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:42.89178+00:00
-- url     : https://prove2.me/submissions/3142f1ab-7453-42f8-97bc-5cfe0a5cc728

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (h1 : OverP D.host p w) (h2 : OverP D.host q w) : p = q := by
  by_contra hne
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, hab⟩ := hc
  have h1' : (1 : 𝓞 D.host.E) ∈ w.asIdeal := by
    have e : ((a : ℤ) : 𝓞 D.host.E) * ((p : ℕ) : 𝓞 D.host.E) + ((b : ℤ) : 𝓞 D.host.E) * ((q : ℕ) : 𝓞 D.host.E) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 D.host.E) hab
      push_cast at this
      exact this
    rw [← e]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h1) (w.asIdeal.mul_mem_left _ h2)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1')
end Formalism.L2.Fam.DivCQ
