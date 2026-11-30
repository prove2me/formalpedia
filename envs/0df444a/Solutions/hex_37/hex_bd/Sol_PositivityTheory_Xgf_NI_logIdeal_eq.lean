-- Prove2me | solution 1 for PositivityTheory.Xgf.NI.logIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:29:23.872176+00:00
-- url     : https://prove2.me/submissions/2bc92eff-496a-428c-a47a-aac95417816b

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NI
namespace PositivityTheory.Xgf.NI
theorem _root_.solution {E : Type} [Field E] [NumberField E] {p : Nat.Primes} (j : 𝓞 E →+* ℂ_[p]) (I : Ideal (𝓞 E))
    {a : 𝓞 E} (ha : a ∈ I) (h : ∀ b ∈ I, ‖j b‖ ≤ ‖j a‖) : logIdeal j I = Real.log ‖j a‖ := by
  unfold logIdeal
  congr 1
  exact le_antisymm (ciSup_le fun x => h x.1 x.2)
    (le_ciSup (f := fun x : I => ‖j (x : 𝓞 E)‖) ⟨‖j a‖, by rintro _ ⟨x, rfl⟩; exact h x.1 x.2⟩ ⟨a, ha⟩)
end PositivityTheory.Xgf.NI
