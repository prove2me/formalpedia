-- Prove2me | solution 1 for NagataFactoriality.prime_of_irreducible_of_dvd_mem_primeGenerated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:01:10.361287+00:00
-- url     : https://prove2.me/submissions/9b70844c-7f7d-4ceb-b0cc-9ebccffb440b

import Definitions.hex_dc.hex_21.Def_NagataFactoriality_Localization_Properties
import Definitions.hex_b1.hex_ed.Def_NagataFactoriality_Localization_IsLocalization
import Definitions.hex_38.hex_4e.Def_NagataFactoriality_Basic_UFD
import Definitions.hex_05.hex_74.Def_NagataFactoriality_Nagata_Lemmas
import Theorems.hex_3b.hex_8c.Thm_NagataFactoriality_prime_of_irreducible_of_dvd_prime_factors

set_option autoImplicit false
open NagataFactoriality
namespace NagataFactoriality
theorem _root_.solution {α : Type*} [CommRing α] [IsDomain α]
    {S : Submonoid α} (hS : PrimeGenerated S) {p s : α}
    (hp : Irreducible p) (hs : s ∈ S) (hdiv : p ∣ s) : Prime p := by
  rcases hS s hs with ⟨f, hf, hprod⟩
  rw [← hprod] at hdiv
  exact prime_of_irreducible_of_dvd_prime_factors (fun q hq => (hf q hq).2) hp hdiv
end NagataFactoriality
