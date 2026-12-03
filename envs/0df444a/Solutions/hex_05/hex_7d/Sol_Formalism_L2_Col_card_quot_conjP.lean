-- Prove2me | solution 1 for Formalism.L2.Col.card_quot_conjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:07.675804+00:00
-- url     : https://prove2.me/submissions/93cd580f-5c12-43a2-944a-b1f9a4b34fba

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) :
    Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) = Nat.card (𝓞 E ⧸ P.asIdeal) := by
  have surj : Function.Surjective (cO E) := fun r => ⟨cO E r, cO_cO r⟩
  have inj : Function.Injective (cO E) := fun a b h => by
    rw [← cO_cO a, h, cO_cO]
  exact Nat.card_congr (Ideal.quotientEquiv (conjPrime₂ P).asIdeal P.asIdeal
    (RingEquiv.ofBijective (cO E) ⟨inj, surj⟩)
    (Ideal.map_comap_of_surjective (cO E) surj P.asIdeal).symm).toEquiv
end Formalism.L2.Col
