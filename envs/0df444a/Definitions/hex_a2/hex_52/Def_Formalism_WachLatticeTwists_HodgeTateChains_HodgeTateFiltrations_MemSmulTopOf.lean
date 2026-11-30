-- Prove2me | Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
-- name    : Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T22:40:08.992709+00:00
-- url     : https://prove2.me/theorems/a2523baf-fca5-45f9-8af4-190b5f9b4dbe
-- title:
--   Mem Smul Top Of
-- statement:
--   Definitions and structural lemmas for Mem Smul Top Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MemSmulTopOf.lean

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
section ovr
variable {AA WC : Type} [CommRing AA] [CommRing WC] (ι : AA →+* WC) {r : ℕ}
lemma over_zero : OverSub ι (0 : Matrix (Fin r) (Fin r) WC) :=
  ⟨0, Matrix.map_zero ι (map_zero ι)⟩
lemma over_add {A B : Matrix (Fin r) (Fin r) WC} (hA : OverSub ι A) (hB : OverSub ι B) :
    OverSub ι (A + B) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨a + b, Matrix.map_add ι (map_add ι) a b⟩
lemma over_neg {A : Matrix (Fin r) (Fin r) WC} (hA : OverSub ι A) : OverSub ι (-A) := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨-a, by ext i j; simp⟩
def overGrp : AddSubgroup (Matrix (Fin r) (Fin r) WC) where
  carrier := {M | OverSub ι M}
  zero_mem' := over_zero ι
  add_mem' := fun ha hb => over_add ι ha hb
  neg_mem' := fun ha => over_neg ι ha
end ovr
section vec
variable {As : Type} [CommRing As] {r : ℕ}
end vec
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic


