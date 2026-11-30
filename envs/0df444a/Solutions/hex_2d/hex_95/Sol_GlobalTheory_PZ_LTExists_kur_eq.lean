-- Prove2me | solution 1 for GlobalTheory.PZ.LTExists.kur_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:08:14.013257+00:00
-- url     : https://prove2.me/submissions/852abcea-0913-40e3-ba48-b2add71fa177

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_f0.hex_7a.Thm_GroundTheory_LocalField_mem_unramifiedRoots_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] omTop omExt
variable {l}
namespace GlobalTheory.PZ.LTExists
theorem _root_.solution : MaximalUnramifiedExtension l = maximalUnramifiedExtension ℚ_[l] (Om l) := by
  have hl : l.Prime := Fact.out
  haveI : CharP 𝓀[ℚ_[l]] l := by
    rw [CharP.charP_iff_prime_eq_zero hl, ← map_natCast (IsLocalRing.residue 𝒪[ℚ_[l]]),
      IsLocalRing.residue_eq_zero_iff]
    exact (GroundTheory.LocalField.Padic.irreducible_natCast_integer l).not_isUnit
  rw [maximalUnramifiedExtension_eq_adjoin, MaximalUnramifiedExtension]
  congr 1
  ext x
  rw [mem_unramifiedRoots_iff]
  refine exists_congr fun m => ?_
  rw [Ne, CharP.cast_eq_zero_iff _ l]
  exact ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero (by rintro rfl; exact h.1 (dvd_zero l)), h⟩⟩
end GlobalTheory.PZ.LTExists
