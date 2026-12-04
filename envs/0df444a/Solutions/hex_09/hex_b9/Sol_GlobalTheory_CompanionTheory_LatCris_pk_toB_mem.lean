-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCris.pk_toB_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:04.884018+00:00
-- url     : https://prove2.me/submissions/30c9913e-90ba-4e33-9d77-94f8372e8d51

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Theorems.hex_0c.hex_7f.Thm_GlobalTheory_CompanionTheory_LatCris_map_adjoin_mem
import Theorems.hex_33.hex_88.Thm_GlobalTheory_CompanionTheory_LatCris_mem_adjoin_dpow
import Theorems.hex_2e.hex_fa.Thm_GlobalTheory_CompanionTheory_LatCris_factorial_mul_dpow_xi
import Theorems.hex_d8.hex_38.Thm_GlobalTheory_CompanionTheory_LatCris_pk_toB_algebraMap
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
variable (l : ℕ) [Fact l.Prime]
local notation "𝔸" => Localization.Away (l : AInf ℂ_[l] l)
set_option maxHeartbeats 400000
namespace GlobalTheory.CompanionTheory.LatCris
theorem _root_.solution (k M : ℕ) {s : 𝔸} (hs : s ∈ ACris.ACrisZero ℂ_[l] l) :
    pk l k (toBDeRhamPlus (normInteger ℂ_[l]) l s) ∈ sub (fk l k) (xi0 l) l M :=
  map_adjoin_mem (W := AInf ℂ_[l] l) (A := 𝔸) (B := BdRp l) (C := Bk l k)
    (toBDeRhamPlus (normInteger ℂ_[l]) l) (pk l k) (fk l k) (pk_toB_algebraMap l k) (xi0 l)
    (Fact.out : l.Prime).ne_zero M (fun n => ACris.dpow n (xi0 l))
    (factorial_mul_dpow_xi l) (mem_adjoin_dpow l hs)
end GlobalTheory.CompanionTheory.LatCris
