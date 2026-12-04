-- Prove2me | solution 1 for GlobalTheory.WachRankOne.gam_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:45:55.98175+00:00
-- url     : https://prove2.me/submissions/677096ef-887f-4c24-bbce-d54de18d0bc0

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_2f.hex_47.Thm_GlobalTheory_CycFr_act_nat_X
import Theorems.hex_f5.hex_57.Thm_GlobalTheory_algebraMap_padicInt_OL_injective
import Theorems.hex_2c.hex_65.Thm_GlobalTheory_exists_cyclotomicChar_padicInt_units
import Theorems.hex_11.hex_96.Thm_P2M_GlobalTheory_WachTie____eq_7d657c97458e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) {n : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n)
namespace GlobalTheory.WachRankOne
theorem _root_.solution {g : W.Gam} (hg : (W.χΓ g : ↥(OL LL)) = 1 + (l : ↥(OL LL))) :
    W.γ₀ g X = (1 + X) ^ (1 + l) - 1 := by
  obtain ⟨χ', hχ', -⟩ := GlobalTheory.exists_cyclotomicChar_padicInt_units P K LL W
  have h1 : (χ' g : ℤ_[l]) = ((1 + l : ℕ) : ℤ_[l]) := GlobalTheory.algebraMap_padicInt_OL_injective LL (by
    rw [hχ', hg, map_natCast, Nat.cast_add, Nat.cast_one])
  rw [GlobalTheory.WachTie.γ₀_eq W (P.PD_p K) χ' hχ', h1, GlobalTheory.CycFr.act_nat_X]
end GlobalTheory.WachRankOne
