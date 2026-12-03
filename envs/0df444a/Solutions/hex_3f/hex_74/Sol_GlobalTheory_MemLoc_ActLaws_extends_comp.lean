-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.extends_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:41:29.259568+00:00
-- url     : https://prove2.me/submissions/8589fdca-9238-495d-9a79-d2133fce615d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_e5.hex_5b.Thm_P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116
import Theorems.hex_27.hex_12.Thm_GlobalTheory_MemLoc_ActLaws_acris_ext_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution {f g k : Per.Ainf l →+* Per.Ainf l} {F G K : Per.Acris l →+* Per.Acris l}
    (hf : GlobalTheory.CrisMaps.Extends f F) (hg : GlobalTheory.CrisMaps.Extends g G) (hk : GlobalTheory.CrisMaps.Extends k K)
    (e : ∀ x, k x = g (f x)) (x : Per.Acris l) : K x = G (F x) :=
  acris_ext_pt ((Per.extP k).restrict _ _ hk.mem) K (G.comp F)
    (fun r => hk.env r)
    (fun r => by
      rw [RingHom.comp_apply, hf.env, hg.env]
      exact congrArg _ (Subtype.ext (awayMap_comp₂ f g k e r).symm)) x
end GlobalTheory.MemLoc.ActLaws
