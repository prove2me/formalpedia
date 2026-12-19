-- Prove2me | solution 2 for UpperTheory.Gal.TP.Loc.contraIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:29:50.594559+00:00
-- url     : https://prove2.me/submissions/1d099982-e1ee-4fe8-b24b-5dbbbebf0079

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_41.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqMapBijective
import Definitions.hex_3c.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_ContraIrr
import Theorems.hex_02.hex_72.Thm_GlobalTheory_ContraRefl_contra_isIrreducible
import Theorems.hex_c6.hex_c3.Thm_GlobalTheory_Laid_bzfin_holds
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.TP.Loc
theorem _root_.solution :
    UpperTheory.Gal.TP.Loc.ContraIrr := by
  intro k _ _ _ _ n V _ _ ρ hs hi
  have hadm := (GlobalTheory.Laid.bzfin_holds k).1 (Fin n) V ρ hs hi
  have hG := GlobalTheory.SqIntUnit.compactOpen_basis k n
  exact ⟨GlobalTheory.ContraRefl.contra_isIrreducible hG hadm hi, ⟨GlobalTheory.ContraRefl.evEquiv hG hadm⟩⟩
end UpperTheory.Gal.TP.Loc
