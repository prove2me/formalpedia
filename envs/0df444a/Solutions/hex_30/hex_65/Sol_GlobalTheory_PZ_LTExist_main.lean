-- Prove2me | solution 1 for GlobalTheory.PZ.LTExist.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:55.163446+00:00
-- url     : https://prove2.me/submissions/816c82a8-df1a-4497-b915-4c3859889da0

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_PZ_LTExist_exists_irreducible
import Theorems.hex_e6.hex_45.Thm_GlobalTheory_PZ_LTExist_exists_ltData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
namespace GlobalTheory.PZ.LTExist
theorem _root_.solution :
    (∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π →
      ∃ (χ : ↥(GK K) →* (↥K.1)ˣ) (z : ℕ → Om l), GlobalTheory.PZ.LTData K χ π z) ∧
    (∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), ∃ π : ↥(OL K), Irreducible π) :=
  ⟨fun _ _ K π hπ => exists_ltData K π hπ, fun _ _ K => exists_irreducible K⟩
end GlobalTheory.PZ.LTExist
