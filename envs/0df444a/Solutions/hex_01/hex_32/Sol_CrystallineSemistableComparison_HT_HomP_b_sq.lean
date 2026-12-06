-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.HomP.b_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:22.193458+00:00
-- url     : https://prove2.me/submissions/00ec36fa-7a77-4d78-a4cc-fbd13660b957

import Mathlib
import Definitions.hex_58.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulMorPull
import Definitions.hex_a5.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_NmAMem
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_5f.hex_5f.Thm_CrystallineSemistableComparison_HT_HomP_genA
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.HomP
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
  {Y : CB l K} {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'} {sΛ : Y.Λ →+* Y.Λ} {sn : ∀ n, Y.R n →+* Y.R n}
  {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} (h : LHom L L' sΛ sn sC c) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
namespace CrystallineSemistableComparison.HT.HomP
theorem _root_.solution (r j : ℕ) (z : HG (L.QA N) r j) :
    L'.bG M r j ((mZ h u hu r).pull j z) = h.fW u hu r j (L.bG N r j z) :=
  genA (smA h u hu) ((L'.nmB M).smor _ _ (L'.nmB_mem M)) ((L.nmB N).smor _ _ (L.nmB_mem N)) ((h.nmW u hu).smor _ _ (h.nmW_mem u hu))
    h.ι ⟨bEta h u hu, fun T T' f => ObjectProperty.hom_ext _ (hom_ext rfl)⟩ (fun _ _ => rfl) _ _ _ _ _ _ _ _ j z
end CrystallineSemistableComparison.HT.HomP
