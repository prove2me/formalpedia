-- Prove2me | solution 1 for GlobalTheory.DieudonneTest.map_const_mu_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:33.093137+00:00
-- url     : https://prove2.me/submissions/4a0aad74-e36a-4120-9b1d-079f45a7c079

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneTest
theorem _root_.solution {ε : PreTilt O p} (h : CovariantDieudonneAt ε) :
    ∃ M : PDivGroup p O ⥤ ModuleCat.{0} (Ainf p O),
      Module.finrank (Ainf p O) (M.obj (const p O)) = 1 ∧
      Module.finrank (Ainf p O) (M.obj (PDivGroup.mu p O)) = 1 ∧
      ∀ (f : const p O ⟶ PDivGroup.mu p O) (m : M.obj (const p O)),
        ∃ n, M.map f m = xi ε • n := by
  obtain ⟨M, H, ψ, r, ι, π, -, hM, -, -, hr, nr, hex, nι, nπ, -⟩ := h
  refine ⟨M, (hM _).2.2, (hM _).2.2, fun f m => ((hr _).2 _).1 ?_⟩
  rw [← nr]
  obtain ⟨w, hw⟩ := ((hex _).2.1 (r _ m)).1 (Subsingleton.elim _ _)
  rw [← hw, nι, Subsingleton.elim (omegaDualMap _ _ f w) 0, map_zero]
end GlobalTheory.DieudonneTest
