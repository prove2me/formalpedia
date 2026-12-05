-- Prove2me | Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T23:24:46.966704+00:00
-- url     : https://prove2.me/theorems/52c553d8-baae-54cc-a6a6-2c7ee2fe5dae
-- title:
--   HTSpec Good
-- statement:
--   Definitions and structural lemmas for HTSpec Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/HodgeTateSpectral/HTSpecGood.lean

import Definitions.hex_13.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HtBijOfParts
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_HTSpecAllHodge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
def HTSpecGood : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Formalism.BasicNotions.Loc.FinExt l) (n : ℕ),
    (∀ M : CrystallineSemistableComparison.Model l K.1, M.Sm → (∃ d, SmoothOfRelativeDimension d M.p) → ∃ F : Frame (K := K) M.q n, ∑ a, F.e a = F.d) ∧
    ∃ Φ : ∀ M : CrystallineSemistableComparison.Model l K.1, M.Sm → (∃ d, SmoothOfRelativeDimension d M.p) → ∀ F : Frame (K := K) M.q n, Matrix (Fin F.d) F.Col ℂ_[l],
      (∀ (M : CrystallineSemistableComparison.Model l K.1) (h : M.Sm) (hd : ∃ d, SmoothOfRelativeDimension d M.p) (F : Frame (K := K) M.q n), F.IsHT (Φ M h hd F)) ∧
      ∀ (M M' : CrystallineSemistableComparison.Model l K.1) (h : M.Sm) (h' : M'.Sm) (hd : ∃ d, SmoothOfRelativeDimension d M.p) (hd' : ∃ d, SmoothOfRelativeDimension d M'.p) (F : Frame (K := K) M.q n) (F' : Frame (K := K) M'.q n)
        (u : M'.X ⟶ M.X) (hu : u ≫ M.p = M'.p),
        F.etMat F' (CrystallineSemistableComparison.Model.genMap_q u hu) * Φ M h hd F = Φ M' h' hd' F' * F.hodgeMat F' (CrystallineSemistableComparison.Model.genMap_q u hu)
end CrystallineSemistableComparison.HTSpecB


