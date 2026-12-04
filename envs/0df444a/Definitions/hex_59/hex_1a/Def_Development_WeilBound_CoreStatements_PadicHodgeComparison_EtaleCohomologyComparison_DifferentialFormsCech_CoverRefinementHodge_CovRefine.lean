-- Prove2me | Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_CovRefine
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_CovRefine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:24:27.801777+00:00
-- url     : https://prove2.me/theorems/591a63fc-5247-5017-9372-139ecd0d9ce2
-- title:
--   Cov Refine
-- statement:
--   Definitions and structural lemmas for Cov Refine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/CovRefine.lean

import Mathlib
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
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
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace CrystallineSemistableComparison.Om.Nt2
def CovRefine : Prop :=
  ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsSeparated q] [QuasiCompact q]
    {κ : Type} (V : κ → X.Opens), iSup V = ⊤ → ∃ U : Pb.Cov q, ∀ α, ∃ k, U.U α ≤ V k
def PullHId : Prop :=
  ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (h : 𝟙 X ≫ q = q) (a n : ℕ)
    (x : HT.Hdg q a n), HT.pullH (𝟙 X) h a n x = x
def PullCId : Prop :=
  ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (h : 𝟙 X ≫ q = q) (a j : ℕ)
    (x : HodgeC q a j), pullC (𝟙 X) h a j x = x
end CrystallineSemistableComparison.Om.Nt2


