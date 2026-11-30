-- Prove2me | Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
-- name    : Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:48:31.604859+00:00
-- url     : https://prove2.me/theorems/3dd66ed4-dbbb-5dd9-bce9-b296fb87b01d
-- title:
--   Ext Basis
-- statement:
--   Definitions and structural lemmas for Ext Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
namespace PositivityTheory.Rg.Ming.NfX
def E (R : Type*) [Semiring R] (a b j : ℕ) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i l => if (i : ℕ) = l ∧ (l : ℕ) < j then 1 else 0
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Bd {a b : ℕ} (γ : ValueGroupWithZero k) (M : Matrix (Fin a) (Fin b) k) : Prop :=
  ∀ i l, valuation k (M i l) ≤ γ
end PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming
end PositivityTheory.Rg.Ming
end


