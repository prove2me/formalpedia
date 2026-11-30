-- Prove2me | Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:50.593541+00:00
-- url     : https://prove2.me/theorems/d538c756-3c3d-50b4-8a50-a94f6a9553d7
-- title:
--   Abs Props
-- statement:
--   Definitions and structural lemmas for Abs Props, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AbsProps.lean

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison
def ComparisonPairing : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (R : Per l K) (G : Model l K → Prop)
  (D : Dat R), R.Facts → EtSide G → D.Laws G → EMap G D → BMap G D → PMap G D →
    ∃ P : Pre G R, ∀ (G' : Model l K → Prop) (S : Subring R.B), (R.tB)⁻¹ ∈ S → (∀ z, R.q z ∈ S) → D.Span G' S →
      ∀ M, G M → G' M → ∀ n, P.Span M n S
def ComparisonInjectiveStrict : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (R : Per l K) (G : Model l K → Prop)
  (P : Pre G R), R.Facts → EtSide G → ∀ M, G M → ∀ n, P.Inj M n ∧ P.Strict M n
def ComparisonAdmissible : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (R : Per l K) (G : Model l K → Prop)
  (P : Pre G R) (S : Subring R.B), R.Reg S → ∀ M, G M → ∀ n, P.Inj M n → P.Span M n S →
    ∀ (a : ℕ) (b : Module.Basis (Fin a) ℚ_[l] (M.V n)), R.admitted S (M.mat n b)
end CrystallineSemistableComparison


