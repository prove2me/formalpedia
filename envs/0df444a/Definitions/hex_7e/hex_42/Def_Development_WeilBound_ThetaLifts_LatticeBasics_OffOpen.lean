-- Prove2me | Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:00:45.835969+00:00
-- url     : https://prove2.me/theorems/7e427f76-0b87-5115-8537-840f4455e1b6
-- title:
--   Off Open
-- statement:
--   Definitions and structural lemmas for Off Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
namespace Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
def Gen (C : Matrix (Fin n) (Fin n) E) (m : UA σ Y.J) : Prop :=
  (∀ u ∈ LinearMap.range C.mulVecLin, mat m *ᵥ incV F u = incV F u) ∧
    ∀ z : Fin n → E, (∀ u ∈ LinearMap.range C.mulVecLin, form σ Y.J z u = 0) → mat m *ᵥ incV F z - incV F z ∈
      Submodule.span (AE F E) (incV F '' (LinearMap.range C.mulVecLin : Set (Fin n → E)))
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
variable {γ x : G2 σ Y} {A B : Matrix (Fin n) (Fin n) (AE F E)}
end Off
end GlobalTheory.ThK.Dbl
end


