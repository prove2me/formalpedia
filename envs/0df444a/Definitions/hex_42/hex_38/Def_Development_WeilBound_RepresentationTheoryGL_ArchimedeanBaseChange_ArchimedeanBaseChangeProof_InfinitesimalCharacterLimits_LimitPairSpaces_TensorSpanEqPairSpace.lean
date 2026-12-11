-- Prove2me | Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:22:50.00692+00:00
-- url     : https://prove2.me/theorems/423879de-8816-5907-90e4-69e7aaced147
-- title:
--   Tensor Span Eq Pair Space
-- statement:
--   Definitions and structural lemmas for Tensor Span Eq Pair Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TensorSpanEqPairSpace.lean

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def TypF {N : ℕ} (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ)) (f : GA E N → ℂ) : Prop :=
  (∀ u ∈ K, ∀ g, f (g * finGL E N u) = f g) ∧ ∀ g, (fun k : Kinf E N => f (g * infGL E N (Unitary.toUnits k))) ∈ W
def TypSp {N : ℕ} (K : Subgroup (GL (Fin N) (Af E))) (W : Submodule ℂ (Kinf E N → ℂ)) (U : Submodule ℂ (Sm E N)) :
    Submodule ℂ (Sm E N) :=
  Submodule.span ℂ {φ | φ ∈ U ∧ TypeB K W φ}
def _root_.PositivityTheory.Rg.BcB.SpectralAccumulation.Tr.addTw : {N : ℕ} → Tr E N → (ℕ → ℂ) → Tr E N
  | _, .leaf V z, α => .leaf V (z + α 0)
  | _, .node t₁ t₂, α => .node (t₁.addTw α) (t₂.addTw fun i => α (i + t₁.twists.length))
abbrev Cint (E : Type) [Field E] [NumberField E] (n : ℕ) : Subgroup (GL (Fin n) (Af E)) :=
  GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n
def mult : {N : ℕ} → Tr E N → (ℕ → ℂ) → GA E N → ℂ
  | _, .leaf _ _, γ => GlobalTheory.CompanionTheory.LimV.absFn _ (γ 0)
  | _, @Tr.node _ _ _ _ _ _ t₁ t₂, γ => GlobalTheory.CompanionTheory.LimV.nodeFn (mult t₁ γ) (mult t₂ fun i => γ (i + t₁.twists.length))
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
end


