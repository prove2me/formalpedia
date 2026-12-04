-- Prove2me | Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:36:04.907921+00:00
-- url     : https://prove2.me/theorems/2a6c90c7-f5ae-531d-8808-f9d95e1d1e59
-- title:
--   Fock Vectors Of Theta Datum Injective
-- statement:
--   Definitions and structural lemmas for Fock Vectors Of Theta Datum Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorsOfThetaDatumInjective.lean

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockInj
section Generic
variable {ι X : Type} {A B : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
end Generic
section Mat
def sg {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : ℂ := if ε a then 1 else -1
end Mat
section Heis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
def comb (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (τ : D.what₂.Tau) (α : ℂ)
    (z z' : Matrix (Fin T.rank) (Fin S.rank) ℂ) (f : WO S T → ℂ) : WO S T → ℂ :=
  Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z f + α • Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z' f
variable {P P' : D.what₂.Tau → SPar} (M : DSModel S P) (M' : DSModel T P')
def uv (τ : D.what₂.Tau) (i : Fin T.rank) (j : Fin S.rank) (a : ℂ) : Matrix (Fin T.rank) (Fin S.rank) ℂ :=
  (M'.fr τ)⁻¹ * single i j a * M.fr τ
def op (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (α : ℂ) (p : FVar D T.rank S.rank) (f : WO S T → ℂ) : WO S T → ℂ :=
  comb ψ θ S T p.1 α (uv M M' p.1 p.2.1 p.2.2 1)
    (uv M M' p.1 p.2.1 p.2.2 (Complex.I * (sg (M'.ε p.1) p.2.1 * sg (M.ε p.1) p.2.2))) f
end Heis
end GlobalTheory.FockInj
end


