-- Prove2me | Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:49:58.607687+00:00
-- url     : https://prove2.me/theorems/5dce0b4a-4641-56a9-94c4-851b152be4ab
-- title:
--   Assembly Statement
-- statement:
--   Definitions and structural lemmas for Assembly Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/AssemblyStatement.lean

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
def PsiForStatement : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (T : S7.KType ε (lowK ε lam)) (μ : Fin n → ℤ),
    S7.IsHCParam lam → S7.IsMu lam μ → GapAtLeast ε lam h → 1 ≤ S7.q0 ε → 8 * (n : ℝ) * S7.q0 ε < h →
    IsPsiFor ε lam T (S7.PsiM T μ) ∧ ContinuousOn (S7.PsiM T μ) (UJset ε)
def LinkStatement : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), StdGap ε lam → IsPsiFor ε lam T Ψ →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H),
      IsHWSmooth ε σ lam w ∧ ∀ g ∈ UJset ε, ⟪w, σ g w⟫_ℂ = ⟪T.w, Ψ g T.w⟫_ℂ
def AssemblyStatement : Prop :=
  PairingPropertiesStatement → TangentPairingStatement → NsetExpInjectiveSurjective → CayleyMajorantBound → GaussianLimitHaar → ExistsUnitaryHaarProbability →
    WhittakerSchurOrthogonality → LamTStatement → PsiForStatement → LinkStatement → StepIBaseStatement
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


