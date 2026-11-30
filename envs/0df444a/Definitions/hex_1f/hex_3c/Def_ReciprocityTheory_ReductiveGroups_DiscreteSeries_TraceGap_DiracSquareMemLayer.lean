-- Prove2me | Definitions.hex_1f.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:09:55.794187+00:00
-- url     : https://prove2.me/theorems/1f3ca8a6-8f91-51b6-9c50-e35b2362adef
-- title:
--   Dirac Square Mem Layer
-- statement:
--   Definitions and structural lemmas for Dirac Square Mem Layer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean

import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
def entVar (g : Matrix (Fin n) (Fin n) ℂ) : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℂ :=
  Sum.elim (fun x => g x.1 x.2) (fun x => star (g x.1 x.2))
abbrev EntIdx (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def trF (g : Matrix (Fin n) (Fin n) ℂ) : EntIdx n → MvPolynomial (EntIdx n) ℂ :=
  Sum.elim (fun x => ∑ l, C (g x.1 l) * X (Sum.inl (l, x.2)))
    (fun x => ∑ l, C (star (g x.1 l)) * X (Sum.inr (l, x.2)))
def wtM (m : EntIdx n →₀ ℕ) : Fin n → ℝ := fun a =>
  ∑ j, (((m (Sum.inr (a, j)) : ℕ) : ℝ) - ((m (Sum.inl (a, j)) : ℕ) : ℝ))
def dTor (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)
end ReciprocityTheory.ChartRestriction.DS.TRGap


