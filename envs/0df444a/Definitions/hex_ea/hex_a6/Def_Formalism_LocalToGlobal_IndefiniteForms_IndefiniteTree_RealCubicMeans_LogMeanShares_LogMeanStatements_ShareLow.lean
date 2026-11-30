-- Prove2me | Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:45.157138+00:00
-- url     : https://prove2.me/theorems/eaa660e5-b186-56e7-bebb-19f9031a8876
-- title:
--   Share Low
-- statement:
--   Definitions and structural lemmas for Share Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LogMeanShares/LogMeanStatements/ShareLow.lean

import Mathlib
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.NormVectorIdentities.Items
open ReciprocityTheory.ChartRestriction.G.T0 (TVar OmS sImg)
variable (K : Type) [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  {Ω : Type} [Field Ω] [Algebra K Ω]
def rkS (M : Submodule (𝓞 K) V) : ℕ := Module.finrank K (Submodule.span K (M : Set V))
abbrev GensS (V : Type) : Type := Σ n : ℕ, Fin (n + 1) → V
def IsGenS (W : Submodule (𝓞 K) V) (ev : V → Ω) (g : GensS V) : Prop :=
  Submodule.span (𝓞 K) (Set.range g.2) = W ∧ ev (g.2 0) ≠ 0
def xsS (ev : V → Ω) (g : GensS V) (k : Fin g.1) : Ω := ev (g.2 k.succ) / ev (g.2 0)
def delAtS (Dn : ℕ) (ev : V → Ω) (g : GensS V) : ℕ :=
  Module.finrank (IntermediateField.adjoin K (Set.range (sImg (D := Dn) (0 : Fin (g.1 + 1)) (xsS ev g)))) (OmS Ω Dn g.1)
open Classical in

def delS (Dn : ℕ) (W : Submodule (𝓞 K) V) (ev : V → Ω) : ℕ :=
  if ∃ g, IsGenS K W ev g then delAtS K Dn ev (Classical.epsilon (IsGenS K W ev)) else 0
def ShareLowS (T Dn : ℕ) (W MT : Submodule (𝓞 K) V) (ev : V → Ω) : Prop :=
  ((T - 1).choose Dn : ℝ) * (delS K Dn W ev : ℝ) ≤ (rkS K MT : ℝ)
end Formalism.NormVectorIdentities.Items


