-- Prove2me | Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:48:59.671875+00:00
-- url     : https://prove2.me/theorems/740fb8f5-73ff-518f-9d93-8fe970aab3ae
-- title:
--   Is Chain First
-- statement:
--   Definitions and structural lemmas for Is Chain First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/IsChainFirst.lean

import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type}
structure IsChain (j : K → FlBlock Ψ N) : Prop where
  inj : Function.Injective j
  down : ∀ k (q : FlBlock Ψ N), q.1 = (j k).1 → (q.2 : ℕ) ≤ (j k).2 → q ∈ Set.range j
abbrev PIdx (j : K → FlBlock Ψ N) : K → Type := fun k => FlIdx Ψ N (j k)
def yPart (j : K → FlBlock Ψ N) : (Σ k, PIdx j k) → ΩFl Ψ N := fun p => yFl Ψ N ⟨j p.1, p.2⟩
def PPart [Fintype K] (j : K → FlBlock Ψ N) : Ideal (MRing (PIdx j)) := mCoordIdeal (yPart j)
def unitLine [Fintype K] [DecidableEq K] (j : K → FlBlock Ψ N) (k : K) : HermLine (PIdx j) :=
  fsHerm (PIdx j) fun k' => if k' = k then 1 else 0
def cellDim [Fintype K] (j : K → FlBlock Ψ N) : ℕ := ∑ k, (N - 1 - ((j k).2 : ℕ))
def dropJ (j : K → FlBlock Ψ N) (k₀ : K) : {k // k ≠ k₀} → FlBlock Ψ N := fun k => j k.1
def dropV (j : K → FlBlock Ψ N) (k₀ : K) : (Σ k, PIdx (dropJ j k₀) k) → Σ k, PIdx j k := fun p => ⟨p.1.1, p.2⟩
def constLine {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] : HermLine ι :=
  HermLine.ofWeight (fun _ => -1) fun _ _ _ => rfl
def rhoM (Ψ : Type) [Fintype Ψ] (N : ℕ) : (Ψ × Fin N) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => N - 1 - (p.2 : ℕ)
def gapDelta (Ψ : Type) [Fintype Ψ] (N : ℕ) : MvPolynomial (Ψ × Fin N) ℝ :=
  ∏ τ : Ψ, ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, ∑ s ∈ Finset.Ico a b, X (τ, s)
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg


