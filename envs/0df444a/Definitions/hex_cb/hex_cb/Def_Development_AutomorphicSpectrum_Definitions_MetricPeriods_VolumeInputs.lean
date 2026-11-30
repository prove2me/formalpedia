-- Prove2me | Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:01.636134+00:00
-- url     : https://prove2.me/theorems/cbcb67cb-90dc-55b4-a837-c19cffe7208a
-- title:
--   Volume Inputs
-- statement:
--   Definitions and structural lemmas for Volume Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/VolumeInputs.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top Filter Topology
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
structure GenModel (R : RootModel Ψ N) (Λ : ℝ) where

  F : Type
  [fieldF : Field F]
  [nfF : NumberField F]
  [algF : Algebra F R.Ω]

  I : Type
  [finI : Fintype I]

  w : I → R.Ω

  L : HermLine (fun _ : Unit => I)
  L_deg : L.a = fun _ => 1
  arith : IsArithVar (mCoordIdeal (ι := fun _ : Unit => I) fun x => w x.2) (dimFl Ψ N + 1)
  gen : IsGenH (mCoordIdeal (ι := fun _ : Unit => I) fun x => w x.2) L Λ
  deg_pos : 0 < geomDeg (mCoordIdeal (ι := fun _ : Unit => I) fun x => w x.2) L (dimFl Ψ N)
attribute [instance] GenModel.fieldF GenModel.nfF GenModel.algF GenModel.finI
namespace GenModel
variable {R : RootModel Ψ N} {Λ : ℝ} (G : GenModel R Λ)
def ht (II : IntersectionSystem) : ℝ :=
  normHt II (mCoordIdeal (ι := fun _ : Unit => G.I) fun x => G.w x.2) G.L (dimFl Ψ N)
include G in

theorem charZero : CharZero R.Ω := charZero_of_injective_algebraMap (algebraMap G.F R.Ω).injective
def del : ℝ :=
  haveI := G.charZero
  (IntermediateField.relfinrank (blockFnField (ι := fun _ : Unit => G.I) fun x => G.w x.2) ⊤ : ℝ) *
    geomDeg (mCoordIdeal (ι := fun _ : Unit => G.I) fun x => G.w x.2) G.L (dimFl Ψ N) / R.δ
def HasInputs (lam : ℝ → Wt Ψ N) (cc : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
    ∀ n, ∃ (q : ℕ) (m : Option (Ψ × Fin N) → ℤ), 0 < q ∧ (∀ j, (m j : ℝ) = q * R.coef (lam (s n)) (s n) j) ∧
      Nonempty (SectionInputs R.y G.F G.w G.L (combLine (R.line (scale (s n))) m) q cc C (s n))
end GenModel
def VolumeInputs : Prop :=
  BirationalPullbackPushforwardFormula ∧ ArithmeticHilbertSamuelUpperBoundNumberField ∧ GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingPieces.Statement ∧
    ∀ (p : ℕ) [Fact p.Prime] (K K' : Type) [Fintype K] [Fintype K'] (ι : K → Type) [∀ k, Fintype (ι k)]
      (ι' : K' → Type) [∀ k, Fintype (ι' k)], ReciprocityTheory.ChartRestriction.G.AI.I1.ProjDegStatement (ZMod p) ι ι'
end GlobalTheory.CompanionTheory.Ar.Small


