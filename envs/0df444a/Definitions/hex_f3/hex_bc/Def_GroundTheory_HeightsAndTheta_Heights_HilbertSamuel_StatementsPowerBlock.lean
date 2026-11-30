-- Prove2me | Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:10:36.831729+00:00
-- url     : https://prove2.me/theorems/f3bc3b7a-e3ff-4ffc-914a-a12c00e8af2f
-- title:
--   Statements Power Block
-- statement:
--   Definitions and structural lemmas for Statements Power Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPowerBlock.lean

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter MeasureTheory
noncomputable section
section Objects
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (ι) in

def addIdx (N : ℕ) : Option K → Type := fun k => Option.elim k (Fin N) ι
instance addIdx.instFintype (N : ℕ) : ∀ k, Fintype (addIdx ι N k)
  | none => inferInstanceAs (Fintype (Fin N))
  | some k => inferInstanceAs (Fintype (ι k))
def addBlock {Ω : Type} (y : (Σ k, ι k) → Ω) {N : ℕ} (v : Fin N → Ω) : (Σ k, addIdx ι N k) → Ω
  | ⟨none, j⟩ => v j
  | ⟨some k, i⟩ => y ⟨k, i⟩
def basePart₂ {N : ℕ} (z : (Σ k, addIdx ι N k) → ℂ) : (Σ k, ι k) → ℂ := fun p => z ⟨some p.1, p.2⟩
end Objects
def PowerBlockDatum.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (P0 : Ideal (MRing ι)),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    IsSmallGeneratedDatum P0 y D A → IsConjInvariantH A →
    ∃ (m N : ℕ) (v : Fin N → Ω) (d : HSMBlockDatum D (Option K) (addIdx ι N) Ω)
      (μ : Measure ((Σ k, ι k) → ℂ)),
      1 ≤ m ∧ d.y = addBlock y v ∧ d.k₀ = none ∧
      (∀ j, v j ∈ chartLat y A.a m) ∧ KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v ∧
      (∀ z ∈ mcPts (mCoordIdeal d.y), ∀ j : Fin N,
        secNormAt y A m (v j) (basePart₂ z) * d.A.h z = ‖z ⟨none, j⟩‖) ∧
      (∀ᶠ q : ℕ in atTop, chartLat y A.a (m * q) = secM d.y (blockDeg (none : Option K) q)) ∧
      IsProbabilityMeasure μ ∧ μ (mcPts (mCoordIdeal y))ᶜ = 0 ∧ IsZariskiDenseMeasure (mCoordIdeal y) μ ∧
      ∀ (q : ℕ) (f : MRing (addIdx ι N)), IsMultiHomog f (blockDeg (none : Option K) q) →
        sectionL2Norm μ y A (m * q) (aeval d.y f) = blockL2Norm d q f
def PowerBlockTop.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (m N : ℕ) (v : Fin N → Ω) (B : HermLine (addIdx ι N))
    (I : AllFam),
    I.IsFamily → IsArithVar (mCoordIdeal y) (D + 1) → IsSmoothHerm A → 1 ≤ m →
    (∀ j, v j ∈ chartLat y A.a m) → KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v →
    B.a = unitDeg (none : Option K) → IsSmoothHerm B →
    (∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), ∀ j : Fin N,
      secNormAt y A m (v j) (basePart₂ z) * B.h z = ‖z ⟨none, j⟩‖) →
    I (Option K) (addIdx ι N) (mCoordIdeal (addBlock y v)) (D + 1) (fun _ => B) =
      (m : ℝ) ^ (D + 1) * I K ι (mCoordIdeal y) (D + 1) (fun _ => A)
def BlockChiCovolume.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (d : HSMBlockDatum D K ι Ω) (n : ℕ) (E : AddSubgroup Ω), E = secM d.y (blockDeg d.k₀ n) →
    ∀ (r : ℕ) (ψ : E →+ EuclideanSpace ℝ (Fin r)), Function.Injective ψ →
      (∀ (s : E) (f : MRing ι), IsMultiHomog f (blockDeg d.k₀ n) → aeval d.y f = (s : Ω) →
        ‖ψ s‖ = blockL2Norm d n f) →
      ∀ [DiscreteTopology (imageLattice ψ)] [IsZLattice ℝ (imageLattice ψ)],
        -Real.log (ZLattice.covolume (imageLattice ψ)) = blockChi d n
open ProjLine
namespace PowerBlockProjectiveLine
def projectiveLineCoordinates : Fin 2 → FnField := fun j => y ⟨(), j⟩
def fsNew : HermLine (addIdx (GlobalTheory (Fin 2)) 2) :=
  HermLine.ofMetrics (fun k => fsMetric (addIdx (GlobalTheory (Fin 2)) 2 k)) (unitDeg (none : Option Unit))
end PowerBlockProjectiveLine
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


