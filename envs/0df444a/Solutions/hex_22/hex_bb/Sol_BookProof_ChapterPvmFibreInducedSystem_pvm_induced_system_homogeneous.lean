-- Prove2me | solution 1 for BookProof.ChapterPvmFibreInducedSystem.pvm_induced_system_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-16T20:57:03.425688+00:00
-- url     : https://prove2.me/submissions/58dfc563-fea2-4d9a-9de4-07b3874eaee0

-- Generated from ChapterPvmFibreInducedSystem.lean — solution of BookProof.ChapterPvmFibreInducedSystem.pvm_induced_system_homogeneous
import Mathlib
import Definitions.hex_d7.hex_74.Def_ChapterPvmFibreInducedSystem
import Theorems.hex_db.hex_a2.Thm_BookProof_ChapterPvmFibreInducedSystem_induced_system_of_isHilbertSum
import Theorems.hex_2a.hex_93.Thm_BookProof_ChapterPvmFibreInducedSystem_homEmb_proj
import Theorems.hex_a1.hex_da.Thm_BookProof_ChapterPvmFibreInducedSystem_isHilbertSum_homEmb
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_ce.hex_d6.Def_ChapterPvmCyclicDecomposition
import Definitions.hex_8a.hex_df.Def_ChapterPvmInducedSystem
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
import Definitions.hex_79.hex_b1.Def_ChapterL2FibreSum
import Definitions.hex_c6.hex_94.Def_ChapterHilbertSumIntertwine
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
open BookProof.ChapterPvmFibreInducedSystem



open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterPvmCyclicUnitary
open BookProof.ChapterPvmCyclicDecomposition BookProof.ChapterPvmInducedSystem
open BookProof.ChapterMackeyQuasiInvariant BookProof.ChapterL2FibreSum
open BookProof.ChapterHilbertSumIntertwine
open BookProof.ChapterElectroweakFieldStrength

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Pvm X H} {S : Set H} {μ : Measure X}

set_option maxHeartbeats 1000000 in
theorem solution [Countable S] (hS : OrthCyclicFamily P S)
    (hdense : Dense ((Submodule.span ℂ (familyOrbit P S) : Submodule ℂ H) : Set H))
    (hmu : ∀ ψ : S, pvmMeasure P (ψ : H) = μ) :
    ∃ W : H ≃ₗᵢ[ℂ] Lp (Fibre S) 2 μ,
      ∀ (E : Set X) (hE : MeasurableSet E) (v : H), W (P.p E v) = proj μ hE (W v) := by

  classical
  exact induced_system_of_isHilbertSum P μ (homEmb hmu) (isHilbertSum_homEmb hS hdense hmu)
    (fun ψ E hE f => homEmb_proj hmu ψ hE f)
