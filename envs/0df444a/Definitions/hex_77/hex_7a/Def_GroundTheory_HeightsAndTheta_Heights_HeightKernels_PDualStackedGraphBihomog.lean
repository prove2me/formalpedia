-- Prove2me | Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:54.898624+00:00
-- url     : https://prove2.me/theorems/777aedcf-b1a1-4411-927c-4388144973e6
-- title:
--   PDual Stacked Graph Bihomog
-- statement:
--   Definitions and structural lemmas for PDual Stacked Graph Bihomog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
namespace StackedGraphBihomogeneous
section Parts
variable {T : Type} [Fintype T]
def bideg (m : (Σ κ, stackedBlocks T κ) →₀ ℕ) : ℕ × ℕ :=
  (∑ t : T, m ⟨Sum.inl (), t⟩, ∑ t : T, m ⟨Sum.inr (), t⟩)
def bipart (f : MRing (stackedBlocks T)) (p : ℕ × ℕ) : MRing (stackedBlocks T) :=
  ∑ m ∈ f.support.filter (fun m => bideg m = p), monomial m (coeff m f)
def secW (s : Σ κ, stackedBlocks T κ) : ℕ := Sum.elim (fun _ => 0) (fun _ => 1) s.1
end Parts
section Eval
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
def formEvalFrac (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) :
    MRing (stackedBlocks T) →+* ProjField K i :=
  (algebraMap (MvPolynomial (Fin i) K) (ProjField K i)).comp (stackedFormEval b b')
def biEval (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) :
    MRing (stackedBlocks T) →+* MvPolynomial Unit (MvPolynomial Unit (ProjField K i)) :=
  eval₂Hom (Int.castRingHom (MvPolynomial Unit (MvPolynomial Unit (ProjField K i))))
    fun s => C (C (formEvalFrac b b' (X s)) * X ()) * X () ^ secW s
end Eval
section Final
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]
end Final
end StackedGraphBihomogeneous
end
end GroundTheory.Heights₂.Heights


