-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RealMult.CovR.creR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:22.652178+00:00
-- url     : https://prove2.me/submissions/111e0b17-0e98-4036-ace2-43888c4982f4

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (i : Ix n) (x : Cr n V) (A : Finset (Ix n)) :
    creR i x A = if i ∈ A then sgR i A • x (A.erase i) else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold creR; try unfold sgR; try unfold A.erase; first | rfl | simp_all | ring | omega | grind | aesop)
