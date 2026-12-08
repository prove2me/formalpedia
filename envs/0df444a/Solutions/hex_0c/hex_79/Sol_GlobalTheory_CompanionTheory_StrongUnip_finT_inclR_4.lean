-- Prove2me | solution 4 for GlobalTheory.CompanionTheory.StrongUnip.finT_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:48:53.507172+00:00
-- url     : https://prove2.me/submissions/9d48e038-3efb-42eb-8b8a-600253627c14

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_cf.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactModNearOfFiltration
import Definitions.hex_9c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalCompactFundamentalDomain
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_Mem_UnipCocompact_fam_st
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_UnipFlagCore_fam_st

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongUnip
open GlobalTheory.UnipFlagCore (fam wt raise fam_st)
open GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
theorem solution (x : E) : finT (inclR (F := F) (AF F) x) = inclR (F := F) (Af F) x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
