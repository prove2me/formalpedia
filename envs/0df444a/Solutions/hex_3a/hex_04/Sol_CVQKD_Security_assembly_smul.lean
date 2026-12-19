-- Prove2me | solution 1 for CVQKD.Security.assembly_smul
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:23.896135+00:00
-- url     : https://prove2.me/submissions/24edf191-7663-4a5f-a633-e924ecac6b45

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section

/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (a : ℝ) (ρ : C → HermitianTC E) :
    diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ := by
  simpa only [diagonalAssemblyCLM_apply, Pi.smul_def] using
    (map_smul (diagonalAssemblyCLM (J := C) (E := E)) a ρ)
