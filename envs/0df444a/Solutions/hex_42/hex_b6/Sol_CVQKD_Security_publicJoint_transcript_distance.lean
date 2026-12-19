-- Prove2me | solution 1 for CVQKD.Security.publicJoint_transcript_distance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:12.813566+00:00
-- url     : https://prove2.me/submissions/9263749c-f452-4b14-a4e6-7265969af6e6

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_47.hex_64.Thm_CVQKD_Security_publicJointIdealBlocks_assembled

noncomputable section

section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem assembly_zero : diagonalAssembly (fun _ : C => (0 : HermitianTC E)) = 0 := by
  simp only [diagonalAssembly, map_zero, Finset.sum_const_zero]

private theorem assembly_smul (a : ℝ) (ρ : C → HermitianTC E) :
    diagonalAssembly (fun c => a • ρ c) = a • diagonalAssembly ρ := by
  simpa only [diagonalAssemblyCLM_apply, Pi.smul_def] using
    (map_smul (diagonalAssemblyCLM (J := C) (E := E)) a ρ)

private theorem assembly_sum (ρ : Z → C → HermitianTC E) :
    diagonalAssembly (fun c => ∑ z, ρ z c) = ∑ z, diagonalAssembly (ρ z) := by
  have he : (fun c => ∑ z, ρ z c) = ∑ z, ρ z := by
    funext c
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [diagonalAssemblyCLM_apply] using
    (map_sum (diagonalAssemblyCLM (J := C) (E := E)) ρ Finset.univ)

omit [Fintype K] in
private theorem assembly_pushforward (h : Z → K) (ρ : Z → C → HermitianTC E) (k : K) :
    pushforward h (fun z => diagonalAssembly (ρ z)) k =
      diagonalAssembly (fun c => pushforward h (fun z => ρ z c) k) := by
  have he (z : Z) : (if h z = k then diagonalAssembly (ρ z) else 0) =
      diagonalAssembly (fun c => if h z = k then ρ z c else 0) := by
    by_cases hz : h z = k <;> simp [hz, assembly_zero]
  unfold pushforward
  simp_rw [he]
  rw [← assembly_sum]

omit [Fintype K] in
private theorem assembly_pairHash (h : Z → K) (ρ : Z × Z → C → HermitianTC E) (ab : K × K) :
    pairHash h (fun zz => diagonalAssembly (ρ zz)) ab =
      diagonalAssembly (fun c => pairHash h (fun zz => ρ zz c) ab) :=
  assembly_pushforward _ ρ ab

omit [Fintype F] [Fintype K] in
private theorem publicJointBlocks_assembled (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointBlocks p h (fun zz => ρ zz c) fab) := by
  unfold publicJointBlocks
  rw [assembly_pairHash, ← assembly_smul]

/-- The product and nested classical register presentations have identical
actual trace norms, including arbitrary Hermitian differences. -/
private theorem classicalProduct_distance (ρ σ : J → C → HermitianTC E) :
    ‖diagonalAssembly (fun jc : J × C => ρ jc.1 jc.2) -
        diagonalAssembly (fun jc : J × C => σ jc.1 jc.2)‖ =
      ‖diagonalAssembly (fun j => diagonalAssembly (ρ j)) -
        diagonalAssembly (fun j => diagonalAssembly (σ j))‖ := by
  simp only [← diagonalAssembly_sub, diagonalAssembly_norm, Fintype.sum_prod_type]
end CVQKD.Security
end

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

theorem solution (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    ‖diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1) -
      diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)‖ =
      ‖publicJointState p h (fun zz => diagonalAssembly (ρ zz)) -
        publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))‖ := by
  rw [classicalProduct_distance
    (fun j c => publicJointBlocks p h (fun zz => ρ zz c) j)
    (fun j c => publicJointIdealBlocks p h (fun zz => ρ zz c) j)]
  simp only [← publicJointBlocks_assembled, ← publicJointIdealBlocks_assembled,
    publicJointState, publicJointIdeal]
