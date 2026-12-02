-- Prove2me | Definitions.hex_9d.hex_45.Def_Kd256B001
-- name    : Kd256B001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T02:46:57.056589+00:00
-- url     : https://prove2.me/theorems/9d45f8e2-023b-5be8-8071-e55e17ab669c
-- title:
--   Definitions bundle Kd256B001
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 71 declarations of that development: 68 definitions and 3 theorems. The definitions and types are `AesGcmAllKenc256.T.csel64`, `AesGcmAllKenc256.byteRev64`, `AesGcmAllKenc256.copy`, `AesGcmAllKenc256.fmask`, `AesGcmAllKenc256.fmaskOf`, `AesGcmAllKenc256.fr_hone`, `AesGcmAllKenc256.gateOk`, `AesGcmAllKenc256.gblk`, `AesGcmAllKenc256.iEpi`, `AesGcmAllKenc256.iHead`, `AesGcmAllKenc256.iPro`, `AesGcmAllKenc256.iStage1`, `AesGcmAllKenc256.iStage2`, `AesGcmAllKenc256.iStage3`, `AesGcmAllKenc256.iStage4`, `AesGcmAllKenc256.iStage5`, `AesGcmAllKenc256.iStage6`, `AesGcmAllKenc256.iStage7`, `AesGcmAllKenc256.iTStart`, `AesGcmAllKenc256.kbits`, `AesGcmAllKenc256.lct`, `AesGcmAllKenc256.noMidr`, `AesGcmAllKenc256.proMem`, `AesGcmAllKenc256.pro_pw`, `AesGcmAllKenc256.pt`, `AesGcmAllKenc256.rk`, `AesGcmAllKenc256.setLane`, `AesGcmAllKenc256.sub4s`, `AesGcmAllKenc256.tab`, `AesGcmAllKenc256.tblk`, `AesGcmAllKenc256.vbif`, `AesGcmAllKenc256.wBody`, `AesGcmAllKenc256.wCasc1`, `AesGcmAllKenc256.wCasc2`, `AesGcmAllKenc256.wCasc3`, `AesGcmAllKenc256.wCasc4`, `AesGcmAllKenc256.wCasc5`, `AesGcmAllKenc256.wCasc6`, `AesGcmAllKenc256.wCasc7`, `AesGcmAllKenc256.wEpi` and 28 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `AllFw_Pieces`, `AllFw_SepCore`, `AllGhash_Field`, `AllKenc256_BodyChain`, `AllKenc256_BodyMath`, `AllKenc256_Casc1Chain`, `AllKenc256_Casc2Chain`, `AllKenc256_Casc3Chain`, `AllKenc256_Casc4Chain`, `AllKenc256_Casc5Chain`, `AllKenc256_Casc6Chain`, `AllKenc256_Casc7Chain`, `AllKenc256_Ends`, `AllKenc256_FinChain`, `AllKenc256_FrontMath`, `AllKenc256_GlueBack`, `AllKenc256_HeadChain`, `AllKenc256_LoadChain`, `AllKenc256_LoopMath`, `AllKenc256_ProMem`, `AllKenc256_Run`, `AllKenc256_Stage1Chain`, `AllKenc256_Stage2Chain`, `AllKenc256_Stage3Chain`, `AllKenc256_Stage4Chain`, `AllKenc256_Stage5Chain`, `AllKenc256_Stage6Chain`, `AllKenc256_Stage7Chain`, `AllKenc256_Sym2`, `AllKenc256_TStartChain`, `AllKenc256_TailChain`, `AllKenc256_TlFinM`, `AllKenc256_TlMath`, `AllKenc_KdecAes`, `AllKenc_KdecCtr`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the bundle `Kd256B002`; the statements `AesGcmAllKenc256.Stage1Seg.out_mem_e256`, `AesGcmAllKenc256.Stage1Seg.out_v16_e256`, `AesGcmAllKenc256.Stage1Seg.out_v17_e256`, `AesGcmAllKenc256.Stage1Seg.out_v18_e256`, `AesGcmAllKenc256.Stage1Seg.out_v19_e256`, `AesGcmAllKenc256.Stage1Seg.out_v20_e256`, `AesGcmAllKenc256.Stage1Seg.out_v21_e256`, `AesGcmAllKenc256.Stage1Seg.out_v22_e256`, `AesGcmAllKenc256.Stage1Seg.out_v23_e256`, `AesGcmAllKenc256.Stage1Seg.out_v24_e256`, `AesGcmAllKenc256.Stage1Seg.out_v25_e256`, `AesGcmAllKenc256.Stage1Seg.out_v29_e256`, `AesGcmAllKenc256.Stage1Seg.out_v2_e256`, `AesGcmAllKenc256.Stage1Seg.out_v30_e256`, `AesGcmAllKenc256.Stage1Seg.out_v3_e256`, `AesGcmAllKenc256.Stage1Seg.out_v4_e256`, `AesGcmAllKenc256.Stage1Seg.out_v5_e256`, `AesGcmAllKenc256.Stage1Seg.out_v6_e256`, `AesGcmAllKenc256.Stage1Seg.out_v7_e256`, `AesGcmAllKenc256.Stage1Seg.out_v9_e256`, `AesGcmAllKenc256.Stage1Seg.out_x0_e256`, `AesGcmAllKenc256.Stage1Seg.out_x2_e256`, `AesGcmAllKenc256.Stage1_x_e256`, `AesGcmAllKenc256.Stage2Seg.out_mem_e256`, `AesGcmAllKenc256.Stage2Seg.out_v16_e256`, `AesGcmAllKenc256.Stage2Seg.out_v17_e256`, `AesGcmAllKenc256.Stage2Seg.out_v18_e256`, `AesGcmAllKenc256.Stage2Seg.out_v19_e256`, `AesGcmAllKenc256.Stage2Seg.out_v20_e256`, `AesGcmAllKenc256.Stage2Seg.out_v21_e256`, `AesGcmAllKenc256.Stage2Seg.out_v22_e256`, `AesGcmAllKenc256.Stage2Seg.out_v23_e256`, `AesGcmAllKenc256.Stage2Seg.out_v24_e256`, `AesGcmAllKenc256.Stage2Seg.out_v25_e256`, `AesGcmAllKenc256.Stage2Seg.out_v29_e256`, `AesGcmAllKenc256.Stage2Seg.out_v30_e256`, `AesGcmAllKenc256.Stage2Seg.out_v3_e256`, `AesGcmAllKenc256.Stage2Seg.out_v4_e256`, `AesGcmAllKenc256.Stage2Seg.out_v5_e256`, `AesGcmAllKenc256.Stage2Seg.out_v6_e256`, `AesGcmAllKenc256.Stage2Seg.out_v7_e256`, `AesGcmAllKenc256.Stage2Seg.out_v9_e256`, `AesGcmAllKenc256.Stage2Seg.out_x0_e256`, `AesGcmAllKenc256.Stage2Seg.out_x2_e256`, `AesGcmAllKenc256.Stage2_x_e256`, `AesGcmAllKenc256.Stage3Seg.out_mem_e256`, `AesGcmAllKenc256.Stage3Seg.out_v16_e256`, `AesGcmAllKenc256.Stage3Seg.out_v17_e256`, `AesGcmAllKenc256.Stage3Seg.out_v18_e256`, `AesGcmAllKenc256.Stage3Seg.out_v19_e256`, `AesGcmAllKenc256.Stage3Seg.out_v20_e256`, `AesGcmAllKenc256.Stage3Seg.out_v21_e256`, `AesGcmAllKenc256.Stage3Seg.out_v22_e256`, `AesGcmAllKenc256.Stage3Seg.out_v23_e256`, `AesGcmAllKenc256.Stage3Seg.out_v24_e256`, `AesGcmAllKenc256.Stage3Seg.out_v25_e256`, `AesGcmAllKenc256.Stage3Seg.out_v29_e256`, `AesGcmAllKenc256.Stage3Seg.out_v30_e256`, `AesGcmAllKenc256.Stage3Seg.out_v4_e256`, `AesGcmAllKenc256.Stage3Seg.out_v5_e256`, `AesGcmAllKenc256.Stage3Seg.out_v6_e256`, `AesGcmAllKenc256.Stage3Seg.out_v7_e256`, `AesGcmAllKenc256.Stage3Seg.out_v9_e256`, `AesGcmAllKenc256.Stage3Seg.out_x0_e256`, `AesGcmAllKenc256.Stage3Seg.out_x2_e256`, `AesGcmAllKenc256.Stage3_x_e256`, `AesGcmAllKenc256.Stage4Seg.out_mem_e256`, `AesGcmAllKenc256.Stage4Seg.out_v16_e256`, `AesGcmAllKenc256.Stage4Seg.out_v17_e256`, `AesGcmAllKenc256.Stage4Seg.out_v18_e256`, `AesGcmAllKenc256.Stage4Seg.out_v19_e256`, `AesGcmAllKenc256.Stage4Seg.out_v29_e256`, `AesGcmAllKenc256.Stage4Seg.out_v30_e256`, `AesGcmAllKenc256.Stage4Seg.out_v5_e256`, `AesGcmAllKenc256.Stage4Seg.out_v6_e256`, `AesGcmAllKenc256.Stage4Seg.out_v7_e256`, `AesGcmAllKenc256.Stage4Seg.out_v9_e256`, `AesGcmAllKenc256.Stage4Seg.out_x0_e256`, `AesGcmAllKenc256.Stage4Seg.out_x2_e256`, `AesGcmAllKenc256.Stage4_x_e256`, `AesGcmAllKenc256.Stage5Seg.out_mem_e256`, `AesGcmAllKenc256.Stage5Seg.out_v16_e256`, `AesGcmAllKenc256.Stage5Seg.out_v17_e256`, `AesGcmAllKenc256.Stage5Seg.out_v18_e256`, `AesGcmAllKenc256.Stage5Seg.out_v19_e256`, `AesGcmAllKenc256.Stage5Seg.out_v24_e256`, `AesGcmAllKenc256.Stage5Seg.out_v29_e256`, `AesGcmAllKenc256.Stage5Seg.out_v30_e256`, `AesGcmAllKenc256.Stage5Seg.out_v6_e256`, `AesGcmAllKenc256.Stage5Seg.out_v7_e256`, `AesGcmAllKenc256.Stage5Seg.out_v9_e256`, `AesGcmAllKenc256.Stage5Seg.out_x0_e256`, `AesGcmAllKenc256.Stage5Seg.out_x2_e256`, `AesGcmAllKenc256.Stage5_x_e256`, `AesGcmAllKenc256.Stage6Seg.out_mem_e256`, `AesGcmAllKenc256.Stage6Seg.out_v16_e256`, `AesGcmAllKenc256.Stage6Seg.out_v17_e256`, `AesGcmAllKenc256.Stage6Seg.out_v18_e256`, `AesGcmAllKenc256.Stage6Seg.out_v19_e256`, `AesGcmAllKenc256.Stage6Seg.out_v29_e256`, `AesGcmAllKenc256.Stage6Seg.out_v30_e256`, `AesGcmAllKenc256.Stage6Seg.out_v7_e256`, `AesGcmAllKenc256.Stage6Seg.out_v9_e256`, `AesGcmAllKenc256.Stage6Seg.out_x0_e256`, `AesGcmAllKenc256.Stage6Seg.out_x2_e256`, `AesGcmAllKenc256.Stage6_x_e256`, `AesGcmAllKenc256.Stage7Seg.out_mem_e256`, `AesGcmAllKenc256.Stage7Seg.out_v16_e256`, `AesGcmAllKenc256.Stage7Seg.out_v17_e256`, `AesGcmAllKenc256.Stage7Seg.out_v18_e256`, `AesGcmAllKenc256.Stage7Seg.out_v19_e256`, `AesGcmAllKenc256.Stage7Seg.out_v21_e256`, `AesGcmAllKenc256.Stage7Seg.out_v29_e256`, `AesGcmAllKenc256.Stage7Seg.out_v30_e256`, `AesGcmAllKenc256.Stage7Seg.out_v9_e256`, `AesGcmAllKenc256.Stage7Seg.out_x0_e256`, `AesGcmAllKenc256.Stage7Seg.out_x2_e256`, `AesGcmAllKenc256.Stage7_x_e256`, `AesGcmAllKenc256.br_38c_e256`, `AesGcmAllKenc256.casc1_step_e256`, `AesGcmAllKenc256.casc3_step_e256`, `AesGcmAllKenc256.casc5_step_e256`, `AesGcmAllKenc256.casc7_step_e256`, `AesGcmAllKenc256.dBody_e256`, `AesGcmAllKenc256.dTail_e256`, `AesGcmAllKenc256.epi_done_e256`, `AesGcmAllKenc256.from_cc1_e256`, `AesGcmAllKenc256.from_cc2_e256`, `AesGcmAllKenc256.from_cc3_e256`, `AesGcmAllKenc256.from_cc4_e256`, `AesGcmAllKenc256.from_cc5_e256`, `AesGcmAllKenc256.from_cc6_e256`, `AesGcmAllKenc256.from_cc7_e256`, `AesGcmAllKenc256.front_run_e256`, `AesGcmAllKenc256.head_regs_e256`, `AesGcmAllKenc256.head_x_e256`, `AesGcmAllKenc256.load_ct_e256`, `AesGcmAllKenc256.loop_run_e256`, `AesGcmAllKenc256.reachHead_e256`, `AesGcmAllKenc256.renv_of_e256`, `AesGcmAllKenc256.run_mid_e256` and `AesGcmAllKenc256.tail_run_fix_e256`; the proofs of `AesGcmAllKenc256.aes14_gctr_e256`, `AesGcmAllKenc256.br_38c_e256`, `AesGcmAllKenc256.dBody_e256`, `AesGcmAllKenc256.dTail_e256`, `AesGcmAllKenc256.fr_xi_block_e256` and `AesGcmAllKenc256.renv_of_e256`.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmKencD256.AllFw_SepCore
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

end Heap


end Arm64
end

section
-- module Solutions.AesGcmKencD256.AllFw_Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

end Heap

/-! ## Memory facts about `write8` -/

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
-- module Solutions.AesGcmKencD256.AllGhash_Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian
open Polynomial


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

def Rc : BitVec 128 := 0xe1#128 <<< 120

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

/-! ## twist -/


/-! ## injectivity -/


/-! ## The code side -/


end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

/-- The capability bits the kernels use (`checks/logs/func-report.txt`). -/
abbrev kbits : List V2.HwcapBit :=
  [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES, V2.Hwcap.PMULL, V2.Hwcap.SHA3]

def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | _ => true

/-- Every instruction of `is` needs only `kbits` and is not the `MIDR_EL1` read. -/
def gateOk (is : List Instr) : Bool :=
  is.all fun i => (V2.baseReqs i).all (fun b => decide (b ∈ kbits)) && noMidr i

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wBody : List (BitVec 32) := [2906680602#32, 1847593925#32, 1321175006#32, 1036002421#32, 1036005496#32, 1310722411#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1310722345#32, 1847593926#32, 1321175006#32, 1310722312#32, 1310722444#32, 1846755955#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1847593927#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 2906745116#32, 1848843528#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1324998929#32, 251257107#32, 1324867888#32, 1321740594#32, 1321756968#32, 1311263591#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 251126071#32, 1311263620#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263558#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263556#32, 1311271044#32, 1310722510#32, 1324671337#32, 1311263555#32, 1311271011#32, 2906812699#32, 1310722378#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1848647217#32, 1324802397#32, 1310722477#32, 250929524#32, 1849106035#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1322002864#32, 3458016817#32, 251060566#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1321871741#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1321888106#32, 1848777992#32, 2906877210#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 1849498954#32, 1311263618#32, 1311270978#32, 1310722543#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1324736861#32, 1324933394#32, 1311263616#32, 1311270912#32, 251191576#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1849171538#32, 250995029#32, 1311263557#32, 1311271077#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 2906941724#32, 1324999048#32, 1311263589#32, 1311271077#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263586#32, 1311270978#32, 3457513042#32, 1035996277#32, 1035999352#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 251257241#32, 1322019244#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1324868010#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 251126199#32, 1322133997#32, 1848647052#32, 1311263619#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263617#32, 1311270945#32, 1324933520#32, 251191704#32, 1311263618#32, 1311270978#32, 1311263621#32, 1311271077#32, 1324802507#32, 251060694#32, 1311263622#32, 1311271110#32, 1322150382#32, 1311263620#32, 1311271044#32, 3457696338#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1848450510#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 2907009307#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1324671468#32, 3457769075#32, 250929652#32, 4248830288#32, 1324736973#32, 250995157#32, 1311263553#32, 1311270945#32, 3457496658#32, 3457569395#32, 3456641585#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1321175006#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 3456840241#32, 2907073818#32, 1847593940#32, 1846624821#32, 2898338824#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1321175006#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 250667581#32, 1311263617#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1847593942#32, 1321175006#32, 1311263620#32, 1311271044#32, 3457240658#32, 1311263557#32, 1311271077#32, 1036007708#32, 1311263591#32, 2898340874#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 3458029138#32, 1311263553#32, 1311270945#32, 2898342924#32, 2898344974#32, 1311263586#32, 1311263588#32, 1847593943#32, 1321175006#32, 1311263589#32, 1311263552#32, 1311270912#32, 1311263587#32, 3942973471#32, 3456266570#32, 1847593945#32, 1321175006#32, 1311263584#32, 1311263590#32, 3456463277#32, 1846690389#32, 250667601#32, 1311263585#32, 3456397708#32, 1847593924#32, 3456332139#32, 1320754979#32, 3456201001#32, 3456135432#32, 1321175006#32, 2894144584#32, 1320623842#32, 3456594415#32, 3457500787#32, 2894146634#32, 3456528846#32, 1320558273#32, 2894148684#32, 2894150734#32, 1320427136#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-- Round key `i`. -/
def rk (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * i))
/-- Input block `i`. -/
def pt (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))

/-! ## GHASH -/

/-- The table entry at offset `o` from `x3`. -/
def tab (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc1 : List (BitVec 32) := [251716627#32, 1319509191#32, 251716625#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319246915#32, 1858045918#32, 1319181346#32, 251716626#32, 4043407551#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc2 : List (BitVec 32) := [1319509191#32, 1319443622#32, 4043391167#32, 1319378053#32, 1319312484#32, 1319181347#32, 1858045918#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc3 : List (BitVec 32) := [1319509191#32, 1858045918#32, 1319443622#32, 1319378053#32, 4043374783#32, 1319181348#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc4 : List (BitVec 32) := [4043358399#32, 1319509191#32, 1319443622#32, 1319181349#32, 1858045918#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc5 : List (BitVec 32) := [4043342015#32, 1319509191#32, 1035999352#32, 1319181350#32, 1858045918#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc6 : List (BitVec 32) := [1319181351#32, 1858045918#32, 4043325631#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Ends
/-! # The ends of the 256-bit encrypt kernel: the entry branch 0x0..0x8 and 0xf24..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wFin : List (BitVec 32) := [2453674017#32, 3506569249#32, 3405841377#32, 2856256486#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1035995252#32, 1846821524#32, 1279291482#32, 1310203328#32, 1310727465#32, 1310722344#32, 1847593950#32, 1860181833#32, 1031799326#32, 1848646920#32, 1275097161#32, 1846035728#32, 1324671260#32, 250929434#32, 1849433649#32, 1849302643#32, 774381072#32, 250995216#32, 1848647250#32, 4248830288#32, 1846624821#32, 3457240658#32, 250667581#32, 3458029138#32, 250667601#32, 1846690389#32, 3457242739#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wHead : List (BitVec 32) := [2432762858#32, 1279291904#32, 2852717541#32, 3535798319#32, 1325458463#32, 1310203391#32, 3506439333#32, 2457460901#32, 2332033189#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 2906680602#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 2906812699#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 2906877210#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 2906941724#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263620#32, 1311271044#32, 2907073818#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1321175006#32, 1036007708#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263586#32, 1311263585#32, 1311263588#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263584#32, 1311263589#32, 1311263590#32, 1311263591#32, 1311263587#32, 2336295940#32, 3942973471#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmAllKenc256.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

/-- Insert the 64-bit lane `e` (low bits) at lane `i`. -/
def setLane (d : BitVec 128) (i : Nat) (e : BitVec 128) : BitVec 128 :=
  (d &&& ~~~(((1#128 <<< 64) - 1#128) <<< (i * 64))) ||| (e <<< (i * 64))

/-- `BIF`: keep `d` where `m` is set, take `n` elsewhere. -/
def vbif (d n m : BitVec 128) : BitVec 128 := d ^^^ ((d ^^^ n) &&& ~~~m)

/-- `EOR` on the low halves (`.8b`). -/
def xor8 (a b : BitVec 128) : BitVec 128 := ((a ^^^ b).truncate 64).zeroExtend 128

/-- Lane-wise 32-bit subtraction. -/
def sub4s (vn vm : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 vn vm (fun a b => a - b)

namespace T

open Arm64

/-- `CSEL` after `CMP x, y`. -/
def csel64 (c : Arm64.CondCode) (x y a b : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds c (Arm64.AddWithCarry64 x (~~~y) true).2 = true then a else b

end T
end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wTail : List (BitVec 32) := [1847593925#32, 2906680602#32, 1321175006#32, 1310722378#32, 1847593926#32, 1321175006#32, 1310722477#32, 1036002421#32, 1036005496#32, 1847593927#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1846755955#32, 1310722312#32, 1311263585#32, 1311270945#32, 1310722345#32, 2906745116#32, 1311263587#32, 1311271011#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263586#32, 1311270978#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1848843528#32, 1310722411#32, 1311263590#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 2906812699#32, 1321740594#32, 1324998929#32, 1310722510#32, 1311263556#32, 1311271044#32, 1324867888#32, 1311263559#32, 1311271143#32, 251257107#32, 1321756968#32, 1324802397#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1848647217#32, 251126071#32, 1324671337#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1848777992#32, 1311263557#32, 1311271077#32, 251060566#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1324933394#32, 3458016817#32, 1311263591#32, 1311271143#32, 1321871741#32, 1321888106#32, 1311263589#32, 1311271077#32, 1849106035#32, 1311263587#32, 1311271011#32, 250929524#32, 251191576#32, 1849498954#32, 1310722444#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 2906877210#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1324736861#32, 250995029#32, 3457569395#32, 1849171538#32, 1311263621#32, 1311271077#32, 1310722543#32, 1322002864#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 3457513042#32, 1311263559#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 1035996277#32, 1035999352#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1324999048#32, 251257241#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 2906941724#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1324868010#32, 1322019244#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 251126199#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1848647052#32, 1324802507#32, 251060694#32, 1311263586#32, 1311270978#32, 1322133997#32, 1322150382#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 3457769075#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1848450510#32, 1311263616#32, 1311270912#32, 1324933520#32, 251191704#32, 1311263617#32, 1311270945#32, 1324671468#32, 1324736973#32, 250995157#32, 250929652#32, 3457696338#32, 3456641585#32, 2907009307#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 3456840241#32, 3457496658#32, 4248830288#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 250667581#32, 3457240658#32, 1311263623#32, 1311271143#32, 2907073818#32, 1846624821#32, 1311263618#32, 1311270978#32, 3458029138#32, 1311263617#32, 1311270945#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 250667601#32, 1311263619#32, 1311271011#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1846690389#32, 1311263556#32, 1311271044#32, 1321175006#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263584#32, 3457500787#32, 1311263589#32, 1311263585#32, 1311263587#32, 1311263588#32, 1311263591#32, 1311263586#32, 1311263590#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

/-- `Σ c_j • H^(len − j)`: the one-reduction sum of the aggregated GHASH. -/
def aggSum (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => Sp80038D.mul c (hpow H (cs.length + 1)) ^^^ aggSum H cs

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecAes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmAllKencMath

open Arm64 AesGcmDebian Fips197

/-- `AESE`'s byte permutation (ShiftRows). -/
def aesePerm (j : Nat) : Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].getD j 0

/-- Byte `j` of `AESMC n` (`MixColumns`), in the semantics' XOR order. -/
def mcByte (n : BitVec 128) (j : Nat) : BitVec 8 :=
  let b (k : Nat) : BitVec 8 := n.extractLsb' (8 * (4 * (j / 4) + k)) 8
  match j % 4 with
  | 0 => xtimes (b 0) ^^^ (xtimes (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3
  | 1 => b 0 ^^^ xtimes (b 1) ^^^ (xtimes (b 2) ^^^ b 2) ^^^ b 3
  | 2 => b 0 ^^^ b 1 ^^^ xtimes (b 2) ^^^ (xtimes (b 3) ^^^ b 3)
  | _ => (xtimes (b 0) ^^^ b 0) ^^^ b 1 ^^^ b 2 ^^^ xtimes (b 3)


/-! ## On byte lists -/

/-- The 16 bytes of a vector register, in memory order. -/
abbrev L16 (v : BitVec 128) : List (BitVec 8) := leBytes 16 v


/-! ## The cipher -/

/-- The register `v2` after `j` full rounds (`AESE` then `AESMC` with round key `K i`). -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => evalAesOp .AESMC (evalAesOp .AESE (wst K p j) (K j)) (evalAesOp .AESE (wst K p j) (K j))

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-- The eight bytes of `d` reversed. -/
def byteRev64 (d : BitVec 64) : BitVec 64 :=
  d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++
    d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++ d.extractLsb' 48 8 ++ d.extractLsb' 56 8

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

/-- The block bytes held by `v(8+j)`, as a GCM block. -/
def gblk (s : State) (j : Nat) : BitVec 128 :=
  blockOfBytes (leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wLoad : List (BitVec 32) := [2898338824#32, 2898340874#32, 3456135432#32, 1847593920#32, 1321175006#32, 3456201001#32, 3456332139#32, 1847593921#32, 1321175006#32, 2898342924#32, 2898344974#32, 3456266570#32, 3942973471#32, 1847593922#32, 1321175006#32, 2894144584#32, 2894146634#32, 1847593923#32, 1321175006#32, 3456397708#32, 3456594415#32, 3456528846#32, 3456463277#32, 2894148684#32, 1847593924#32, 2894150734#32, 1321175006#32]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through thirteen AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 14 in `v28`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

/-- The increment register built by `Head` (`ins v31.d[1], x15` with `x15 = 1 << 32`). -/
def fr_hone : BitVec 128 :=
  setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&&
    ((1#128 <<< 64) - 1#128))

/-! ## `Head` -/

/-! ## `Load` -/

/-- Output block `i` of `Load`: input XOR `v_i` XOR `v28` (`EOR3`). -/
def lct (s : State) (i : Nat) : BitVec 128 :=
  pt s i ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 28#5

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_GlueBack
/-! # The footprint comes back (port of `AesGcmDebianCtKenc/Frame.lean`, `Back.lean`)

`Dlt W m₀ m`: `m` has the permissions and anonymous bits of `m₀`, sets no new lazy-free byte, and
has the same bytes outside `W`. A run that changes only bytes of owned regions leaves a memory
satisfying the same separating conjunction with new contents of those regions (`back1`, `back4`).
Also: distinct pieces of a separating conjunction do not overlap (`disj_*`), and owned bytes that
are `Readable` as `y` hold `y` (`bytes_eq_of_readable`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

/-! ## Disjointness of the pieces -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_ProMem
/-! # Memory facts for the prologue: pairs of 64-bit stores below `sp` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def pro_pw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y

/-- The memory after the prologue's five `stp`s (`b = sp - 0x50`). -/
def proMem (m : Memory) (b : BitVec 64) (v : BitVec 5 → BitVec 128) : Memory :=
  pro_pw (pro_pw (pro_pw (pro_pw m b 0 ((v 8#5).truncate 64) ((v 9#5).truncate 64)) b 16 ((v 10#5).truncate 64)
    ((v 11#5).truncate 64)) b 32 ((v 12#5).truncate 64) ((v 13#5).truncate 64)) b 48
    ((v 14#5).truncate 64) ((v 15#5).truncate 64)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage1 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1019282441#32, 1324998929#32, 1846035739#32, 1846036242#32, 251716624#32, 774381435#32, 3456202025#32, 250798962#32, 251257107#32]
def iStage1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage2 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 251126042#32, 1846035739#32, 1324867868#32, 1019282441#32, 1849302643#32, 774381435#32, 251192187#32, 3456267561#32, 251716624#32, 1849368146#32, 1849433649#32]
def iStage2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage3 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324802332#32, 1849433649#32, 774381435#32, 1847068539#32, 1019282441#32, 251060506#32, 1324737403#32, 251716624#32, 1849302643#32, 1849368146#32, 3456333097#32]
def iStage3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x09#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage4 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 1324671260#32, 3456398633#32, 250929434#32, 774381435#32, 1849302643#32, 250995579#32, 251716624#32, 1849368146#32, 1849433649#32]
def iStage4 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage5 : List (BitVec 32) := [1285517385#32, 1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324998940#32, 1849433649#32, 774381435#32, 1035999352#32, 1847068539#32, 1019282441#32, 1324934011#32, 251257114#32, 3456464169#32, 251716624#32, 1849368146#32, 1849302643#32]
def iStage5 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage6 : List (BitVec 32) := [1035998327#32, 1847018231#32, 1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 251716624#32, 1324867868#32, 3456529705#32, 774381435#32, 1849433649#32, 251192187#32, 251126042#32, 1849368146#32, 1849302643#32]
def iStage6 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wStage7 : List (BitVec 32) := [1285517385#32, 1035997302#32, 1846952662#32, 1310722344#32, 1019282441#32, 1848646920#32, 251716624#32, 1846035739#32, 1324802332#32, 3456595241#32, 1849433649#32, 251060506#32, 774381435#32, 1035996277#32, 1849302643#32, 1847068539#32, 1324737403#32, 1849368146#32]
def iStage7 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll

def wTStart : List (BitVec 32) := [2907071608#32, 1847149369#32, 3405774981#32, 1019282440#32, 2906936436#32, 1846821524#32, 1846755952#32, 2907004022#32, 1846952662#32, 1847018231#32, 1320951709#32, 4043423935#32, 3456136457#32]
def iTStart : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x08#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x1d#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x08#5 0x09#5) :: []

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

/-- The tail blocks: block `0` absorbs the tag `Y`. -/
def tblk (Y : BitVec 128) (b : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  (if i = 0 then Y else 0) ^^^ b i

/-! ## Memory -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197
open AesGcmAllKenc256.T

/-- The mask of the last block from `x1` (the bit length). -/
def fmaskOf (x1 : BitVec 64) (v0 : BitVec 128) : BitVec 128 :=
  (setLane (setLane v0 0 ((((csel64 .LT (((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 1 ((((csel64 .LT (((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))

def fmask (s : State) : BitVec 128 := fmaskOf (s.regs.regs 1#5) (s.vregs.regs 0#5)

end AesGcmAllKenc256
end


