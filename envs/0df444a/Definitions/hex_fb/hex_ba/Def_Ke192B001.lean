-- Prove2me | Definitions.hex_fb.hex_ba.Def_Ke192B001
-- name    : Ke192B001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T20:29:43.327153+00:00
-- url     : https://prove2.me/theorems/fbba2f7f-1446-52c2-ba25-887850261581
-- title:
--   Definitions bundle Ke192B001
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 40 declarations of that development: 37 definitions and 3 theorems. The definitions and types are `AesGcmKenc192.T.csel64`, `AesGcmKenc192.byteRev64`, `AesGcmKenc192.fmask`, `AesGcmKenc192.fmaskOf`, `AesGcmKenc192.fmem1`, `AesGcmKenc192.fr_hone`, `AesGcmKenc192.gblk`, `AesGcmKenc192.iEpi`, `AesGcmKenc192.iHead`, `AesGcmKenc192.iPro`, `AesGcmKenc192.iStage6`, `AesGcmKenc192.iStage7`, `AesGcmKenc192.iTStart`, `AesGcmKenc192.setLane`, `AesGcmKenc192.sub4s`, `AesGcmKenc192.vbif`, `AesGcmKenc192.wBody`, `AesGcmKenc192.wCasc1`, `AesGcmKenc192.wCasc6`, `AesGcmKenc192.wCasc7`, `AesGcmKenc192.wEpi`, `AesGcmKenc192.wFin`, `AesGcmKenc192.wHead`, `AesGcmKenc192.wLoad`, `AesGcmKenc192.wPro`, `AesGcmKenc192.wStage1`, `AesGcmKenc192.wStage2`, `AesGcmKenc192.wStage3`, `AesGcmKenc192.wStage4`, `AesGcmKenc192.wStage5`, `AesGcmKenc192.wStage6`, `AesGcmKenc192.wStage7`, `AesGcmKenc192.wTStart`, `AesGcmKenc192.wTail`, `AesGcmKenc192.xor8`, `Arm64.Heap.upd`, `Arm64.unpack64`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Fw_Pieces`, `Fw_SepCore`, `Kenc192_BodyChain`, `Kenc192_Casc1Chain`, `Kenc192_Casc6Chain`, `Kenc192_Casc7Chain`, `Kenc192_Ends`, `Kenc192_FinChain`, `Kenc192_FrontMath`, `Kenc192_HeadChain`, `Kenc192_LoadChain`, `Kenc192_LoopMath`, `Kenc192_Stage1Chain`, `Kenc192_Stage2Chain`, `Kenc192_Stage3Chain`, `Kenc192_Stage4Chain`, `Kenc192_Stage5Chain`, `Kenc192_Stage6Chain`, `Kenc192_Stage7Chain`, `Kenc192_Sym2`, `Kenc192_TStartChain`, `Kenc192_TailChain`, `Kenc192_TlFinM`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the bundle `Ke192B002`; the statements `AesGcmKenc192.head_regs_e192`, `AesGcmKenc192.head_x_e192`, `AesGcmKenc192.reachHead_e192` and `AesGcmKenc192.renv_of_e192`; the proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, `AesGcmKenc192.fr_xi_block_e192`, `AesGcmKenc192.renv_of_e192`, `AesGcmKenc192.seg_ghash_e192` and `AesGcmKenc192.si_c_e192`.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmKencC192.Fw_SepCore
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
-- module Solutions.AesGcmKencC192.Fw_Pieces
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
-- module Solutions.AesGcmKencC192.Kenc192_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wBody : List (BitVec 32) := [1310722444#32, 2906680602#32, 1310722378#32, 1847593925#32, 1321175006#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1846755955#32, 1310722312#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1310722345#32, 1847593926#32, 1321175006#32, 1848843528#32, 1310722411#32, 1310722477#32, 1311263552#32, 1311270912#32, 1847593927#32, 1311263553#32, 1311270945#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 2906745116#32, 1324998929#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1324867888#32, 251126071#32, 1321740594#32, 1311263587#32, 1311271011#32, 1036002421#32, 1036005496#32, 1324802397#32, 251257107#32, 1321756968#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1848647217#32, 1311263590#32, 1311271110#32, 1311263591#32, 1311271143#32, 1324671337#32, 1848777992#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263620#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263553#32, 1311270945#32, 3458016817#32, 251060566#32, 1311263623#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263618#32, 1311270978#32, 1321871741#32, 1311263616#32, 1311270912#32, 1321888106#32, 1311263555#32, 1311271011#32, 2906812699#32, 1311263552#32, 1311270912#32, 1849106035#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1324933394#32, 251191576#32, 250929524#32, 1311263557#32, 1311271077#32, 1849498954#32, 1322002864#32, 1849171538#32, 1311263558#32, 1311271110#32, 3457569395#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263559#32, 1311271143#32, 1324736861#32, 1311263590#32, 1311271110#32, 1311263554#32, 1311270978#32, 250995029#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 3457513042#32, 1311263620#32, 1311271044#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 2906877210#32, 1311263618#32, 1311270978#32, 1310722543#32, 1310722510#32, 1324999048#32, 251257241#32, 1311263621#32, 1311271077#32, 1322019244#32, 1311263622#32, 1311271110#32, 1035996277#32, 1035999352#32, 1311263617#32, 1311270945#32, 1324868010#32, 1848647052#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 251126199#32, 1311263556#32, 1311271044#32, 1322133997#32, 1311263552#32, 1311270912#32, 1311263555#32, 1311271011#32, 1324802507#32, 251060694#32, 1322150382#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263586#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263590#32, 1311271110#32, 1848450510#32, 1324933520#32, 2906941724#32, 251191704#32, 1311263588#32, 1311271044#32, 1324671468#32, 1311263589#32, 1311271077#32, 3457696338#32, 1311263591#32, 1311271143#32, 1321175006#32, 4248830288#32, 3456641585#32, 1311263584#32, 1311270912#32, 1324736973#32, 250929652#32, 1311263587#32, 1311271011#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 3457769075#32, 1311263585#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263618#32, 1311270978#32, 250995157#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 2907009307#32, 3457569395#32, 1847593940#32, 1321175006#32, 1311263554#32, 1311270978#32, 3457496658#32, 3456840241#32, 1311263558#32, 1311271110#32, 1311263555#32, 1311271011#32, 2898338824#32, 250667573#32, 1847593942#32, 1311263552#32, 1311270912#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 3457240658#32, 1311263557#32, 1311271077#32, 1321175006#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1036005658#32, 1846624829#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 2898340874#32, 1311263620#32, 3458029138#32, 2898342924#32, 2898344974#32, 1311263618#32, 1311263585#32, 1311270945#32, 1847593943#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 250667601#32, 1311263590#32, 1311271110#32, 1311263621#32, 1321175006#32, 1311263623#32, 1311263616#32, 3456395660#32, 1311263622#32, 1311263619#32, 1311263617#32, 1847593945#32, 1321175006#32, 3456592367#32, 3456264522#32, 3456133384#32, 1320623842#32, 3456198953#32, 1320558273#32, 2894144584#32, 1846690389#32, 3456526798#32, 1320427136#32, 1847593924#32, 1321175006#32, 3456461229#32, 3457242739#32, 3456330091#32, 1320754979#32, 2894146634#32, 2894148684#32, 3942973471#32, 2894150734#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wCasc1 : List (BitVec 32) := [4043407551#32, 1319509191#32, 251716625#32, 1319443622#32, 251716627#32, 1858045918#32, 1319378053#32, 1319312484#32, 1319246915#32, 1319181346#32, 251716626#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wCasc6 : List (BitVec 32) := [1858045918#32, 4043325631#32, 1319181351#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Ends
/-! # The ends of the 192-bit encrypt kernel: the entry branch 0x0..0x8 and 0xf24..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmDebian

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

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wFin : List (BitVec 32) := [2856256486#32, 2453674017#32, 3506569249#32, 3405841377#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2592518381#32, 2594156750#32, 1310203328#32, 1035995252#32, 1846821524#32, 1279291482#32, 1309154720#32, 1310727465#32, 1310722344#32, 1860181833#32, 1275097161#32, 1848646920#32, 1846035728#32, 1324671260#32, 1849433649#32, 250929434#32, 774381072#32, 250995216#32, 1848647250#32, 4248830288#32, 1849302643#32, 1846624821#32, 1847593950#32, 1031799326#32, 3457240658#32, 250667581#32, 3458029138#32, 250667601#32, 1846690389#32, 3457242739#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wHead : List (BitVec 32) := [2432762858#32, 2852717541#32, 1279291904#32, 3535798319#32, 1325458463#32, 1310203391#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 3506439333#32, 2457460901#32, 1847593925#32, 1321175006#32, 2906680602#32, 2332033189#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 2906745116#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263622#32, 1311271110#32, 2906812699#32, 1311263556#32, 1311271044#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263617#32, 1311270945#32, 2906877210#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263621#32, 1311271077#32, 1311263622#32, 1311271110#32, 1311263619#32, 1311271011#32, 1321175006#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 2906941724#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 1311263622#32, 1311271110#32, 2336295940#32, 3942973471#32, 1311263555#32, 1311271011#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263556#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263622#32, 1311263619#32, 1311263620#32, 1311263623#32, 1036005658#32, 1311263617#32, 1311263621#32, 1311263618#32, 1311263616#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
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
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKenc192.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKenc192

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
end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wTail : List (BitVec 32) := [1847593925#32, 2906680602#32, 1321175006#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1310722312#32, 1846755955#32, 1847593926#32, 1321175006#32, 1036002421#32, 1036005496#32, 1310722411#32, 1310722378#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1848843528#32, 1847593927#32, 1310722345#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1324867888#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263556#32, 1311271044#32, 1324998929#32, 1311263590#32, 1311271110#32, 251257107#32, 1321740594#32, 1321756968#32, 1311263559#32, 1311271143#32, 2906745116#32, 251126071#32, 1848647217#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1848777992#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1324671337#32, 1324802397#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 251060566#32, 1311263621#32, 1311271077#32, 1849106035#32, 250929524#32, 1311263623#32, 1311271143#32, 3458016817#32, 1311263557#32, 1311271077#32, 1321871741#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1324933394#32, 1321888106#32, 1311263619#32, 1311271011#32, 1310722477#32, 1310722510#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1849498954#32, 251191576#32, 2906812699#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1849171538#32, 3457569395#32, 1311263559#32, 1311271143#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1311263555#32, 1311271011#32, 1324736861#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263556#32, 1311271044#32, 1310722444#32, 1311263552#32, 1311270912#32, 250995029#32, 1311263590#32, 1311271110#32, 1322002864#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 3457513042#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263586#32, 1311270978#32, 1311263616#32, 1311270912#32, 1310722543#32, 1035996277#32, 1035999352#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 2906877210#32, 1324802507#32, 1324999048#32, 251257241#32, 1311263620#32, 1311271044#32, 1322019244#32, 1324868010#32, 251126199#32, 251060694#32, 1322133997#32, 1848647052#32, 1322150382#32, 1311263621#32, 1311271077#32, 1311263553#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1848450510#32, 1311263619#32, 1311271011#32, 1324933520#32, 251191704#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 3457696338#32, 1311263554#32, 1311270978#32, 3456641585#32, 1311263589#32, 1311271077#32, 1311263558#32, 1311271110#32, 4248830288#32, 1311263555#32, 1311271011#32, 1324736973#32, 1311263584#32, 1311270912#32, 3457769075#32, 1324671468#32, 250995157#32, 250929652#32, 1311263588#32, 1311271044#32, 1311263586#32, 1311270978#32, 2906941724#32, 1311263587#32, 1311271011#32, 3457496658#32, 3457569395#32, 3456840241#32, 3457240658#32, 1846624829#32, 1311263591#32, 1311271143#32, 250667573#32, 1311263621#32, 1311271077#32, 1311263617#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263618#32, 1311270978#32, 3458029138#32, 1311263619#32, 1311271011#32, 1311263557#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263555#32, 1311271011#32, 2907009307#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1846690389#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 250667601#32, 1036005658#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 3457242739#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263617#32, 1311263623#32, 1311263588#32, 1311271044#32, 1311263619#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 1321175006#32, 1311263618#32, 1311263616#32, 1311263622#32, 1311263620#32, 1311263621#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmDebian Sp80038D Fips197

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

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wLoad : List (BitVec 32) := [2898338824#32, 2898340874#32, 2898342924#32, 2898344974#32, 3456133384#32, 1847593920#32, 1321175006#32, 3456330091#32, 3456198953#32, 1847593921#32, 1321175006#32, 3456395660#32, 3456461229#32, 3456592367#32, 2894144584#32, 3456264522#32, 1847593922#32, 1321175006#32, 2894146634#32, 3942973471#32, 1847593923#32, 1321175006#32, 3456526798#32, 2894148684#32, 1847593924#32, 2894150734#32, 1321175006#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through eleven AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 12 in `v26`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmDebian Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

/-- The increment register built by `Head` (`ins v31.d[1], x15` with `x15 = 1 << 32`). -/
def fr_hone : BitVec 128 :=
  setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&&
    ((1#128 <<< 64) - 1#128))

/-! ## `Head` -/

/-! ## `Load` -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage1 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1846036242#32, 1848646920#32, 1846035739#32, 1019282441#32, 774381435#32, 251716624#32, 251257107#32, 1324998929#32, 250798962#32, 3456202025#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage2 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 251126042#32, 3456267561#32, 251716624#32, 1324867868#32, 774381435#32, 251192187#32, 1849433649#32, 1849302643#32, 1849368146#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage3 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 1019282441#32, 1324802332#32, 774381435#32, 1849433649#32, 1847068539#32, 251060506#32, 1849302643#32, 1324737403#32, 3456333097#32, 251716624#32, 1849368146#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage4 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1019282441#32, 1324671260#32, 1846035739#32, 250929434#32, 1849433649#32, 774381435#32, 251716624#32, 1849302643#32, 250995579#32, 1849368146#32, 3456398633#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage5 : List (BitVec 32) := [1035999352#32, 1285517385#32, 1310722344#32, 1848646920#32, 251716624#32, 1019282441#32, 1036000377#32, 1847149369#32, 1846035739#32, 3456464169#32, 774381435#32, 1847068539#32, 251257114#32, 1324998940#32, 1324934011#32, 1849302643#32, 1849368146#32, 1849433649#32]

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage6 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1035998327#32, 1847018231#32, 1848646920#32, 1019282441#32, 1846035739#32, 774381435#32, 251126042#32, 1324867868#32, 251716624#32, 251192187#32, 1849302643#32, 1849433649#32, 1849368146#32, 3456529705#32]
def iStage6 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x09#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wStage7 : List (BitVec 32) := [1035997302#32, 1846952662#32, 1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 251060506#32, 1849302643#32, 1324802332#32, 774381435#32, 1019282441#32, 1035996277#32, 1847068539#32, 3456595241#32, 1324737403#32, 251716624#32, 1849368146#32, 1849433649#32]
def iStage7 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmDebian

def wTStart : List (BitVec 32) := [2906936436#32, 1846821524#32, 3405774981#32, 1019282440#32, 2907071608#32, 1847149369#32, 1320820573#32, 2907004022#32, 1846952662#32, 1847018231#32, 4043423935#32, 3456136457#32, 1846755952#32]
def iTStart : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x08#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x1d#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x08#5 0x09#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmDebian Sp80038D Fips197
open AesGcmKenc192.T

/-- The mask of the last block from `x1` (the bit length). -/
def fmaskOf (x1 : BitVec 64) (v0 : BitVec 128) : BitVec 128 :=
  (setLane (setLane v0 1 ((((csel64 .LT (((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - ((x1 &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))

def fmask (s : State) : BitVec 128 := fmaskOf (s.regs.regs 1#5) (s.vregs.regs 0#5)
/-- Memory after the last output block (the 192-bit kernel stores it before the counter). -/
def fmem1 (s : State) : Memory :=
  Memory.write128 s.mem (s.regs.regs 2#5)
    (vbif ((s.vregs.regs 9#5) &&& fmask s) (Memory.read128 s.mem (s.regs.regs 2#5)) (fmask s))

end AesGcmKenc192
end


