-- Prove2me | Definitions.hex_c5.hex_9c.Def_KdwB001
-- name    : KdwB001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T18:13:06.107198+00:00
-- url     : https://prove2.me/theorems/c59c938c-6af3-5201-b6dc-1c960709a6e0
-- title:
--   Definitions bundle KdwB001
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The declarations and their proofs are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 19 declarations of that development: 19 definitions. The definitions and types are `AesGcmKdw256.byteRev64`, `AesGcmKdw256.gblk`, `AesGcmKdw256.iBody`, `AesGcmKdw256.iEpi`, `AesGcmKdw256.iPro`, `AesGcmKdw256.wBody`, `AesGcmKdw256.wEpi`, `AesGcmKdw256.wFin`, `AesGcmKdw256.wHead`, `AesGcmKdw256.wPro`, `AesGcmKdw256.wStage1`, `AesGcmKdw256.wStage2`, `AesGcmKdw256.wStage3`, `AesGcmKdw256.wStage4`, `AesGcmKdw256.wStage5`, `AesGcmKdw256.wStage6`, `AesGcmKdw256.wStage7`, `AesGcmKdw256.wTStart`, `AesGcmKdw256.wTail`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `K256.BodyChain`, `K256.Ends`, `K256.FinChain`, `K256.HeadChain`, `K256.LoopMath`, `K256.Stage1Chain`, `K256.Stage2Chain`, `K256.Stage3Chain`, `K256.Stage4Chain`, `K256.Stage5Chain`, `K256.Stage6Chain`, `K256.Stage7Chain`, `K256.TStartChain`, `K256.TailChain`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the bundle `KdwB002`; the statement `AesGcmKdw256.chainBody`; the proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, `AesGcmKdw256.chainBody`, `AesGcmKdw256.goTStart`, `AesGcmKdw256.reachHead`, `AesGcmKdw256.rev64_ext8`, `AesGcmKdw256.seg_ghash` and `AesGcmKdw256.tail_run_nl`.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness; definitions carved from that development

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
-- module Solutions.AesGcmDebianKdec.K256.BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wBody : List (BitVec 32) := [1847593925#32, 2906680602#32, 1321175006#32, 1310722345#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1847593926#32, 1321175006#32, 1310722312#32, 1846755955#32, 1310722444#32, 1310722411#32, 1847593927#32, 1310722543#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 2906745116#32, 1848843528#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1310722378#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263586#32, 1311270978#32, 1321740594#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 251257107#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 2906812699#32, 1324802397#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1324867888#32, 251126071#32, 1311263557#32, 1311271077#32, 1311263558#32, 1311271110#32, 1324998929#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1321756968#32, 1324671337#32, 1311263554#32, 1311270978#32, 1848647217#32, 1311263589#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1036002421#32, 1036005496#32, 1848777992#32, 251060566#32, 2906877210#32, 1311263621#32, 1311271077#32, 1849106035#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 3458016817#32, 1321871741#32, 1310722477#32, 1324933394#32, 251191576#32, 1321888106#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263620#32, 1311271044#32, 1322002864#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1849498954#32, 250929524#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1324736861#32, 250995029#32, 3457569395#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1310722510#32, 1849171538#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 2906941724#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 3457513042#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1035996277#32, 1035999352#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1324999048#32, 251257241#32, 1322019244#32, 1311263621#32, 1311271077#32, 1324868010#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 251126199#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1324802507#32, 1322133997#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 2907009307#32, 251060694#32, 1322150382#32, 1321175006#32, 3456641585#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1848450510#32, 1311263557#32, 1311271077#32, 2898338824#32, 1848647052#32, 1311263559#32, 1311271143#32, 1324736973#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1324933520#32, 251191704#32, 1324671468#32, 250929652#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 250995157#32, 1311263552#32, 1311270912#32, 3457769075#32, 1311263556#32, 1311271044#32, 3457696338#32, 3456840241#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 3457569395#32, 1847593940#32, 4248830288#32, 1321175006#32, 1311263617#32, 1311270945#32, 2907073818#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 3457496658#32, 1847593942#32, 1311263618#32, 1311270978#32, 2898340874#32, 1311263623#32, 1311271143#32, 1846624821#32, 1311263621#32, 1311271077#32, 1321175006#32, 1311263619#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1847593943#32, 1321175006#32, 250667581#32, 3457240658#32, 1311263553#32, 1311270945#32, 1311263620#32, 1311271044#32, 1036007708#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 3458029138#32, 1311263552#32, 1311270912#32, 1311263556#32, 1311271044#32, 2898342924#32, 1311263585#32, 1311263586#32, 2898344974#32, 1311263584#32, 1311263589#32, 1847593945#32, 3456266562#32, 3456200993#32, 1846690389#32, 1311263591#32, 1321175006#32, 250667601#32, 1311263588#32, 3456463269#32, 3456135424#32, 1311263587#32, 2894136384#32, 1320427136#32, 3456397700#32, 3457500787#32, 3456332131#32, 2894138434#32, 1320754979#32, 1320623842#32, 1311263590#32, 1320558273#32, 2894140484#32, 3456594407#32, 3456528838#32, 1847593924#32, 1321175006#32, 3942973471#32, 2894142534#32]
def iBody : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1c#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x09#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1c#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1c#5 0x08#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1c#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1c#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1c#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1c#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Ends
/-! # The ends of the 256-bit decrypt kernel: the entry branch 0x0..0x8 and 0x1248..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw256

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

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wFin : List (BitVec 32) := [1279291482#32, 2856256486#32, 2453674017#32, 3506569249#32, 1847593950#32, 1031799326#32, 3405841377#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1310203328#32, 1310727465#32, 1035995252#32, 1846821524#32, 1860181836#32, 1310722344#32, 1848646920#32, 1846035728#32, 1324671260#32, 774381072#32, 250929434#32, 1849433649#32, 250995216#32, 1848647250#32, 4248830288#32, 1849302643#32, 250667573#32, 1848843822#32, 1846624817#32, 1275097164#32, 1848516178#32, 1848974901#32, 1848974930#32, 250667601#32, 1846690386#32, 1848712819#32, 1848778355#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wHead : List (BitVec 32) := [2432762858#32, 1279291904#32, 3535798319#32, 1325458463#32, 1310203391#32, 2852717541#32, 3506439333#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 2906680602#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1311263552#32, 1311270912#32, 1847593925#32, 1321175006#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 2906812699#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 2906877210#32, 1311263620#32, 1311271044#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 2906941724#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 2457460901#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263554#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 2336295940#32, 2332033189#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 2907073818#32, 1311263616#32, 1311270912#32, 1321175006#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 3942973471#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263589#32, 1311263585#32, 1311263586#32, 1311263584#32, 1311263588#32, 1311263590#32, 1311263587#32, 1311263591#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wTail : List (BitVec 32) := [2906680602#32, 1847593925#32, 1321175006#32, 1310722444#32, 1036002421#32, 1036005496#32, 1847593926#32, 1310722312#32, 1321175006#32, 1846755955#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1310722345#32, 1847593927#32, 1310722378#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1311263558#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 2906745116#32, 1311263584#32, 1311270912#32, 1848843528#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1324867888#32, 1321740594#32, 251257107#32, 1310722411#32, 251126071#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1324998929#32, 1311263616#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1310722510#32, 1311263552#32, 1311270912#32, 1311263618#32, 1311270978#32, 1311263558#32, 1311271110#32, 1324802397#32, 1321756968#32, 1311263620#32, 1311271044#32, 2906812699#32, 1311263553#32, 1311270945#32, 1324671337#32, 1311263554#32, 1311270978#32, 1848647217#32, 1848777992#32, 1311263556#32, 1311271044#32, 251060566#32, 1311263555#32, 1311271011#32, 3458016817#32, 1321871741#32, 1321888106#32, 1324933394#32, 250929524#32, 1849106035#32, 251191576#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 3457569395#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263591#32, 1311271143#32, 1311263586#32, 1311270978#32, 1311263590#32, 1311271110#32, 1849171538#32, 1849498954#32, 1311263623#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263617#32, 1311270945#32, 1324736861#32, 1311263622#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 250995029#32, 1311263616#32, 1311270912#32, 1311263621#32, 1311271077#32, 2906877210#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1310722543#32, 1310722477#32, 3457513042#32, 1322002864#32, 1311263552#32, 1311270912#32, 1035996277#32, 1035999352#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1324999048#32, 1324868010#32, 251257241#32, 1322019244#32, 251126199#32, 1322133997#32, 1311263591#32, 1311271143#32, 1324802507#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 2906941724#32, 251060694#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 3456641585#32, 1311263584#32, 1311270912#32, 1322150382#32, 1311263587#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263622#32, 1311271110#32, 1311263619#32, 1311271011#32, 1311263556#32, 1311271044#32, 1848647052#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1848450510#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1324933520#32, 1311263618#32, 1311270978#32, 251191704#32, 1324671468#32, 1324736973#32, 250995157#32, 250929652#32, 2907009307#32, 3457769075#32, 3457696338#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 3456840241#32, 3457569395#32, 4248830288#32, 3457496658#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 3457240658#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 2907073818#32, 1846624821#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 250667581#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263555#32, 1311271011#32, 3458029138#32, 1311263587#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 250667601#32, 1311263556#32, 1311271044#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263588#32, 1846690389#32, 1311263557#32, 1311271077#32, 1311263590#32, 1311263586#32, 1311263585#32, 1311263589#32, 3457500787#32, 1321175006#32, 1311263591#32, 1311263584#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256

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

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage1 : List (BitVec 32) := [1310722344#32, 1019282441#32, 1285517388#32, 1846036242#32, 1848646920#32, 1846035739#32, 3456202028#32, 1324998929#32, 774381435#32, 251716624#32, 251257107#32, 250798962#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage2 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1019282441#32, 251716624#32, 1846035739#32, 1285517388#32, 1324867868#32, 251126042#32, 3456267564#32, 1849302643#32, 774381435#32, 251192187#32, 1849368146#32, 1849433649#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage3 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1324802332#32, 1846035739#32, 1019282441#32, 774381435#32, 1285517388#32, 251060506#32, 1847068539#32, 1324737403#32, 1849433649#32, 3456333100#32, 1849302643#32, 1849368146#32, 251716624#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage4 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 1019282441#32, 251716624#32, 250929434#32, 1324671260#32, 774381435#32, 1849433649#32, 250995579#32, 1849302643#32, 1285517388#32, 1849368146#32, 3456398636#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage5 : List (BitVec 32) := [1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1019282441#32, 1035999352#32, 1846035739#32, 1285517388#32, 3456464172#32, 774381435#32, 1847068539#32, 251257114#32, 1324998940#32, 251716624#32, 1324934011#32, 1849302643#32, 1849433649#32, 1849368146#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage6 : List (BitVec 32) := [1310722344#32, 1035998327#32, 1847018231#32, 1019282441#32, 1848646920#32, 1846035739#32, 251126042#32, 1285517388#32, 3456529708#32, 774381435#32, 1849302643#32, 251716624#32, 251192187#32, 1324867868#32, 1849368146#32, 1849433649#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wStage7 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 1035997302#32, 1846952662#32, 774381435#32, 1019282441#32, 1285517388#32, 1035996277#32, 251060506#32, 1847068539#32, 1849302643#32, 3456595244#32, 1324802332#32, 1324737403#32, 251716624#32, 1849433649#32, 1849368146#32]

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianKdec.K256.TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmDebian

def wTStart : List (BitVec 32) := [1846755952#32, 3405774981#32, 4043423935#32, 1019282441#32, 2907071608#32, 1847149369#32, 1320951709#32, 2906936436#32, 1846821524#32, 3456136492#32, 2907004022#32, 1846952662#32, 1847018231#32]

end AesGcmKdw256
end


