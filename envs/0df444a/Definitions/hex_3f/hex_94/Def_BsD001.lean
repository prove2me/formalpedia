-- Prove2me | Definitions.hex_3f.hex_94.Def_BsD001
-- name    : BsD001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:06.659043+00:00
-- url     : https://prove2.me/theorems/3f943888-8adf-5907-b339-8ca5e7c14e08
-- title:
--   Definitions bundle BsD001
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 14 declarations of that development: 8 definitions and 6 theorems. The definitions and types are `AesGcmDebianAll.Bs.stdRegs`, `AesGcmDebianAll.Bs.tblByte`, `AesGcmDebianAll.Bs.ttS`, `AesGcmDebianAll.Bs.ttv`, `AesGcmDebianAll.Bs.x63`, `AesGcmPlain.writeBlocks`, `AesGcmPort.byte`, `Arm64.Heap.upd`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Bsaes.MathBits`, `Bsaes.MathDefs`, `Bsaes.MathS`, `Fw.Pieces`, `Fw.Port.Bytes`, `Fw.Port.Steps`, `Fw.SepCore`, `Plain.PBase`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the bundle `BsD002`; the statements `AesGcmDebianAll.Bs.KC.body_bs`, `AesGcmDebianAll.Bs.layerA_pf_bs`, `AesGcmDebianAll.Bs.rnd_last_bs` and `AesGcmDebianAll.Bs.rnd_mid_bs`; the proofs of `AesGcmDebianAll.Bs.KC.body_bs`, `AesGcmDebianAll.Bs.Main.big_ok_bs` and `AesGcmDebianAll.Bs.layerA_pf_bs`.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

def tblByte (t idx : BitVec 128) (i : Nat) : BitVec 128 :=
  if ((idx >>> (i * 8)) &&& 0xff#128).toNat < 16 then
    (t >>> ((((idx >>> (i * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128 else 0#128

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

/-! ## Byte lists -/

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathDefs
/-! # The Blueprint's definitions (verbatim from `MathBP.lean`, which cannot be imported here
because `Math.lean` restates its theorems under the same names). -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def stdRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Every byte XORed with `0x63`. -/
def x63 (s : List (BitVec 8)) : List (BitVec 8) := s.map (· ^^^ 0x63#8)

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathS
/-! # `layerS_pf`: the S-box gates, by truth tables

`segS` only uses bitwise operations, so at every bit position the registers are Boolean
functions of the eight input bits at that position; we track them as 256-bit truth tables. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-- Truth table of input bit `j`. -/
def ttv (j : Nat) : Nat := [77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480].getD j 0

/-- Truth table of bit `j` of `S-box ⊕ 0x63`. -/
def ttS (j : Nat) : Nat := [80005173236755174428883149719423104947696813760229533233019839686860413833490, 25130588744589957285616741228201929801422165203283222371841043706786913977218, 77899781555780712087428354663863749943532708844197633240336902023440281154758, 35559311863511561256827396651372830020175901408093338897568891125994138458218, 109489108607595781312426439679406048131202684847580869272659506983986888487198, 77482813739624316713185351484964016180051564711908473541798532212505503539840, 100468720191339751983714775026463740339054223857976390729841760071048096795392, 37187919993720582648705706327880932966572362584316185631786642093119712489616].getD j 0

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.SepCore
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
-- module Solutions.AesGcmDebianAllBsC.Fw.Pieces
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

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Port.Steps
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Port.Bytes
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllBsC.Plain.PBase
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## Stores -/

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end


