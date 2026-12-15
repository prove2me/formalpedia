-- Prove2me | Definitions.hex_80.hex_40.Def_Q837L000
-- name    : Q837L000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T13:29:20.463185+00:00
-- url     : https://prove2.me/theorems/804040a9-75df-5247-96ce-c04c1d25aa62
-- title:
--   Definitions bundle Q837L000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 323 declarations of that development: 262 definitions, 38 inductive types or structures and 23 theorems. The definitions and types are `Q772.Apart`, `Q772.Clean`, `Q772.Code`, `Q772.Good`, `Q772.InSet`, `Q772.Off`, `Q772.RwN`, `Q772.Wrote`, `Q772.ldVal`, `Q772.word`, `Q812AM3.AC`, `Q812AM3.APost`, `Q812AM3.APre`, `Q812AM3.AmNat`, `Q812AM3.B1G`, `Q812AM3.CarveW`, `Q812AM3.CtxMut`, `Q812AM3.CtxW`, `Q812AM3.InitK`, `Q812AM3.LI`, `Q812AM3.LIn`, `Q812AM3.M0I`, `Q812AM3.NPArgs`, `Q812AM3.NPH`, `Q812AM3.PopW`, `Q812AM3.QA`, `Q812AM3.R28`, `Q812AM3.R398`, `Q812AM3.Rel`, `Q812AM3.S5`, `Q812AM3.SA0`, `Q812AM3.SA1`, `Q812AM3.SA2`, `Q812AM3.SA3`, `Q812AM3.SA4`, `Q812AM3.SF`, `Q812AM3.SlotAt`, `Q812AM3.SlotNat`, `Q812AM3.SlotOf`, `Q812AM3.SlowB1` and 260 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q772.Common`, `Q772.Exec`, `Q772.Mem`, `Q772.Wrote`, `Q812.AllocMetaV3_A`, `Q812.AllocMetaV3_B`, `Q812.AllocMetaV3_C`, `Q812.AllocMetaV3_D`, `Q812.AllocMetaV3_E`, `Q812.AllocMetaV3_F`, `Q812.AllocMetaV3_G`, `Q812.AllocMetaV3_K`, `Q812.AllocMetaV3_M`, `Q812.AllocMetaV3_P`, `Q812.AllocMetaV3_Q`, `Q812.AllocMetaV3_R`, `Q812.AllocMetaV3_S`, `Q812.AllocMetaV3_T`, `Q812.AllocMetaV3_U`, `Q812.AllocMetaV3_V`, `Q812.AllocMetaV3_W`, `Q812.AllocMetaV3_X`, `Q812.AllocMetaV3_Z`, `Q812.AllocMetaV3_ZB`, `Q812.AllocMetaV3_ZC`, `Q812.AllocMetaV3_ZD`, `Q812.AllocMetaV3_ZF`, `Q812.AllocMetaV3_ZH`, `Q812.AllocMetaV3_ZJ`, `Q812.AllocMetaV3_ZK`, `Q812.AllocMetaV3_ZL`, `Q812.AllocMetaV3_ZM`, `Q812.AllocMetaV3_ZN`, `Q812.AllocMetaV3_ZO`, `Q812.AllocMetaV3_ZP`, `Q812.AllocMetaV3_ZR`, `Q812.AllocMetaV3_ZS`, `Q812.AllocMetaV3_ZT`, `Q812.AllocMetaV3_ZU`, `Q812.AllocMetaV3_ZW`, `Q812.AllocMetaV3_ZZA`, `Q812.AllocMetaV3_ZZE`, `Q812.AllocMetaV3_ZZF`, `Q812.AllocMetaV4_A`, `Q812.Calloc1`, `Q812.Calloc2`, `Q812.Calloc3`, `Q812.CoreFree3`, `Q812.CoreFree4`, `Q812.CoreFree7`, `Q812.CoreFreeV4_12`, `Q812.CoreFreeV4_23`, `Q812.CoreImplD5`, `Q812.CoreImplS`, `Q812.Frame2`, `Q812.L2Kern`, `Q812.L2Mmap`, `Q812.L2Step`, `Q812.L2Sub`, `Q812.L2Wrap`, `Q812.NtFree_A2`, `Q812.NtFree_E1`, `Q812.NtFree_E2`, `Q812.NtFree_E3`, `Q812.NtFree_E4`, `Q812.NtFree_E6`, `Q812.NtFree_F1a`, `Q812.NtFree_Fin`, `Q812.NtFree_K10`, `Q812.NtFree_K11`, `Q812.NtFree_K12`, `Q812.NtFree_K13`, `Q812.NtFree_K15`, `Q812.NtFree_K16`, `Q812.NtFree_K17`, `Q812.NtFree_K18`, `Q812.NtFree_K19`, `Q812.NtFree_K20`, `Q812.NtFree_K4`, `Q812.NtFree_K5`, `Q812.NtFree_K6`, `Q812.NtFree_K7`, `Q812.NtFree_K8`, `Q812.NtFree_M1`, `Q812.NtFree_M2`, `Q812.NtFree_N1`, `Q812.NtFree_N12`, `Q812.NtFree_N13`, `Q812.NtFree_N15`, `Q812.NtFree_N19`, `Q812.NtFree_N2`, `Q812.NtFree_N20`, `Q812.NtFree_N22`, `Q812.NtFree_N23`, `Q812.NtFree_N24`, `Q812.NtFree_N25`, `Q812.NtFree_N29`, `Q812.NtFree_N31`, `Q812.NtFree_N36`, `Q812.NtFree_N4`, `Q812.NtFree_N5`, `Q812.NtFree_N6`, `Q812.NtFree_N8`, `Q812.NtFree_N9`, `Q812.NtFree_P1`, `Q812.NtFree_R1`, `Q812.NtFree_R11`, `Q812.NtFree_R13`, `Q812.NtFree_R14`, `Q812.NtFree_R2`, `Q812.NtFree_R23`, `Q812.NtFree_R27`, `Q812.NtFree_R28`, `Q812.NtFree_R30`, `Q812.NtFree_R36`, `Q812.NtFree_R37`, `Q812.NtFree_R39`, `Q812.NtFree_R41`, `Q812.NtFree_R42`, `Q812.NtFree_R44`, `Q812.NtFree_R45`, `Q812.NtFree_R46`, `Q812.NtFree_R47`, `Q812.NtFree_R49`, `Q812.NtFree_R54`, `Q812.NtFree_R56`, `Q812.NtFree_R57`, `Q812.NtFree_R58`, `Q812.NtFree_R59`, `Q812.NtFree_R6`, `Q812.NtFree_R8`, `Q812.NtFree_R9`, `Q812.NtFree_T1`, `Q812.NtFree_X`, `Q812.ReallocL`, `Q812.ReallocQa`, `Q812.Svc`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Leaf`, `Def_ChachaPolyCt_MInvZ_v2`, `Def_ChachaPolyCt_MInv_v2`, `Def_ChachaPolyCt_MInv_v3`, `Def_ChachaPolyCt_MInv_v4` and `Def_ChachaPolyCt_ML2`.
--
--   **Imported by** (directly, in this split): the statements `Q772.Wrote.isRw_q837l`, `Q772.Wrote.mono_q837l`, `Q772.Wrote.trans_q837l`, `Q772.Wrote.w64_q837l`, `Q772.code_write64_q837l`, `Q772.rwN_write64_q837l`, `Q812AM3.AC.hal_q837l`, `Q812AM3.AC.hlt_q837l`, `Q812AM3.AC.mb_q837l`, `Q812AM3.AC.os_q837l`, `Q812AM3.AC.short_q837l`, `Q812AM3.AC.si_q837l`, `Q812AM3.AC.sp80_q837l`, `Q812AM3.AC.stk_q837l`, `Q812AM3.AC.w336Rw_q837l`, `Q812AM3.AC.win336_q837l`, `Q812AM3.alB_nat_q837l`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.ctxF_q837l`, `Q812AM3.ctxW_cases_q837l`, `Q812AM3.ctxW_img_q837l`, `Q812AM3.ctxW_mut_q837l`, `Q812AM3.ctxW_toNat2_q837l`, `Q812AM3.fB_nat_q837l`, `Q812AM3.fM_rd_q837l`, `Q812AM3.fM_rwN_q837l`, `Q812AM3.fM_wrote_q837l`, `Q812AM3.fRX_hi_q837l`, `Q812AM3.fR_hi_q837l`, `Q812AM3.keepF64i_q837l`, `Q812AM3.mDirect_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.mzM_out_q837l`, `Q812AM3.mz_out_q837l`, `Q812AM3.mz_perm_in_q837l`, `Q812AM3.mz_rd_in_q837l`, `Q812AM3.mz_vm_in_q837l`, `Q812AM3.np_inMetaArea_q837l`, `Q812AM3.pRun_q837l`, `Q812AM3.r28_img_q837l`, `Q812AM3.r28_mut_q837l`, `Q812AM3.r28_set_q837l`, `Q812AM3.r28_toNat_q837l`, `Q812AM3.r398_img_q837l`, `Q812AM3.r398_set_q837l`, `Q812AM3.r398_toNat_q837l`, `Q812AM3.rM1_rd_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.rM1_wrote_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l`, `Q812AM3.slowM_q837l`, `Q812AM3.slowTail_q837l`, `Q812AM3.thr64_q837l`, `Q812AM3.u64_rwN_q837l`, `Q812AM3.u64_w64_q837l`, `Q812AM3.uhi_q837l`, `Q812AM3.win50_set_q837l`, `Q812CF4.sSt_q837l`, `Q812L2.SV.cast_q837l`, `Q812L2.stJ_q837l`, `Q812L2.stR_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l`; the proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q772.Wrote.isRw_q837l`, `Q772.Wrote.mono_q837l`, `Q772.Wrote.trans_q837l`, `Q772.Wrote.w64_q837l`, `Q772.code_write64_q837l`, `Q772.rwN_write64_q837l`, `Q812AM3.AC.hal_q837l`, `Q812AM3.AC.hlt_q837l`, `Q812AM3.AC.mb_q837l`, `Q812AM3.AC.os_q837l`, `Q812AM3.AC.short_q837l`, `Q812AM3.AC.si_q837l`, `Q812AM3.AC.sp80_q837l`, `Q812AM3.AC.stk_q837l`, `Q812AM3.AC.w336Rw_q837l`, `Q812AM3.AC.win336_q837l`, `Q812AM3.alB_nat_q837l`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.ctxF_q837l`, `Q812AM3.ctxW_cases_q837l`, `Q812AM3.ctxW_img_q837l`, `Q812AM3.ctxW_mut_q837l`, `Q812AM3.ctxW_toNat2_q837l`, `Q812AM3.fB_nat_q837l`, `Q812AM3.fM_rd_q837l`, `Q812AM3.fM_rwN_q837l`, `Q812AM3.fM_wrote_q837l`, `Q812AM3.fRX_hi_q837l`, `Q812AM3.fR_hi_q837l`, `Q812AM3.keepF64i_q837l`, `Q812AM3.mDirect_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.mzM_out_q837l`, `Q812AM3.mz_out_q837l`, `Q812AM3.mz_perm_in_q837l`, `Q812AM3.mz_rd_in_q837l`, `Q812AM3.mz_vm_in_q837l`, `Q812AM3.nimg_page_q837l`, `Q812AM3.np_inMetaArea_q837l`, `Q812AM3.pRun_q837l`, `Q812AM3.r28_img_q837l`, `Q812AM3.r28_mut_q837l`, `Q812AM3.r28_set_q837l`, `Q812AM3.r28_toNat_q837l`, `Q812AM3.r398_img_q837l`, `Q812AM3.r398_set_q837l`, `Q812AM3.r398_toNat_q837l`, `Q812AM3.rM1_rd_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.rM1_wrote_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l`, `Q812AM3.slowM_q837l`, `Q812AM3.slowTail_q837l`, `Q812AM3.thr64_q837l`, `Q812AM3.u64_rwN_q837l`, `Q812AM3.u64_w64_q837l`, `Q812AM3.uhi_q837l`, `Q812AM3.win50_set_q837l`, `Q812CF4.sSt_q837l`, `Q812L2.SV.cast_q837l`, `Q812L2.stJ_q837l`, `Q812L2.stR_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. -/
noncomputable def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772
end

section
-- module Solutions.Q837L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


/-- `n` writable bytes at `a`. -/
noncomputable def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

noncomputable def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

noncomputable def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
noncomputable def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

end Q772
end

section
-- module Solutions.Q837L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772


noncomputable def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x


end Q772
end

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · subst hb'; exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab

/-! ## Geometry of groups -/

/-- The footprint length of a group. -/
noncomputable def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
noncomputable def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
noncomputable def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
noncomputable def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
noncomputable def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride


/-! ## User blocks -/

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
noncomputable def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)


/-! ## Memory transfer -/

/-- Permissions and VM metadata agree. -/
noncomputable def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

/-! ## Groups in memory -/

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
noncomputable def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.ReallocQa
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- Group `x` with slot `idx` set to `sl` when `x` is group `gid`. -/
noncomputable def rqG (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  { x with slots := if x.groupId = gid then x.slots.set idx sl else x.slots }

/-- The pure state with slot `idx` of group `gid` set to `sl`. -/
noncomputable def rqS (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) : MallocngState :=
  { st with groups := st.groups.map (rqG gid idx sl) }

theorem rqG_len (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    (rqG gid idx sl x).slots.length = x.slots.length := by
  unfold rqG; split <;> simp

/-- The `meta` address of group `i` (`0` if none). -/
noncomputable def fmeta (st : MallocngState) (i : Nat) : BitVec 64 :=
  match st.groups.find? (fun x => x.groupId == i) with
  | some x => x.metaAddr
  | none => 0#64

/-! ## `StateInv` -/

/-- The slot clause of `GroupWf`. -/
noncomputable def SC (st : MallocngState) (g : GroupDesc) (idx : Nat) (bitSet : Bool) (sl : SlotStatus) : Prop :=
  match sl with
  | .free _ => bitSet = true
  | .userAlloc aid req off =>
      bitSet = false ∧
      aid < st.nextAllocId ∧
      off ≤ 255 ∧
      16 * off + req + 4 ≤ g.stride ∧
      (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
      (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
  | .nestedGroup cgid preq off =>
      bitSet = false ∧
      g.sc < 48 ∧
      off ≤ 255 ∧
      16 * off + preq + 4 ≤ g.stride ∧
      ∃ cg ∈ st.groups,
        cg.groupId = cgid ∧
        cg.sc < g.sc ∧
        cg.mapPages = 0 ∧
        cg.parentSlot = some (g.groupId, idx) ∧
        cg.nestingDepth = g.nestingDepth + 1 ∧
        cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
        preq = cg.nestedBytes

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

/-- The user blocks of one group. -/
noncomputable def UB (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

end Q812Rq
end

section
-- module Solutions.Q837L.Q812.CoreFree3
/-!
# q812 `__libc_free` (Brief M): one group replaced

`sU st g idx ns fm N`: group `g` of `st` with slot `idx` set to `ns` and `freed_mask` set to `fm`,
`nextAllocId := N`. `StateInv` carries over when the masks and the new slot meet `GroupWf`'s
clauses (`UH`); `MExtraInv`, `NoEmptyTrimmed`, `MSep`, `mPhys` carry over when the new group is
not empty. The two uses: the fast path's final state (the slot freed, its `freed_mask` bit set)
and `withUserSlot` of the vacated state (the slot handed out again under a fresh id).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-- Replace the group with id `gid` by `g'`. -/
noncomputable def uG (gid : Nat) (g' : GroupDesc) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then g' else x

/-- `g` with slot `idx` set to `ns` and `freed_mask` `fm`. -/
noncomputable def gU (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32) : GroupDesc :=
  { g with slots := g.slots.set idx ns, freedMask := fm }

/-- `st` with group `g` replaced by `gU g idx ns fm` and `nextAllocId := N`. -/
noncomputable def sU (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) : MallocngState :=
  { st with nextAllocId := N, groups := st.groups.map (uG g.groupId (gU g idx ns fm)) }

theorem uG_ne {gid : Nat} {g' x : GroupDesc} (h : x.groupId ≠ gid) : uG gid g' x = x := by
  unfold uG; rw [if_neg h]

theorem uG_eq {gid : Nat} {g' x : GroupDesc} (h : x.groupId = gid) : uG gid g' x = g' := by
  unfold uG; rw [if_pos h]

/-- The hypotheses of the replacement. -/
structure UH (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  nn : ∀ c p o, g.slots[idx] ≠ .nestedGroup c p o
  hN : st.nextAllocId ≤ N
  fm1 : g.availMask &&& fm = 0#32
  fm2 : fm.toNat < 2 ^ (g.lastIdx + 1)
  fm3 : ∀ i, g.activeIdx < i → i ≤ g.lastIdx → fm.getLsbD i = true
  fm4 : g.sc < 48 → (g.availMask ≠ 0#32 ∨ fm ≠ 0#32) → sizeClassStride g.sc ≤ g.stride
  fmo : ∀ j, j ≠ idx → fm.getLsbD j = g.freedMask.getLsbD j
  fmr : g.freedMask ≠ 0#32 → fm ≠ 0#32
  fmz : (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
    g.sc < 48 → fm = 0#32
  hns : SC (sU st g idx ns fm N) (gU g idx ns fm) idx
    (((g.availMask ||| fm).getLsbD idx) || decide (g.activeIdx < idx)) ns
  huid : ((sU st g idx ns fm N).groups.flatMap userAllocIds).Nodup

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem UH.eq (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids U.hsi) hx U.hg h

/-- The fields every replaced group keeps. -/
structure Same (x y : GroupDesc) : Prop where
  gid : y.groupId = x.groupId
  sc : y.sc = x.sc
  mp : y.mapPages = x.mapPages
  ps : y.parentSlot = x.parentSlot
  nd : y.nestingDepth = x.nestingDepth
  ga : y.groupAddr = x.groupAddr
  nb : y.nestedBytes = x.nestedBytes
  ai : y.activeIdx = x.activeIdx
  li : y.lastIdx = x.lastIdx
  ma : y.metaAddr = x.metaAddr
  av : y.availMask = x.availMask
  pm : y.prevMeta = x.prevMeta
  nm : y.nextMeta = x.nextMeta
  str : y.stride = x.stride

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, `mPhys` -/

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.CoreFree4
/-!
# q812 `__libc_free` (Brief M): the vacated, re-handed-out and fast-path states

For a `userAlloc` slot `idx` of a group `g` of `st` (`VS`):

* `sV st g idx hdr`: the slot's header already a free slot's (`.free (some hdr)`), masks unchanged
  (`nontrivial_free`'s argument);
* `withUserSlot (sV …)` is `sU st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (N + 1)`, the
  slot under a fresh id: `StateInv`, `MExtraInv`, `NoEmptyTrimmed` (`Vacated`);
* `sF st g idx hdr`: the fast path's state, the slot free and its `freed_mask` bit set, when the
  group had a `freed_mask` bit and does not become all free (`StateInv`, `MExtraInv`,
  `NoEmptyTrimmed`, `MSep`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-- A `userAlloc` slot of a group of a well-formed state. -/
structure VS (st : MallocngState) (g : GroupDesc) (idx aid r0 off : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx] = .userAlloc aid r0 off

end Q812CF
end

section
-- module Solutions.Q837L.Q812.Calloc1
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

noncomputable abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-! ## Register files -/

/-- `v` with register `d` set to `x`. -/
noncomputable def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

noncomputable def fsub64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

noncomputable def fsub32 (x y : BitVec 64) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(y.setWidth 32)) true).2

/-- The flags of `ANDS`/`TST` with result `r`. -/
noncomputable def flog (r : BitVec 64) : PState := { n := r.msb, z := r == 0#64, c := false, v := false }

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The inputs of the leaf, the same in both runs. -/
structure AZ (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) : Prop where
  r4 : m.read8 (P + 0xfffffffffffffffc#64) = 0#8
  r3 : m.read8 (P + 0xfffffffffffffffd#64) = hb
  r2 : m.read16 (P + 0xfffffffffffffffe#64) = W
  rG : m.read64 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) = M
  rM16 : m.read64 (M + 0x10#64) = P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))
  rF8 : m.read8 (M + 0x20#64) = F8
  rAV : m.read32 (M + 0x18#64) = AV
  rFM : m.read32 (M + 0x1c#64) = FM
  rK1 : m.read64 (0x1011000#64 + 0x218#64) = K
  rK2 : m.read64 ((M &&& 0xfffffffffffff000#64) + 0#64) = K
  rF16 : m.read16 (M + 0x20#64) = F16
  rF : m.read64 (M + 0x20#64) = F
  c4 : m.canRead (P + 0xfffffffffffffffc#64) 1 = true
  c3 : m.canRead (P + 0xfffffffffffffffd#64) 1 = true
  c2 : m.canRead (P + 0xfffffffffffffffe#64) 2 = true
  cG : m.canRead (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) 8 = true
  cM16 : m.canRead (M + 0x10#64) 8 = true
  cF8 : m.canRead (M + 0x20#64) 1 = true
  cAV : m.canRead (M + 0x18#64) 4 = true
  cFM : m.canRead (M + 0x1c#64) 4 = true
  cK1 : m.canRead (0x1011000#64 + 0x218#64) 8 = true
  cK2 : m.canRead ((M &&& 0xfffffffffffff000#64) + 0#64) 8 = true
  cF16 : m.canRead (M + 0x20#64) 2 = true
  cF : m.canRead (M + 0x20#64) 8 = true


end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc3
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-- Read-only data as `m` holds it. -/
noncomputable def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

noncomputable def zF (g : GroupDesc) : BitVec 64 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
noncomputable def zF16 (g : GroupDesc) : BitVec 16 := (zF g).extractLsb' 8 8 ++ (zF g).extractLsb' 0 8
noncomputable def zF8 (g : GroupDesc) : BitVec 8 := (zF g).extractLsb' 0 8

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.ReallocL
/-!
# q812 `realloc`: the inlined `get_meta` (`0x100cd60`–`0x100ce40`)

From the end of the prologue (`x19 = p`, `x21 = n`) through the in-band header, the group
`meta`, its `mem` back pointer, the `last_idx`, `avail_mask`/`freed_mask` checks, the
`meta_area` check word and the size-class checks, reading what `Q812C.AZ` describes (the same
reads as `__malloc_allzerop`). The run ends at `0x100ce40` with the decoded view `vC`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd TR AZ fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The group base `p - 16 - 16 * offset`. -/
noncomputable def gBase (P : BitVec 64) (W : BitVec 16) : BitVec 64 :=
  P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

end Q812Re
end

section
-- module Solutions.Q837L.Q812.CoreFree7
/-!
# q812 `__libc_free` (Brief M): the fast path's `freed_mask` store

* `VS.notEmpty`: when `self + (avail | freed) ≠ (2 << last) - 1` (the code's test), the group does
  not become all free;
* `mrepF`: `MRep` of `sU st g idx ns fm N` in the memory with `fm` stored at `meta + 28`, from `MRep`
  of the same state with `g`'s old `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-! ## Geometry of `meta` slots (copies of `Realloc3Y7`'s) -/

/-! ## The store -/

/-- The four bytes of the `freed_mask` word of `meta` `M`. -/
noncomputable def FW (M a : BitVec 64) : Prop := ∃ i < 4, a = M + 28#64 + BitVec.ofNat 64 i

end Q812CF
end

section
-- module Solutions.Q837L.Q812.Svc
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

/-- The arguments `x0`–`x5` and number `x8` of two states agree. -/
noncomputable def ArgEq (s₁ s₂ : State) : Prop :=
  ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i

/-- The effects of a register-only system call `nr` returning normally: one `svcObs`. -/
noncomputable def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

/-! ## The kernel's result -/

@[simp] theorem wrap_regs (s r : State) : (wrapSvcState s r).regs = r.regs := rfl
@[simp] theorem wrap_status (s r : State) : (wrapSvcState s r).status = r.status := rfl
@[simp] theorem wrap_pc (s r : State) : (wrapSvcState s r).pc = r.pc := rfl
@[simp] theorem wrap_sp (s r : State) : (wrapSvcState s r).sp = r.sp := rfl
@[simp] theorem wrap_pstate (s r : State) : (wrapSvcState s r).pstate = r.pstate := rfl
@[simp] theorem wrap_vregs (s r : State) : (wrapSvcState s r).vregs = r.vregs := rfl
@[simp] theorem wrap_dit (s r : State) : (wrapSvcState s r).dit = r.dit := rfl
@[simp] theorem wrap_tp (s r : State) : (wrapSvcState s r).tpidrEl0 = s.tpidrEl0 := rfl
@[simp] theorem wrap_os (s r : State) : (wrapSvcState s r).os = r.os := rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

/-! ## Normal returns -/

/-- `t` is a normal return of a system call at `s`: pc + 4, the status kept, only `x0` of the
general registers written, `sp`, flags, vector registers, `DIT`, thread pointer, `FPSR` and the
store-exclusive schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

end Q812Sv
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-- A run state inside an internal call. -/
structure SV (E u : State) (X SP : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 64)
    (ps : Option PState) (O : LinuxOsState) : Prop where
  pc : u.pc = X
  sp : u.sp = SP
  mem : u.mem = m
  regs : ∀ j, u.regs.read j = v j
  fl : ∀ p, ps = some p → u.pstate = p
  vregs : u.vregs = E.vregs
  status : u.status = .Running
  dit : u.dit = true
  tp : u.tpidrEl0 = E.tpidrEl0
  fpsr : u.fpsr = E.fpsr
  excl : u.exclFails = E.exclFails
  os : u.os = O
  code : Q772.Code m

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-- `sxtw` of the low word of `x`. -/
noncomputable def sxtwV (x : BitVec 64) : BitVec 64 := evalBitfield .W64 .SBFM 0#64 x 0 31

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

/-- The `n` bytes below `B`. -/
noncomputable def Win (B : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := B.toNat - n ≤ a.toNat ∧ a.toNat < B.toNat

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Sub
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

/-- The registers after `__vm_wait`'s short path. -/
noncomputable def vwRegs (v : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd v 0 vmlockAddr) 1 0x1011e24#64) 2 0#64) 3 1#64

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## The kernel's relation at each call -/

/-! ## Normal returns -/

/-- `s'` is a normal return of a system call at `s`: only memory, the OS state and `x0` written,
pc + 4. -/
noncomputable def KRet (s s' : State) : Prop :=
  ∃ (m : Memory) (o : LinuxOsState) (x : BitVec 64),
    s' = (({ s with mem := m, os := o } : State).writeReg64 Reg.x0 x).advancePC

/-! ## Cross-run equality of the non-placing calls -/

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

/-- The register-only allocator calls, `mprotect` (226) included. -/
noncomputable def RegOnly' (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 226#64 ∨ nr = 233#64

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Wrap
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## The kernel's successful `munmap` -/

/-! ## `mprotect` -/

/-- `mprotect`'s page-rounded address, length (as the wrapper computes them with a 4096-byte
page). -/
noncomputable def mpA (v : BitVec 5 → BitVec 64) : BitVec 64 := v 0#5 &&& 0xfffffffffffff000#64

noncomputable def mpL (v : BitVec 5 → BitVec 64) : BitVec 64 :=
  ((v 0#5 + (0xfff#64 + v 1#5)) &&& 0xfffffffffffff000#64) - (v 0#5 &&& 0xfffffffffffff000#64)

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_12
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR upd)
open Q812L2

/-! ## The frame -/

/-! ## Two runs' memories -/

/-- `m₁` and `m₂` agree outside `A`. -/
noncomputable def ML (A : BitVec 64 → Prop) (m₁ m₂ : Memory) : Prop := ∀ a, ¬ A a → m₁.read8 a = m₂.read8 a

/-! ## The epilogue -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_23
/-!
# q812 `__libc_free` (Brief M): the representation carried over byte by byte

`Ag m m' a` and the representation pieces under it (copied from `Q812My`, `Realloc3Y4`, which this
file does not import); `mrep_ag`, `mbody_ag`: `MRep`, `MBody` carried to a memory that agrees on the
allocator's regions, the image and the live blocks, with the permissions of `others` kept (the
`munmap` of a range off all of them, and stack writes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

open Q812CF

/-- The byte `a` agrees in `m` and `m'`. -/
noncomputable def Ag (m m' : Memory) (a : BitVec 64) : Prop :=
  m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a ∧ m'.read8 a = m.read8 a

/-! ## Groups -/


/-! ## `MRep` and `MBody` byte by byte -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## Instructions -/

noncomputable def tstP (x : BitVec 64) : PState := { n := x.msb, z := x == 0#64, c := false, v := false }

/-! ## The kernel's non-fixed anonymous `mmap` -/

/-- The low 32 bits of `x`, zero-extended (`mov wd, wn`). -/
noncomputable def zx (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

attribute [local irreducible] sxtwV zx

end Q812L2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

/-- `__malloc_alloc_meta`'s precondition. -/
noncomputable def APre (env : HeapEnv) (p : MArgs) (s : State) : Prop :=
  Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
    StackOk p.stackLo allocMetaStack s ∧
    (metaShort p.st 1 = true →
      8192 ≤ s.physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧ VaRoom s.mem 1 p.B)

/-- `__malloc_alloc_meta`'s postcondition. -/
noncomputable def APost (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [s.regs.read 0]) s ∧
    MGrow p.st w.st p.rs w.rs (p.fl ++ [s.regs.read 0]) s₀ s ∧
    MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
    AllocMetaSame p.st w.st ∧
    U64At s.mem (s.regs.read 0) 0#64 ∧ U64At s.mem (s.regs.read 0 + 8#64) 0#64 ∧
    ∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none

/-- The stop condition. -/
noncomputable def QA (env : HeapEnv) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ APost env p w (s b) (S' b)

/-- The entry context. -/
structure AC (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop where
  pc : ∀ b, (s b).pc = 0x100bb2c#64
  run : ∀ b, (s b).status = .Running
  ld : ∀ b, ImageLoaded (s b)
  eok : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  al : ∀ b, (s b).sp.toNat % 16 = 0
  ra : ∀ b, (s b).regs.read 30 ∈ [0x100c0bc#64, 0x100c9a0#64]
  pre : ∀ b, APre env p (s b)
  low : Arm64Ct.LowEq p.sec (s false) (s true)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-- `x` is a carved `meta` slot of `st`. -/
noncomputable def SlotOf (st : MallocngState) (x : BitVec 64) : Prop :=
  ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, x = ma.base + BitVec.ofNat 64 (24 + 40 * k)

/-- `x` is one of the 101 `meta` slots of a `meta_area` page of `st`. -/
noncomputable def SlotAt (st : MallocngState) (x : BitVec 64) : Prop :=
  ∃ ma ∈ st.metaAreas, ∃ k < 101, x = ma.base + BitVec.ofNat 64 (24 + 40 * k)

/-- The numeric facts of a slot. -/
structure SlotNat (st : MallocngState) (x : BitVec 64) (ma : MetaAreaDesc) (k : Nat) : Prop where
  mem : ma ∈ st.metaAreas
  klt : k < 101
  eq : x.toNat = ma.base.toNat + 24 + 40 * k
  al : ma.base.toNat % 4096 = 0
  lo : 65536 ≤ ma.base.toNat
  hi : ma.base.toNat + 4096 ≤ 2 ^ 48

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The mutable words of `__malloc_context`: offsets `0`–`0x50` and the `brk` word `0x398`. -/
noncomputable def CtxMut (a : BitVec 64) : Prop :=
  InRange mallocCtxAddr 0x50 a ∨ InRange (mallocCtxAddr + 0x398#64) 8 a

/-- Where a write may land. -/
structure WOk (env : HeapEnv) (L : Live) (st : MallocngState) (W : BitVec 64 → Prop) : Prop where
  top : ∀ a, W a → ¬ InTopGroup st a
  live : ∀ a, W a → ¬ InLive L a
  img : ∀ a, W a → InImage a → CtxMut a
  gm : ∀ g ∈ st.groups, ∀ y, y < 40 → ¬ W (g.metaAddr + BitVec.ofNat 64 y)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_D
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring's head handed out (representation)

`popBody`: from the free ring `h :: t`, the head `h` taken off: its neighbours relinked
(`t[0].prev = t.last`, `t.last.next = t[0]`), the context's ring head `t.headD 0`, and `h`'s
`prev`/`next` zeroed. The pure state is `st` with ring `t`, and `h` is in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The bytes the pop writes. -/
noncomputable def PopW (h : BitVec 64) (t : List (BitVec 64)) (a : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x10#64) 8 a ∨ InRange h 16 a ∨
    (t ≠ [] ∧ InRange (t.getD 0 0#64) 8 a) ∨
    (t ≠ [] ∧ InRange (t.getD (t.length - 1) 0#64 + 8#64) 8 a)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_E
/-!
# q812 `__malloc_alloc_meta` (Brief R): the current page's next slot handed out (representation)

`carveSt`: `avail_meta` moves on by 40 bytes, `avail_meta_count` drops by one, and the
`meta_area` page holding `avail_meta` has one more carved slot. `carveBody`: with the free ring
empty, the stores `ctx.avail_meta`, `ctx.avail_meta_count` and the zeroed `prev`/`next` of the new
slot give `StateInv` and `MBody` of `carveSt st` with the old `avail_meta` in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The page of `avail_meta`. -/
noncomputable def amPage (st : MallocngState) : BitVec 64 :=
  BitVec.ofNat 64 (st.availMeta.toNat - st.availMeta.toNat % 4096)

/-- One more carved slot in the page `P`. -/
noncomputable def carveMA (P : BitVec 64) (ma : MetaAreaDesc) : MetaAreaDesc :=
  if ma.base = P then { ma with carvedSlots := ma.carvedSlots + 1 } else ma

/-- The pure state after carving the slot at `avail_meta`. -/
noncomputable def carveSt (st : MallocngState) : MallocngState :=
  { st with
    availMeta := st.availMeta + BitVec.ofNat 64 40
    availMetaCount := st.availMetaCount - 1
    metaAreas := st.metaAreas.map (carveMA (amPage st)) }

/-- The numbers of `avail_meta`. -/
structure AmNat (st : MallocngState) (ma0 : MetaAreaDesc) : Prop where
  mem : ma0 ∈ st.metaAreas
  base : ma0.base = amPage st
  off : 24 + 40 * ma0.carvedSlots = st.availMeta.toNat % 4096
  cnt : ma0.carvedSlots + st.availMetaCount = 101
  eq : st.availMeta.toNat = ma0.base.toNat + 24 + 40 * ma0.carvedSlots
  al : ma0.base.toNat % 4096 = 0
  lo : 65536 ≤ ma0.base.toNat
  hi : ma0.base.toNat + 4096 ≤ 2 ^ 48

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_F
/-!
# q812 `__malloc_alloc_meta` (Brief R): carving the current page (representation)

`wokGen`: writes to context words, to slots that are not groups' `meta`s and to `others` are
`WOk`. `ctx_notW`: context words off the written ones. `carveBody`: the carve step.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The bytes the carve writes. -/
noncomputable def CarveW (am : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x18#64) 16 a ∨ InRange am 16 a

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

/-! ## The frame -/

/-- The frame base: `sp - 0x50`. -/
noncomputable def fB (SP : BitVec 64) : BitVec 64 := SP + 0xffffffffffffffb0#64

/-- The memory after the prologue's two pair stores. -/
noncomputable def fM (u : State) (B : BitVec 64) : Memory :=
  (((u.mem.write64 B (u.regs.read 29)).write64 (B + 8#64) (u.regs.read 30)).write64 (B + 0x10#64)
    (u.regs.read 19)).write64 (B + 0x10#64 + 8#64) (u.regs.read 20)

/-- The registers at `0x100bb48`/`0x100bb88`. -/
noncomputable def fR (u : State) (B x0 : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (fun j => u.regs.read j) 29#5 B) 20#5 0x1011000#64) 0#5 x0

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_K
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free-ring pop, `0x100bb48`–`0x100bb84`, `0x100bc08`

`x19 = ctx.free_meta_head` (nonzero), `x0 = x19->next`; one entry (`next == x19`): the head
cleared; more: `prev->next = next; next->prev = prev`, `ctx.free_meta_head = next`; then the
return (`retRun`) and the stop (`popFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The next and previous entries of the ring's head. -/
noncomputable def rNx (t : List (BitVec 64)) : BitVec 64 := t.getD 0 0#64
noncomputable def rPv (t : List (BitVec 64)) : BitVec 64 := t.getD (t.length - 1) 0#64

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_M
/-!
# q812 `__malloc_alloc_meta` (Brief R): the pop of the head of a free ring of two or more

`next != x19`: `prev->next = next; next->prev = prev` (`0x100bb60`–`0x100bb6c`), the head still
`x19` (`0x100bb70`–`0x100bb78`), `ctx.free_meta_head = next` (`0x100bb7c`–`0x100bb84`), then the
return and `QA`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The memory of the pop of `h` off `h :: t`, `t ≠ []`, before the return. -/
noncomputable def popMem (m : Memory) (h : BitVec 64) (t : List (BitVec 64)) : Memory :=
  ((m.write64 (rPv t + 8#64) (rNx t)).write64 (rNx t) (rPv t)).write64 (mallocCtxAddr + 0x10#64)
    (rNx t)

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_P
/-!
# q812 `__malloc_alloc_meta` (Brief R): the run from the entry, and the contract from the
remaining paths

`mainRun`: the prologue (`proRun`), the free-ring pop (`popOne`, `popMany`) and the carve
(`carveRun`) proved; the first call's initialization (`InitK`, from `0x100bb88`) and the new
`meta_area` page (`SlowK`, from `0x100bc10`) taken as hypotheses. `allocMeta_of`: the published
statement from those two.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The slow path from `0x100bc10`: the free ring empty and no slot ready. -/
noncomputable def SlowK (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  AC env p s → p.st.initDone = 1 → p.st.freeMetaRing = [] → p.st.availMetaCount = 0 →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T (QA env p s)

/-- The first call's initialization from `0x100bb88`. -/
noncomputable def InitK (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  AC env p s → p.st.initDone = 0 →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bb88#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp)) (fR (s b) (fB (s false).sp) 0#64) none (s b).os) →
      TR k s T (QA env p s)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Q
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the pure state)

`npSt st a`: the pure state `st` with a fresh `meta_area` page at `a.P` appended (no slot carved
yet, `avail_meta = P + 24`, `avail_meta_count = 101`), the old last page linked to it, and the
reservation / program-break words of `a`. List facts about `npAreas`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

/-- The old last page with its `next` link set. -/
noncomputable def setNext (P : BitVec 64) (ma : MetaAreaDesc) : MetaAreaDesc := { ma with next := P }

/-- The new page. -/
noncomputable def newMA (P : BitVec 64) (mm : Bool) : MetaAreaDesc :=
  { base := P, next := 0#64, carvedSlots := 0, fromMmap := mm }

/-- The `meta_area` list with the new page linked in. -/
noncomputable def npAreas (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) : List MetaAreaDesc :=
  match l.getLast? with
  | none => [newMA P mm]
  | some z => l.dropLast ++ [setNext P z, newMA P mm]

/-- What the slow path sets. -/
structure NPArgs where
  P : BitVec 64
  mm : Bool
  cnt : Nat
  avb : BitVec 64
  shift : Nat
  cbrk : BitVec 64
  bcur : BitVec 64

/-- The pure state with the new page. -/
noncomputable def npSt (st : MallocngState) (a : NPArgs) : MallocngState :=
  { st with
    availMeta := a.P + 0x18#64
    availMetaCount := 101
    availMetaAreas := a.cnt
    availMetaAreaBrk := a.avb
    metaAllocShift := a.shift
    metaAreaHead := if st.metaAreaTail = 0#64 then a.P else st.metaAreaHead
    metaAreaTail := a.P
    ctxBrk := a.cbrk
    brkCur := a.bcur
    metaAreas := npAreas a.P a.mm st.metaAreas }

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The old last page's `next` word. -/
noncomputable def TailW (st : MallocngState) (x : BitVec 64) : Prop :=
  st.metaAreaTail ≠ 0#64 ∧ InRange (st.metaAreaTail + 8#64) 8 x

structure NPH (env : HeapEnv) (L : Live) (st : MallocngState) (rs' : List (BitVec 64 × Nat))
    (a : NPArgs) (s₀ s : State) (NR : BitVec 64 → Prop) : Prop where
  pv : ∀ x, ¬ NR x → s.mem.perm x = s₀.mem.perm x ∧ s.mem.vmMeta x = s₀.mem.vmMeta x
  rd : ∀ x, ¬ NR x → ¬ CtxMut x → ¬ TailW st x → ¬ env.others x → s.mem.read8 x = s₀.mem.read8 x
  nrw : ∀ x, NR x → s₀.mem.perm x ≠ some Perm.rw
  nreg : ∀ x, NR x → InMRegion (npSt st a) rs' x
  pfr : ∀ i, i < 4096 → s₀.mem.perm (a.P + BitVec.ofNat 64 i) ≠ some Perm.rw
  pAl : a.P.toNat % 4096 = 0
  pLo : 65536 ≤ a.P.toNat
  pHi : a.P.toNat + 4096 ≤ 2 ^ 48
  prw : RwAt s.mem a.P 4096
  psec : U64At s.mem a.P st.secret
  p101 : U32At s.mem (a.P + 16#64) 101#32
  tnext : st.metaAreaTail ≠ 0#64 → U64At s.mem (st.metaAreaTail + 8#64) a.P
  f0 : U64At s.mem mallocCtxAddr st.secret
  f8 : U32At s.mem (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 st.initDone)
  fc : U32At s.mem (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 st.mmapCounter)
  f10 : U64At s.mem (mallocCtxAddr + 0x10#64) 0#64
  f18 : U64At s.mem (mallocCtxAddr + 0x18#64) (a.P + 0x18#64)
  f20 : U64At s.mem (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 101)
  f28 : U64At s.mem (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 a.cnt)
  f30 : U64At s.mem (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 a.shift)
  f38 : U64At s.mem (mallocCtxAddr + 0x38#64)
    (if st.metaAreaTail = 0#64 then a.P else st.metaAreaHead)
  f40 : U64At s.mem (mallocCtxAddr + 0x40#64) a.P
  f48 : U64At s.mem (mallocCtxAddr + 0x48#64) a.avb
  f398 : U64At s.mem (mallocCtxAddr + 0x398#64) a.cbrk
  brk : s.os.brk = a.bcur
  brkS : s.os.brkStart = s₀.os.brkStart
  sep : MSep env (npSt st a) rs'
  air : AvailInReserve (npSt st a) rs'
  rmap : RegionsMapped s (npSt st a) rs'
  pnone : ∀ i, i < 4096 * a.cnt → s.mem.perm (a.avb + BitVec.ofNat 64 i) = some Perm.protNone
  si1 : 0 < a.cnt →
    a.avb.toNat % 4096 = 0 ∧ 65536 ≤ a.avb.toNat ∧ a.avb.toNat + 4096 * a.cnt ≤ 2 ^ 48
  si2 : st.brkStart.toNat ≤ a.bcur.toNat
  si3 : a.bcur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1)
  si4 : a.cbrk ≠ 0#64
  si5 : a.cbrk ≠ -1#64 → a.cbrk = a.bcur ∧ a.cbrk.toNat % 4096 = 0
  si6 : 0 < a.shift → 2 ^ (a.shift + 1) - 2 - 2 * a.shift ≤
    (st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if a.mm then 1 else 0) + a.cnt

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_S
/-!
# q812 `__malloc_alloc_meta` (Brief R): the stop of the slow path

`ist st σ`: `st` initialized (`secret := σ`, `initDone := 1`; `st` itself on the paths from an
initialized allocator). `slowFin`: `QA` at the return of a slow path that carved the first slot of
a new `meta_area` page `a.P` (pure state `carveSt (npSt (ist p.st σ) a)`), from the final memory's
relation to the entry memory (bytes changed only in the stack window, the allocator's static data,
the old last page's `next` word and the new mappings `NR`; permissions only in `NR`), the OS state
(the physical budget down by one page, the other fields but `brk` kept) and the path's region
facts.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-- `st` initialized. -/
noncomputable def ist (st : MallocngState) (σ : BitVec 64) : MallocngState :=
  { st with secret := σ, initDone := 1 }

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_T
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's tail, `0x100bdcc`–`0x100bdb4`

`tailA`: `0x100bdcc`–`0x100bdec`: `ctx.avail_meta_area = P + 4096`, `ctx.avail_meta_areas -= 1`,
the old tail's `next` (or `ctx.meta_area_head`) set to `P = x21`. `tailB`: `0x100bdf0`–`0x100be20`:
`ctx.meta_area_tail = P`, the new page's `check` and `nslots`, `x19 = P + 24`, the restores of
`x21`–`x24`, then the carve's tail (`tailRun`) and the return (`retRun`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The memory after `0x100bdf0`–`0x100be0c`. -/
noncomputable def tM6 (m : Memory) (P σ : BitVec 64) : Memory :=
  ((m.write64 (mallocCtxAddr + 0x40#64) P).write64 P σ).write32 (P + 0x10#64) 101#32

/-- The memory at the return. -/
noncomputable def tMf (m : Memory) (P : BitVec 64) : Memory :=
  ((((m.write64 (mallocCtxAddr + 0x18#64) (P + 0x18#64 + 40#64)).write64 (mallocCtxAddr + 0x20#64)
    100#64).write64 (P + 0x18#64) 0#64).write64 (P + 0x18#64 + 8#64) 0#64)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_U
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's tail, `0x100bdcc`–`0x100bdec`

`tailA`: `ctx.avail_meta_area = P + 4096` (`P = x21`), `ctx.avail_meta_areas -= 1`, then the old
tail's `next` (tail `tl ≠ 0`) or `ctx.meta_area_head` (`tl = 0`) set to `P`; on to `0x100bdf0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The memory after `0x100bdcc`–`0x100bdec`. -/
noncomputable def tM2 (m : Memory) (P W : BitVec 64) : Memory :=
  (m.write64 (mallocCtxAddr + 0x48#64) (P + 4096#64)).write64 (mallocCtxAddr + 0x28#64) (W - 1#64)

noncomputable def tM3 (tl : BitVec 64) (m : Memory) (P W : BitVec 64) : Memory :=
  if tl = 0#64 then (tM2 m P W).write64 (mallocCtxAddr + 0x38#64) P
  else (tM2 m P W).write64 (tl + 8#64) P

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_V
/-!
# q812 `__malloc_alloc_meta` (Brief R): the tail's writes

The tail writes `ctx+0x48`, `ctx+0x28`, `ctx+0x38` (no old tail) or the old tail's `next`,
`ctx+0x40`, the new page's first 20 bytes, and then (`tMf`) `ctx+0x18..0x28` and the first slot's
two words, or (`tMx`, the fictitious memory `carveBody` starts from) `ctx+0x18..0x28` only.
`SA0 ⊇ SA1 ⊇ … ⊇ SA4`: the bytes written from each stage on. `Wrote` facts for each stage.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The fictitious memory of the carve's start. -/
noncomputable def tMx (m : Memory) (P : BitVec 64) : Memory :=
  (m.write64 (mallocCtxAddr + 0x18#64) (P + 0x18#64)).write64 (mallocCtxAddr + 0x20#64)
    (BitVec.ofNat 64 101)

noncomputable def SF (P y : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x18#64) 16 y ∨ InRange (P + 0x18#64) 16 y

noncomputable def S5 (P y : BitVec 64) : Prop := InRange (P + 0x10#64) 4 y ∨ SF P y

noncomputable def SA4 (P y : BitVec 64) : Prop := InRange P 0x14 y ∨ SF P y

noncomputable def SA3 (P y : BitVec 64) : Prop := InRange (mallocCtxAddr + 0x40#64) 8 y ∨ SA4 P y

noncomputable def SA2 (tl : BitVec 64) (st : MallocngState) (P y : BitVec 64) : Prop :=
  (tl = 0#64 ∧ InRange (mallocCtxAddr + 0x38#64) 8 y) ∨ TailW st y ∨ SA3 P y

noncomputable def SA1 (tl : BitVec 64) (st : MallocngState) (P y : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x28#64) 8 y ∨ SA2 tl st P y

noncomputable def SA0 (tl : BitVec 64) (st : MallocngState) (P y : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x48#64) 8 y ∨ SA1 tl st P y

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_W
/-!
# q812 `__malloc_alloc_meta` (Brief R): `QA` from the slow path's tail

`TailH`: what a path of the slow path (new page `a.P`) leaves at `0x100bdcc` (memory `Mt`, OS
state `O`): the frame, the context's words, the new page read-write and in the new mappings `NR`,
the bytes and permissions kept off `NR` (bytes also off the stack window and the context's mutable
words), and the region facts of `npSt p.st a`. `slowTail`: then the run from `0x100bdcc` ends in
`QA` (tails `tailA`, `tailB`; final state `slowFin` with `npBody` and `carveBody`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

structure TailH (env : HeapEnv) (p : MArgs) (s : Bool → State) (a : NPArgs)
    (rs' : List (BitVec 64 × Nat)) (NR : BitVec 64 → Prop) (Mt : Bool → Memory)
    (O : Bool → LinuxOsState) : Prop where
  fr29 : ∀ b, (Mt b).read64 (fB (s false).sp) = (s b).regs.read 29
  fr30 : ∀ b, (Mt b).read64 (fB (s false).sp + 8#64) = (s b).regs.read 30
  fr19 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x10#64) = (s b).regs.read 19
  fr20 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x10#64 + 8#64) = (s b).regs.read 20
  fr21 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x20#64) = (s b).regs.read 21
  fr22 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x20#64 + 8#64) = (s b).regs.read 22
  fr23 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x30#64) = (s b).regs.read 23
  fr24 : ∀ b, (Mt b).read64 (fB (s false).sp + 0x30#64 + 8#64) = (s b).regs.read 24
  fw : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (Mt b) (fB (s false).sp + BitVec.ofNat 64 o) 8
  u0 : ∀ b, U64At (Mt b) mallocCtxAddr p.st.secret
  u8 : ∀ b, U32At (Mt b) (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 p.st.initDone)
  uc : ∀ b, U32At (Mt b) (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 p.st.mmapCounter)
  u10 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x10#64) 0#64
  u28 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (a.cnt + 1))
  u30 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 a.shift)
  u38 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x38#64) p.st.metaAreaHead
  u40 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x40#64) p.st.metaAreaTail
  u398 : ∀ b, U64At (Mt b) (mallocCtxAddr + 0x398#64) a.cbrk
  avb : a.avb = a.P + 4096#64
  cnt : a.cnt + 1 < 2 ^ 64
  prw : ∀ b, RwAt (Mt b) a.P 4096
  pnr : ∀ i, i < 4096 → NR (a.P + BitVec.ofNat 64 i)
  pv : ∀ b x, ¬ NR x → (Mt b).perm x = (s b).mem.perm x ∧ (Mt b).vmMeta x = (s b).mem.vmMeta x
  rd : ∀ b x, ¬ (Win (s false).sp 336 x ∨ CtxMut x ∨ NR x) → (Mt b).read8 x = (s b).mem.read8 x
  nreg : ∀ x, NR x → InMRegion (npSt p.st a) rs' x
  nfp : ∀ b x, NR x → ((s b).mem.perm x = none ∧ ¬ InImage x) ∨
    (InMRegion p.st p.rs x ∧ ¬ InLive p.L x ∧ ¬ InFlight p.fl x)
  nfz : ∀ b x, NR x → (s b).mem.perm x = none ∨ (s b).mem.perm x = some Perm.protNone
  pAl : a.P.toNat % 4096 = 0
  pLo : 65536 ≤ a.P.toNat
  pHi : a.P.toNat + 4096 ≤ 2 ^ 48
  pe : ∀ x, (Mt false).perm x = (Mt true).perm x
  ve : ∀ x, (Mt false).vmMeta x = (Mt true).vmMeta x
  ml : Q812CF4.ML (mSecOut p (fun i => i = 0#5) (s false)).mem (Mt false) (Mt true)
  os : Arm64Ct.OsLowEq (O false) (O true)
  osf : ∀ b, (O b).brkStart = (s b).os.brkStart ∧ (O b).fs = (s b).os.fs ∧
    (O b).trace = (s b).os.trace ∧ (O b).sigActions = (s b).os.sigActions ∧
    (O b).sigAltStack = (s b).os.sigAltStack ∧ (O b).sigMask = (s b).os.sigMask ∧
    (O b).sigPending = (s b).os.sigPending
  ph : ∀ b, (O b).physMemAvail + 4096 = (s b).os.physMemAvail
  brk : ∀ b, (O b).brk = a.bcur
  gr : ∀ x, InMRegion p.st p.rs x → InMRegion (npSt p.st a) rs' x
  new : ∀ b x, InMRegion (npSt p.st a) rs' x → InMRegion p.st p.rs x ∨ (s b).mem.perm x = none
  mg : ∀ b, MapGrowth (s b).mem (Mt b) 1 p.B
  lz : ∀ b i, i < 4096 * a.cnt → (Mt b).isLazyFree (a.avb + BitVec.ofNat 64 i) = false
  sep : MSep env (npSt p.st a) rs'
  air : AvailInReserve (npSt p.st a) rs'
  rmap : ∀ b x, (InReserve rs' x ∨ InBrkArea (npSt p.st a) x) → ((Mt b).perm x).isSome
  pnone : ∀ b i, i < 4096 * a.cnt → (Mt b).perm (a.avb + BitVec.ofNat 64 i) = some Perm.protNone
  si1 : 0 < a.cnt →
    a.avb.toNat % 4096 = 0 ∧ 65536 ≤ a.avb.toNat ∧ a.avb.toNat + 4096 * a.cnt ≤ 2 ^ 48
  si2 : p.st.brkStart.toNat ≤ a.bcur.toNat
  si3 : a.bcur.toNat ≤ p.st.brkStart.toNat + 8192 + 4096 * (p.st.metaAreas.length + 1)
  si4 : a.cbrk ≠ 0#64
  si5 : a.cbrk ≠ -1#64 → a.cbrk = a.bcur ∧ a.cbrk.toNat % 4096 = 0
  si6 : 0 < a.shift → 2 ^ (a.shift + 1) - 2 - 2 * a.shift ≤
    (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if a.mm then 1 else 0) + a.cnt

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local irreducible] sxtwV zx

/-- The registers after a successful non-fixed `mmap` returning `x`, with the arguments `av`. -/
noncomputable def mmRegsI (v av : BitVec 5 → BitVec 64) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd v 0 x) 2 (sxtwV (zx (av 2#5)))) 3 (sxtwV (zx (av 3#5)))) 4 (sxtwV (zx (av 4#5))))
    8 222#64

end Q812CI
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_X
/-!
# q812 `__malloc_alloc_meta` (Brief R): `mprotect` from `__malloc_alloc_meta`

`svKI3`: the `svc` step for `mprotect` (`x8 = 226`) with the stack pointer below the entry's and
only the three recorded arguments equal in both runs. `mprotectRunI`: `L2Wrap.mprotectRun` with
per-run registers (`x3`..`x7` and the callee-saved registers may differ) and no bound on the
entry's return address.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2

/-- The registers after a successful `mprotect` with arguments `av`. -/
noncomputable def mpRegsI (v av : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd v 0 0#64) 1 (mpL av)) 2 (sxtwV (av 2#5))) 3
    (av 0#5 + (0xfff#64 + av 1#5))) 4 0xfffffffffffff000#64) 8 226#64


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Z
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `avail_meta_areas` branch to `0x100bdcc`

`rRun`: from `0x100bc10` with `ctx.avail_meta_area_count = W ≠ 0` and `ctx.avail_meta_areas = P`
(page-aligned, all `protNone`): the two pair stores of `x21`–`x24` (`rM1`), the page-size load,
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` (`mprotectRunI`, `mprotect_ok`), on to `0x100bdcc` with
`x21 = P`, the memory `rM1` with the page read-write, and `4096` bytes charged (`mpOs`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The memory after the slow path's two pair stores (`x21`–`x24` at `B + 0x20`). -/
noncomputable def rM1 (m : Memory) (v : BitVec 5 → BitVec 64) (B : BitVec 64) : Memory :=
  (((m.write64 (B + 0x20#64) (v 21#5)).write64 (B + 0x20#64 + 8#64) (v 22#5)).write64 (B + 0x30#64)
    (v 23#5)).write64 (B + 0x30#64 + 8#64) (v 24#5)

/-- The OS state after the `mprotect`: `4096` bytes charged. -/
noncomputable def mpOs (O : LinuxOsState) : LinuxOsState := { O with physMemAvail := O.physMemAvail - 4096 }

/-- The `mprotect` arguments of the slow path. -/
noncomputable def rAv (P : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = 0#5 then P else if i = 1#5 then 4096#64 else 3#64

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZB
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `avail_meta_areas > 0`

`slowR`: from `0x100bc10` (the slow path's entry, `SlowK`'s state) with `0 < availMetaAreas`, the
run ends in `QA`: `rRun` to `0x100bdcc`, then `slowTail` with the new page `P = availMetaAreaBrk`
(`rArgs`), the new mappings `NR = [P, P + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The new page of the `avail_meta_areas` branch. -/
noncomputable def rArgs (st : MallocngState) : NPArgs :=
  ⟨st.availMetaAreaBrk, true, st.availMetaAreas - 1, st.availMetaAreaBrk + 4096#64,
    st.metaAllocShift, st.ctxBrk, st.brkCur⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The memory of a `PROT_NONE` mapping of `[x, x + n)`. -/
noncomputable def mzM (m : Memory) (x : BitVec 64) (n : Nat) : Memory :=
  (m.mapZero x n).setPermNonFrozen x n Perm.protNone

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The words of `ctx` the branch stores: `avail_meta_area_count`, `meta_alloc_shift`
(`ctx + 0x28 .. ctx + 0x38`) and `avail_meta_areas` (`ctx + 0x48`). -/
noncomputable def CtxW (a : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x28#64) 0x10 a ∨ InRange (mallocCtxAddr + 0x48#64) 8 a

/-- The `mmap` arguments: `len = 4096 * N`, `PROT_NONE`, `MAP_PRIVATE|MAP_ANONYMOUS`, `fd = -1`. -/
noncomputable def mAv (N : Nat) : BitVec 5 → BitVec 64 := fun i =>
  if i = 1#5 then BitVec.ofNat 64 (4096 * N) else if i = 3#5 then 0x22#64
  else if i = 4#5 then 0xffffffff#64 else 0#64

/-! ## Memory of the mapping -/

/-- The memory after the branch's three stores to `ctx`. -/
noncomputable def mM3 (M : Memory) (N sh : Nat) (x : BitVec 64) : Memory :=
  (((M.write64 (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1))).write64
    (mallocCtxAddr + 0x28#64 + 8#64) (BitVec.ofNat 64 (sh + 1))).writeSized .X64
    (mallocCtxAddr + 0x48#64) (x + 4096#64))

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The `mmap` branch's new page and reservation: `P = x + 4096`, `2^(shift+1) - 2` pages left. -/
noncomputable def mArgs (st : MallocngState) (x : BitVec 64) : NPArgs :=
  ⟨x + 4096#64, true, 2 ^ (st.metaAllocShift + 1) - 2, x + 4096#64 + 4096#64, st.metaAllocShift + 1,
    0xffffffffffffffff#64, st.brkCur⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZH
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `mmap` branch from `0x100bc70`, generalized

`mTail`: from any state at `0x100bc70` whose memory differs from the entry's only in the
336-byte window and `ctx.brk` (set to `-1`), whose frame reads as after `pRun`, with `x20`,
`x24` and the callee-saved registers as at entry: `mRun`, then `slowTail` with `mArgs p.st x`.
Shared by the `ctx.brk = -1` path and the two `brk`-failure paths.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- Bytes of `ctx.brk`. -/
noncomputable abbrev R398 (a : BitVec 64) : Prop := InRange (mallocCtxAddr + 0x398#64) 8 a

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZJ
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` branch with `ctx.brk = C ∉ {0, -1}`

`b2Run`: from `0x100bc34` (`ldr x21, [x1, #0x398]` = `C`, `cmn`/`b.eq` and `cbz` not taken,
`x22 = C + 4096`, `brk(x22)`, `cmp x22, x0`, `b.eq`):
* success (`HS`): at `0x100bd28` with `[C, C + 4096)` mapped zero-filled read-write (`mapZero`), the
  break `C + 4096` and a page charged (`brkOs`);
* failure (`HF`): `x0 = ctx`, `x2 = -1`, `ldr x1, [x0, #0x28]` (= 0), `str x2, [x0, #0x398]`,
  `cbnz x1` not taken, at `0x100bc70` with `ctx.brk = -1`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The OS state after a successful one-page `brk` from `C`. -/
noncomputable def brkOs (O : LinuxOsState) (C : BitVec 64) : LinuxOsState :=
  { O with brk := C + 4096#64, physMemAvail := O.physMemAvail - 4096 }

/-- The registers at the `svc` of the `brk` branch. -/
noncomputable def b2V (v : BitVec 5 → BitVec 64) (C : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd v 21#5 C) 22#5 (C + 4096#64)) 8#5 214#64) 0#5 (C + 4096#64)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZK
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `ctx.brk = C ∉ {0, -1}`

`slowB2`: from `0x100bc10` with `avail_meta_areas = 0` and `ctx.brk = C ∉ {0, -1}`: `pRun`, then
`b2Run`; a failed `brk` goes on through `mTail` (the `mmap` branch); a successful `brk` is handed to
`HOK` (the tail from `0x100bd28`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The registers at `0x100bc10` (`SlowK`'s state). -/
noncomputable def VV0 (s : Bool → State) (n : Nat) (b : Bool) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 (BitVec.ofNat 64 n)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The `brk` branch's new page `C` (no reservation; the break moves to `C + 4096`). -/
noncomputable def bArgs (st : MallocngState) : NPArgs :=
  ⟨st.ctxBrk, false, 0, st.ctxBrk + 4096#64, st.metaAllocShift, st.ctxBrk + 4096#64,
    st.ctxBrk + 4096#64⟩

/-- The bytes of `ctx.avail_meta_area_count`. -/
noncomputable abbrev R28 (a : BitVec 64) : Prop := InRange (mallocCtxAddr + 0x28#64) 8 a

/-- The memory after the pair stores of `pRun`. -/
noncomputable def m0M (s : Bool → State) (n : Nat) (b : Bool) : Memory :=
  rM1 (fM (s b) (fB (s false).sp)) (VV0 s n b) (fB (s false).sp)

/-- The memory at `0x100bdcc` on the `brk` success path. -/
noncomputable def mtB (s : Bool → State) (n : Nat) (C : BitVec 64) (b : Bool) : Memory :=
  (((m0M s n b).mapZero C 4096).write64 (mallocCtxAddr + 0x28#64) 1#64).write64
    (mallocCtxAddr + 0x398#64) (C + 4096#64)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZM
/-!
# q812 `__malloc_alloc_meta` (Brief R): `SlowK` from its four paths

`slowK_of`: `SlowK` for every `p, s` from `slowR` (`avail_meta_areas > 0`), `slowM`
(`ctx.brk = -1`), `slowB2` + `b2Ok` (`ctx.brk ∉ {0, -1}`) and the `ctx.brk = 0` path `SlowB1`
(taken as a premise here).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- `SlowK` restricted to the first `brk` path (`ctx.brk = 0`, no `meta_area` yet). -/
noncomputable def SlowB1 (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  AC env p s → p.st.initDone = 1 → p.st.freeMetaRing = [] → p.st.availMetaCount = 0 →
    p.st.availMetaAreas = 0 → p.st.ctxBrk = 0#64 →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T (QA env p s)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZN
/-!
# q812 `__malloc_alloc_meta` (Brief R): musl's `mmap` with `MAP_FIXED`

`mmapFxRun`: musl's `mmap` (`0x100d114`) with `flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`,
`prot = PROT_NONE` and `len = 4096` at a page-aligned `A` without frozen bytes: the fixed branch
(`tbnz w19, #4` taken) saves `x1`, `x5`, calls `__vm_wait` (with `vmlock` zero), reloads them and
joins the common path; the kernel's deterministic `MAP_FIXED` result is `A`. The memory after the
call is `mzM (unmapNonFrozen A 4096) A 4096` with the 96 bytes below the entry stack pointer
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CI (mmRegsI )

/-- The OS state after a `PROT_NONE` `MAP_FIXED` mapping reclaiming `n` bytes. -/
noncomputable def fxOs (O : LinuxOsState) (n : Nat) : LinuxOsState :=
  { O with physMemAvail := O.physMemAvail + n }

attribute [local irreducible] sxtwV zx

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZO
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area (`ctx.brk = 0`)

`b1Run`: from `0x100bc34` with `ctx.brk = 0` (`ldr`, `cmn`/`b.eq` not taken, `cbz` taken): `brk(0)`
returns the break `S` (= its start), `B0 = alB S` rounds it up to a page, `ctx.brk := B0`,
`brk(B0 + 8192)`, `cmp`/`b.ne`:
* failure (`HF`): the tail at `0x100bc5c` as in `b2Run` (`ctx.brk := -1`), at `0x100bc70`;
* success (`HS`): `ldr x0, [x1, #0x398]` (= `B0`), `x21 = B0 + 4096`, the `mmap` arguments
  `(B0, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0)` and `bl mmap`, at
  `0x100d114` with `[B0, B0 + 8192)` mapped zero-filled read-write.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- musl's page round-up of the break `S` (`(-S & 4095) + S`). -/
noncomputable def alB (S : BitVec 64) : BitVec 64 := ((-S) &&& 4095#64) + S

/-- The OS state after the first area's `brk(B0 + 8192)`. -/
noncomputable def b1Os (O : LinuxOsState) (B0 : BitVec 64) : LinuxOsState :=
  { O with brk := B0 + 8192#64, physMemAvail := O.physMemAvail - 8192 }

/-- The success condition of the first area's `brk`. -/
noncomputable def B1G (m : Memory) (S : BitVec 64) : Prop :=
  S.toNat ≤ (alB S).toNat ∧ (alB S).toNat + 8192 + BRK_GUARD_GAP ≤ USER_VA_LIMIT ∧
    m.canMap (alB S) (8192 + BRK_GUARD_GAP) = true

/-- The arguments of the first area's `MAP_FIXED` `mmap`. -/
noncomputable def b1A (S : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (fun _ => 0#64) 0#5 (alB S)) 1#5 4096#64) 2#5 0#64) 3#5 0x32#64) 4#5
    0xffffffff#64) 5#5 0#64

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZP
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area's tail

`b1Ok`: at `0x100bd28` after the first area's `brk(B0 + 8192)` and the `MAP_FIXED` `PROT_NONE`
guard page `[B0, B0 + 4096)` (`B0 = alB brkStart`): `ctx.avail_meta_area_count := 1`,
`ctx.brk := B0 + 8192`, `b 0x100bdcc`, then `slowTail` with the new page `B0 + 4096` (`b1Args`),
the reservations unchanged and `NR = [B0, B0 + 8192)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )
open Q812CI (mmRegsI)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The first area's arguments: the new page `B0 + 4096`, the break `B0 + 8192`. -/
noncomputable def b1Args (st : MallocngState) (B0 : BitVec 64) : NPArgs :=
  ⟨B0 + 4096#64, false, 0, B0 + 8192#64, st.metaAllocShift, B0 + 8192#64, B0 + 8192#64⟩

/-- The memory at `0x100bdcc` on the first area's path. -/
noncomputable def mtB1 (M : Memory) (B0 : BitVec 64) : Memory :=
  ((M.write64 (mallocCtxAddr + 0x28#64) 1#64).write64 (mallocCtxAddr + 0x398#64) (B0 + 8192#64))

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZR
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first call's initialization, straight-line pieces

The code from `0x100bb88` (the `initDone = 0` branch): seed `[sp+0x48] := (sp+0x48)·0x41c64e6d`,
walk the `auxv` vector `libc.auxv` (`x19 = 16 i`), on every `AT_RANDOM` (key 25) entry
`memcpy(sp+0x48, val+8, 8)`, at the terminating key 0 `ctx.secret := [sp+0x48]`,
`ctx.init_done := 1`, `ldp x21, x22`, back to `0x100bb48`.

* `initPro`: `0x100bb88` to the loop head `0x100bbd8` (`x19 = 0`, `x0 = auxv`);
* `keyStep`: the loop head with key `K` at `auxv + x19`: `K = 0` to `0x100bbec`, `K = 25` to
  `0x100bbb8`, otherwise `x19 += 16` and back to `0x100bbd8`;
* `randPre`: `0x100bbb8` to the `bl memcpy` (at `0x100d670`, `x30 = 0x100bbd0`,
  `x0 = sp+0x48`, `x1 = val+8`, `x2 = 8`);
* `randPost`: `0x100bbd0` (after `memcpy`) to the loop head with `x19 += 16`;
* `initExit`: `0x100bbec` to `0x100bb48`.

All are generic in the memory and the registers; the loop (with `memOk.memcpy` per `AT_RANDOM`
entry) and the rest of the call after `0x100bb48` remain.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The seed `musl` stores before reading `AT_RANDOM`: `(sp+0x48) · 0x41c64e6d`. -/
noncomputable def iSeed (B : BitVec 64) : BitVec 64 := (B + 0x48#64) * 0x41c64e6d#64

/-- The memory at the loop head after the prologue: `x21`, `x22` saved, the seed stored. -/
noncomputable def iM (m : Memory) (v : BitVec 5 → BitVec 64) (B : BitVec 64) : Memory :=
  ((m.write64 (B + 0x20#64) (v 21#5)).write64 (B + 0x20#64 + 8#64) (v 22#5)).write64
    (B + 0x48#64) (iSeed B)

/-- The registers at the loop head after the prologue. -/
noncomputable def iV (v : BitVec 5 → BitVec 64) (B ax : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd v 1#5 0x4e6d#64) 21#5 (B + 0x48#64)) 1#5 0x41c64e6d#64)
    0#5 0x1010f78#64) 19#5 0#64) 1#5 (iSeed B)) 22#5 0x1010f78#64) 0#5 ax

section
variable {s E : Bool → State}

/-- The memory after the exit: `ctx.secret := [sp+0x48]`, `ctx.init_done := 1`. -/
noncomputable def xM (m : Memory) (B : BitVec 64) : Memory :=
  (m.writeSized .X64 mallocCtxAddr (m.read64 (B + 0x48#64))).writeSized .W32 (mallocCtxAddr + 8#64) 1#64

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZS
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `memcpy` of the `AT_RANDOM` seed

`randCall`: the `bl memcpy` at `0x100bbcc` (state at `0x100d670`, `x0 = D`, `x1 = Rp`, `x2 = 8`,
`x30 = 0x100bbd0`) through `ChachaPolyCt.memOk`'s `memcpy` contract. The call's secrets are the
registers and bytes that differ between the two runs (`dSec`), so the contract's `LowEq`
precondition holds by definition; the public-argument clauses are the equal `x0`–`x2`, `x30`.
The continuation gets the contract's postcondition for each run.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The secrets of two states: what differs between them. -/
noncomputable def dSec (u₁ u₂ : State) : Arm64Ct.Secrets where
  regs i := u₁.regs.read i ≠ u₂.regs.read i
  vlo i := (u₁.vregs.read i).extractLsb' 0 64 ≠ (u₂.vregs.read i).extractLsb' 0 64
  vhi i := (u₁.vregs.read i).extractLsb' 64 64 ≠ (u₂.vregs.read i).extractLsb' 64 64
  flags := True
  mem a := u₁.mem.read8 a ≠ u₂.mem.read8 a

/-- The call's public arguments. -/
noncomputable def cArgs (S : Bool → State) (lo D Rp : BitVec 64) : PlainArgs CopyArgs :=
  ⟨dSec (S false) (S true), lo, ⟨D, Rp, 8⟩⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZT
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `auxv` walk of the first call

`LI … i T`: the state `T` at the loop head `0x100bbd8` after `i` entries (`x19 = 16 i`,
`x0 = auxv`, `x20`–`x29` fixed, memory as `M0` off the seed slot `[B+0x48, B+0x50)` and the
stack below `B`, permissions and VM metadata as `M0`, the seed slot equal in both runs).
`loopRun`: from `LI 0` to `LI n` (`n` the number of entries before the terminating key 0),
each `AT_RANDOM` entry through `randPre`, `randCall` (`memOk.memcpy`) and `randPost`, every other
entry through `keyStep`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] upd

/-- The loop invariant at `0x100bbd8` after `i` entries. -/
structure LI (T : Bool → State) (B lo A : BitVec 64) (M0 : Bool → Memory)
    (w : Bool → BitVec 5 → BitVec 64) (O : Bool → LinuxOsState) (VL : Bool → BitVec 5 → BitVec 64)
    (E31 : Prop) (i : Nat) : Prop where
  pc : ∀ b, (T b).pc = 0x100bbd8#64
  sp : ∀ b, (T b).sp = B
  run : ∀ b, (T b).status = .Running
  dit : ∀ b, (T b).dit = true
  ld : ∀ b, ImageLoaded (T b)
  r0 : ∀ b, (T b).regs.read 0#5 = A
  r19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 (16 * i)
  rhi : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j.toNat ≤ 29 → (T b).regs.read j = w b j
  pv : ∀ b a, (T b).mem.perm a = (M0 b).perm a ∧ (T b).mem.vmMeta a = (M0 b).vmMeta a
  rd : ∀ b a, ¬ (InRange (B + 0x48#64) 8 a ∨ stackBelow lo B a) → (T b).mem.read8 a = (M0 b).read8 a
  seed : ∀ j, j < 8 → (T false).mem.read8 (B + 0x48#64 + BitVec.ofNat 64 j) =
    (T true).mem.read8 (B + 0x48#64 + BitVec.ofNat 64 j)
  os : ∀ b, (T b).os = O b
  tp : ∀ b, (T b).tpidrEl0 = tpAddr
  xfp : (T false).fpsr = (T true).fpsr
  xex : (T false).exclFails = (T true).exclFails
  vl : ∀ b (j : BitVec 5), 8 ≤ j.toNat → j.toNat ≤ 15 →
    ((T b).vregs.read j).extractLsb' 0 64 = VL b j
  r31 : E31 → (T false).regs.read 31 = (T true).regs.read 31

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZU
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first call's initialization up to `0x100bb48`

`initRun`: from `InitK`'s state at `0x100bb88` (`initDone = 0`) through `initPro`, the `auxv`
walk `loopRun` (the vector and its `AT_RANDOM` seed from `MStart`, off `others` by `HeapEnvOk`,
so off the stack and public) and the exit (`keyStep` at the terminating key 0, `initExit`) to
`0x100bb48` with `ctx.secret := [B+0x48]` and `ctx.init_done := 1` (memory `xM`).
`rd64_readLe`, `u64_rd`: `read64` against `readLe` and `U64At`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] upd

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The memory at the loop head after `initPro`. -/
noncomputable abbrev M0I (s : Bool → State) (B : BitVec 64) (b : Bool) : Memory :=
  iM (fM (s b) B) (fR (s b) B 0#64) B

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZW
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`fRX`, `SlowKX`: `SlowK` with `x30` any value (after the initialization it is `memcpy`'s
leftover). `slowRX`: `slowR` (copied) for `fRX`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
/-- `fR` with `x30 := y`: after the first call's initialization `x30` is `memcpy`'s leftover
(dead on every slow path). -/
noncomputable def fRX (u : State) (y B x0 : BitVec 64) : BitVec 5 → BitVec 64 := upd (fR u B x0) 30#5 y

/-- The registers at `0x100bc10`, `x30` generic. -/
noncomputable def VV0X (s : Bool → State) (X : Bool → BitVec 64) (n : Nat) (b : Bool) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
    (BitVec.ofNat 64 n)

/-- `SlowK` with `x30` generic at `0x100bc10`. -/
noncomputable def SlowKX (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  AC env p s → p.st.initDone = 1 → p.st.freeMetaRing = [] → p.st.availMetaCount = 0 →
    ∀ (X : Bool → BitVec 64) (T : Bool → State), (∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T (QA env p s)

/-- `SlowB1` with `x30` generic. -/
noncomputable def SlowB1X (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  AC env p s → p.st.initDone = 1 → p.st.freeMetaRing = [] → p.st.availMetaCount = 0 →
    p.st.availMetaAreas = 0 → p.st.ctxBrk = 0#64 →
    ∀ (X : Bool → BitVec 64) (T : Bool → State), (∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T (QA env p s)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`b2OkX`: `b2Ok` (copied) for `fRX`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized
/-- `m0M` with `x30` generic. -/
noncomputable def m0MX (s : Bool → State) (X : Bool → BitVec 64) (n : Nat) (b : Bool) : Memory :=
  rM1 (fM (s b) (fB (s false).sp)) (VV0X s X n b) (fB (s false).sp)

/-- `mtB` with `x30` generic. -/
noncomputable def mtBX (s : Bool → State) (X : Bool → BitVec 64) (n : Nat) (C : BitVec 64) (b : Bool) : Memory :=
  (((m0MX s X n b).mapZero C 4096).write64 (mallocCtxAddr + 0x28#64) 1#64).write64
    (mallocCtxAddr + 0x398#64) (C + 4096#64)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZE
/-!
# q812 `__malloc_alloc_meta` (Brief R): the memory after the initialization

`Rel p s Tn`: the memory `xM (Tn b).mem B` the initialization leaves (`Tn` as `LI` describes it
after the `auxv` walk, `B = fB (s false).sp`) against the entry memory `(s b).mem`: the same
permissions and VM metadata everywhere, the same bytes off the stack below the entry `sp` and off
`[ctx, ctx + 12)`, the frame words the prologue stored, `ctx.secret` the seed word `sdW s Tn`
(equal in both runs) and `ctx.init_done = 1`. `relOf`: `Rel` from `LIn`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The `auxv` walk's invariant at its end, as `initRun` hands it on. -/
noncomputable abbrev LIn (s Tn : Bool → State) (lo A : BitVec 64) (E31 : Prop) (n : Nat) : Prop :=
  LI Tn (fB (s false).sp) lo A (M0I s (fB (s false).sp))
    (fun b => iV (fR (s b) (fB (s false).sp) 0#64) (fB (s false).sp) A) (fun b => (s b).os)
    (fun b j => ((s b).vregs.read j).extractLsb' 0 64) E31 n

/-- The seed word the initialization stores in `ctx.secret`. -/
noncomputable def sdW (s Tn : Bool → State) : BitVec 64 := (Tn false).mem.read64 (fB (s false).sp + 0x48#64)

/-- The memory after the initialization against the entry's. -/
structure Rel (p : MArgs) (s Tn : Bool → State) : Prop where
  pv : ∀ b a, (xM (Tn b).mem (fB (s false).sp)).perm a = (s b).mem.perm a ∧
    (xM (Tn b).mem (fB (s false).sp)).vmMeta a = (s b).mem.vmMeta a
  rd : ∀ b a, ¬ stackBelow p.stackLo (s false).sp a → ¬ InRange mallocCtxAddr 12 a →
    (xM (Tn b).mem (fB (s false).sp)).read8 a = (s b).mem.read8 a
  fr : ∀ b o, o + 8 ≤ 0x20 →
    (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
      (fM (s b) (fB (s false).sp)).read64 (fB (s false).sp + BitVec.ofNat 64 o)
  f20 : ∀ b, (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x20#64) =
    (s b).regs.read 21
  f28 : ∀ b, (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x20#64 + 8#64) =
    (s b).regs.read 22
  sec : ∀ b, U64At (xM (Tn b).mem (fB (s false).sp)) mallocCtxAddr (sdW s Tn)
  ini : ∀ b, U32At (xM (Tn b).mem (fB (s false).sp)) (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 1)
  xw : ∀ b, Q772.Wrote (InRange mallocCtxAddr 12) (Tn b).mem (xM (Tn b).mem (fB (s false).sp))
  trw : ∀ b a, IsRw (s b).mem a → IsRw (Tn b).mem a

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): the stand-in entry after the initialization

`sP s Tn T`: an entry state at `0x100bb2c` with the memory the initialization leaves
(`xM (Tn b).mem B`), the entry's `sp`, `x19`–`x30` and flags, the registers `x0`–`x18` and `x31`
of the state `T` at `0x100bc10`, and `Tn`'s SIMD registers, `FPSR`, exclusive schedule and OS
state. `pP p SP σ`: `p` with `init_done = 1`, `secret = σ`, and as secrets also `x1`–`x18`, the
SIMD registers other than the low halves of `v8`–`v15`, the flags and the stack below `SP`.
`acP`: `AC env (pP …) (sP …)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

/-- The stand-in's registers. -/
noncomputable def sPR (s T : Bool → State) (b : Bool) : RegFile :=
  ⟨fun j => if 19 ≤ j.toNat ∧ j.toNat ≤ 30 then (s b).regs.read j else (T b).regs.read j⟩

/-- The stand-in entry. -/
noncomputable def sP (s Tn T : Bool → State) (b : Bool) : State :=
  { Tn b with
    pc := 0x100bb2c#64
    sp := (s b).sp
    regs := sPR s T b
    mem := xM (Tn b).mem (fB (s false).sp)
    pstate := (s b).pstate }

/-- The stand-in's secrets. -/
noncomputable def secP (p : MArgs) (SP : BitVec 64) : Arm64Ct.Secrets where
  regs i := p.sec.regs i ∨ (i.toNat ≤ 18 ∧ i ≠ 0#5)
  vlo i := p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := p.sec.mem a ∨ stackBelow p.stackLo SP a

/-- The stand-in's parameters. -/
noncomputable def pP (p : MArgs) (SP σ : BitVec 64) : MArgs :=
  { p with sec := secP p SP, st := { p.st with initDone := 1, secret := σ } }

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV4_A
/-!
# q812 `__malloc_alloc_meta`, v4 (Brief R): the strengthened stop `QA4`

`QA4` is `QA` with the last postcondition conjunct of `ml2_allocMetaOk_v4` (no `meta_area`
page carved: reservations and shift unchanged) on the same witness. `finalA4`, `finNS4`,
`popFin4`, `doneA4`: copies of `finalA`, `finNS`, `popFin`, `doneA` for `QA4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM4

open Q812AM3
open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-- `__malloc_alloc_meta`'s v4 postcondition. -/
noncomputable def APost4 (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [s.regs.read 0]) s ∧
    MGrow p.st w.st p.rs w.rs (p.fl ++ [s.regs.read 0]) s₀ s ∧
    MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
    AllocMetaSame p.st w.st ∧
    U64At s.mem (s.regs.read 0) 0#64 ∧ U64At s.mem (s.regs.read 0 + 8#64) 0#64 ∧
    (∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none) ∧
    (metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift)

/-- The stop condition of the v4 contract. -/
noncomputable def QA4 (env : HeapEnv) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ APost4 env p w (s b) (S' b)

end Q812AM4
end

section
-- module Solutions.Q837L.Q812.CoreImplD5
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2


section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `n` bytes zeroed from `A`, one by one. -/
noncomputable def zz (m : Memory) (A : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8

end

end Q812CI
end

section
-- module Solutions.Q837L.Q812.NtFree_P1
/-!
# q812 `nontrivial_free` (Brief S): the vacated state, pure facts

* `si_lower`: `StateInv` survives lowering `nextAllocId` to a bound of every allocation id;
* `VD`: the facts `Vacated st gPos idx` names (the group `g`, the slot's header `h3`, the state
  `W` with the slot handed out again under the fresh id `st.nextAllocId`);
* `stF st g fm`: `st` with `g`'s `freed_mask` set to `fm`, its invariants when the slot's bit is set
  in `fm` and the group stays on its active ring (the freed-bit path).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## List helpers -/

/-! ## Lowering `nextAllocId` -/

/-! ## The vacated state -/

/-- `g` with slot `idx` handed out as a user block (`withUserSlot`'s group). -/
noncomputable def gw (g : GroupDesc) (idx N req off : Nat) : GroupDesc :=
  { g with slots := g.slots.set idx (.userAlloc N req off) }

/-- What `Vacated st gPos idx` gives. -/
structure VD (st : MallocngState) (gPos idx : Nat) (g : GroupDesc) (h3 : BitVec 8 × BitVec 16)
    (req off : Nat) : Prop where
  hg : st.groups[gPos]? = some g
  hs : g.slots[idx]? = some (.free (some h3))
  hsi : StateInv (withUserSlot st gPos idx req off)
  hmx : MExtraInv (withUserSlot st gPos idx req off)
  hnet : NoEmptyTrimmed (withUserSlot st gPos idx req off)

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.gpos (V : VD st gPos idx g h3 req off) : gPos < st.groups.length :=
  (List.getElem?_eq_some_iff.1 V.hg).1

theorem VD.hidx (V : VD st gPos idx g h3 req off) : idx < g.slots.length :=
  (List.getElem?_eq_some_iff.1 V.hs).1

/-- The group in `W`. -/
noncomputable abbrev VD.gW (V : VD st gPos idx g h3 req off) : GroupDesc := gw g idx st.nextAllocId req off

/-! ## `st` with `g`'s `freed_mask` replaced -/

/-- `g` with `freed_mask` `fm`. -/
noncomputable abbrev gF (g : GroupDesc) (fm : BitVec 32) : GroupDesc := { g with freedMask := fm }

/-- `st` with `g`'s `freed_mask` set to `fm`. -/
noncomputable def stF (st : MallocngState) (g : GroupDesc) (fm : BitVec 32) : MallocngState :=
  { st with groups := st.groups.map (uG g.groupId (gF g fm)) }

end

/-! ## The freed-bit state's invariants -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M1
/-!
# q812 `nontrivial_free` (Brief S): the entry run, `0x100b320`–`0x100b36c`

`stp x29, x30, [sp, #-0x20]!; mov w2, #2; mov x29, sp; stp x19, x20, [sp, #0x10]; mov x19, x0;
mov w0, #1; lsl w1, w0, w1` (`self`), the `meta` flags byte, `freed_mask`, `avail_mask`, the flags
halfword, `mask = freed | avail`, `all = (2 << last) - 1`, `sc`, and `cmp self + mask, all`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The frame the prologue writes: `x29, x30` at `B`, `x19, x20` at `B + 0x10`. -/
noncomputable def nM (u : State) (B : BitVec 64) : Memory :=
  (((u.mem.write64 B (u.regs.read 29)).write64 (B + 8#64) (u.regs.read 30)).write64 (B + 0x10#64)
    (u.regs.read 19)).write64 (B + 0x10#64 + 8#64) (u.regs.read 20)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_X
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812NF

open Q812C (TR upd)
open Q812L2

/-- The base `E0` with the failure stream `l`. -/
noncomputable abbrev eB (E0 : State) (l : List Bool) : State := { E0 with exclFails := l }

noncomputable def xS (u : State) (A : BitVec 64) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 3#5 0#64, pc := u.pc + 4#64, mem := Mem.writeSized u.mem MemWidth.W32 A (u.regs.read 0#5) }

noncomputable def xF (u : State) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 3#5 1#64, pc := u.pc + 4#64 }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M2
/-!
# q812 `nontrivial_free` (Brief S): the contract's pre- and postcondition, the entry context, the stop

* `NPre`, `NPost`: the published contract's pre- and postcondition (`ml2_nontrivialFreeOk_v2`);
* `QN`: the stop condition `ctCallOut_of_treach` asks;
* `NC`: what both runs have at the entry;
* `finalN`: `QN` at a return whose memory differs from the entry's only in bytes of the call's
  footprint, read-write, neither frozen nor in the GOT.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR upd)
open Q812L2

/-- The contract's precondition. -/
noncomputable def NPre (env : HeapEnv) (p : MArgs) (s : State) : Prop :=
  Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
    ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
    ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
      s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s

/-- The contract's postcondition. -/
noncomputable def NPost (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
    s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
    w.rs = p.rs ∧
    Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
    MBody env p.L w.st p.rs p.fl s ∧
    FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)

/-- The secrets after the call. -/
noncomputable abbrev nSecOut (p : MArgs) (s₀ : State) : Arm64Ct.Secrets :=
  mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀

/-- The stop condition. -/
noncomputable def QN (env : HeapEnv) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (nSecOut p (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ NPost env p w (s b) (S' b)

/-- The entry context. -/
structure NC (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop where
  pc : ∀ b, (s b).pc = 0x100b320#64
  run : ∀ b, (s b).status = .Running
  ld : ∀ b, ImageLoaded (s b)
  eok : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  al : ∀ b, (s b).sp.toNat % 16 = 0
  ra : ∀ b, (s b).regs.read 30 ∈ [0x100ba94#64, 0x100b724#64]
  pre : ∀ b, NPre env p (s b)
  low : Arm64Ct.LowEq p.sec (s false) (s true)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_T1
/-!
# q812 `nontrivial_free` (Brief S): carrying `MBody` to a new pure state

`RT st st'`: every group of `st'` has a group of `st` with the same id, mapping length and address,
and `st'` has `st`'s `meta_area` pages, break and reservation count. Then `st'`'s regions lie in
`st`'s (`RT.reg`) and `MSep` carries over (`RT.msep`). `mbody_tr`: `MBody` of `st` at `s` gives
`MBody` of `st'` at `s'` from `MRep s' st'`, the same user blocks, the counts, the `meta` slots in
flight, and memory whose permissions, VM metadata and image bytes (outside the allocator's static
data) are unchanged.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

/-- The fields of a group the regions use. -/
noncomputable def gKey (x : GroupDesc) : Nat × Nat × BitVec 64 := (x.groupId, x.mapPages, x.groupAddr)

/-- `st'`'s regions are among `st`'s. -/
structure RT (st st' : MallocngState) : Prop where
  sub : ∀ y ∈ st'.groups, ∃ x ∈ st.groups, gKey x = gKey y
  ma : st'.metaAreas = st.metaAreas
  bs : st'.brkStart = st.brkStart
  bc : st'.brkCur = st.brkCur
  sh : st'.metaAllocShift = st.metaAllocShift

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_F1a
/-!
# q812 `nontrivial_free` (Brief S): the postcondition when no group is freed

`stM st f ar`: every group mapped by `f`, which keeps each group's id, mapping, address, `meta` and
user blocks (masks and ring links may change), and active rings `ar`. `postM`: from the new state's
invariants and representation, the contract's pure and representation clauses with nothing to unmap
(`FreedMap` with length `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

/-- `st` with every group mapped by `f` and active rings `ar`. -/
noncomputable def stM (st : MallocngState) (f : GroupDesc → GroupDesc) (ar : List (List Nat)) : MallocngState :=
  { st with groups := st.groups.map f, activeRings := ar }

/-- `f` keeps what the regions, the user blocks and the `meta` slots use. -/
structure GM (f : GroupDesc → GroupDesc) : Prop where
  key : ∀ x, gKey (f x) = gKey x
  ub : ∀ x, UB (f x) = UB x
  ma : ∀ x, (f x).metaAddr = x.metaAddr

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A2
/-!
# q812 `nontrivial_free` (Brief S): the entry with the contract's values, and the freed-bit post

* `NC.entry`: `entryN` with `x0 = g.meta`, `w1 = idx` and `g`'s flags and masks read through the
  prologue's frame;
* `fF`, `stF_eq'`: the freed-bit state as `stM` (every group with `g`'s id gets the new mask);
* `postA`: the postcondition's pure and representation clauses for the freed-bit state at a return
  whose memory is the prologue's frame with the new `freed_mask` stored.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR upd fsub32)
open Q812L2
open Q812CF4 (ML)

/-! ## Small facts -/

/-! ## The freed-bit state as `stM` -/

/-- Every group with id `gid` gets `freed_mask` `fm`. -/
noncomputable def fF (gid : Nat) (fm : BitVec 32) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then { x with freedMask := fm } else x

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E1
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the ring with one group appended (lists)

`ringPrev`/`ringNext` of `A ++ [a]` against those of `A`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## `sU` with ring links and active rings replaced (after `CoreFree3`'s `UH`) -/

/-- `x` with ring links `P x`, `Nx x`. -/
noncomputable def lk (P Nx : GroupDesc → BitVec 64) (x : GroupDesc) : GroupDesc :=
  { x with prevMeta := P x, nextMeta := Nx x }

/-- `sU st g idx ns fm N` with every group's ring links replaced by `lk P Nx` and active rings
`ar`. -/
noncomputable def qS (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) (P Nx : GroupDesc → BitVec 64) (ar : List (List Nat)) : MallocngState :=
  { st with nextAllocId := N,
            groups := st.groups.map (fun x => lk P Nx (uG g.groupId (gU g idx ns fm) x)),
            activeRings := ar }

/-- `UH` without its off-ring clause (the group joins a ring), for `qS`. -/
structure UQ (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) (P Nx : GroupDesc → BitVec 64) (ar : List (List Nat)) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  nn : ∀ c p o, g.slots[idx] ≠ .nestedGroup c p o
  hN : st.nextAllocId ≤ N
  fm1 : g.availMask &&& fm = 0#32
  fm2 : fm.toNat < 2 ^ (g.lastIdx + 1)
  fm3 : ∀ i, g.activeIdx < i → i ≤ g.lastIdx → fm.getLsbD i = true
  fm4 : g.sc < 48 → (g.availMask ≠ 0#32 ∨ fm ≠ 0#32) → sizeClassStride g.sc ≤ g.stride
  fmo : ∀ j, j ≠ idx → fm.getLsbD j = g.freedMask.getLsbD j
  hns : SC (qS st g idx ns fm N P Nx ar) (gU g idx ns fm) idx
    (((g.availMask ||| fm).getLsbD idx) || decide (g.activeIdx < idx)) ns
  huid : ((qS st g idx ns fm N P Nx ar).groups.flatMap userAllocIds).Nodup

/-- `Same` without the ring links. -/
structure SameQ (x y : GroupDesc) : Prop where
  gid : y.groupId = x.groupId
  sc : y.sc = x.sc
  mp : y.mapPages = x.mapPages
  ps : y.parentSlot = x.parentSlot
  nd : y.nestingDepth = x.nestingDepth
  ga : y.groupAddr = x.groupAddr
  nb : y.nestedBytes = x.nestedBytes
  ai : y.activeIdx = x.activeIdx
  li : y.lastIdx = x.lastIdx
  ma : y.metaAddr = x.metaAddr
  av : y.availMask = x.availMask
  str : y.stride = x.stride

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat} {P Nx : GroupDesc → BitVec 64} {ar : List (List Nat)}

/-- The image of a group. -/
noncomputable abbrev qG (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (P Nx : GroupDesc → BitVec 64) (x : GroupDesc) : GroupDesc :=
  lk P Nx (uG g.groupId (gU g idx ns fm) x)

theorem UQ.eq (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids U.hsi) hx U.hg h

theorem UQ.len (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups) :
    (qG g idx ns fm P Nx x).slots.length = x.slots.length := by
  by_cases h : x.groupId = g.groupId
  · rw [qG, uG_eq h, U.eq hx h]; simp [gU, lk]
  · rw [qG, uG_ne h]; rfl

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E2
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the state's invariants

`eP st g`, `eN st g`, `eAr st g`: the ring links and active rings after `queue` appends `g` to the
ring of its class (`R ++ [g]`, `R = st.activeRings[g.sc]`): `g` gets the old tail and head as
neighbours, the head's `prev` and the tail's `next` become `g` (both, for a one-group ring); an
empty ring becomes `[g]` with `g` its own neighbour. `UQ.siE`: `StateInv` of the new state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The ring of `g`'s class. -/
noncomputable abbrev eR (st : MallocngState) (g : GroupDesc) : List Nat := st.activeRings.getD g.sc []

/-- Its `meta` addresses. -/
noncomputable abbrev eA (st : MallocngState) (g : GroupDesc) : List (BitVec 64) := (eR st g).map (fmeta st)

/-- `prev` after `queue`. -/
noncomputable def eP (st : MallocngState) (g : GroupDesc) (x : GroupDesc) : BitVec 64 :=
  if x.groupId = g.groupId then (eA st g).getLast?.getD g.metaAddr
  else if (eR st g).head? = some x.groupId then g.metaAddr else x.prevMeta

/-- `next` after `queue`. -/
noncomputable def eN (st : MallocngState) (g : GroupDesc) (x : GroupDesc) : BitVec 64 :=
  if x.groupId = g.groupId then (eA st g).head?.getD g.metaAddr
  else if (eR st g).getLast? = some x.groupId then g.metaAddr else x.nextMeta

/-- The active rings after `queue`. -/
noncomputable def eAr (st : MallocngState) (g : GroupDesc) : List (List Nat) :=
  st.activeRings.set g.sc (eR st g ++ [g.groupId])

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem eAr_len : (eAr st g).length = st.activeRings.length := List.length_set

end

/-- The ring clause of `StateInv` for one ring. -/
noncomputable def RingOk (X : MallocngState) (sc : Nat) (ring : List Nat) : Prop :=
  ring.Nodup ∧
  (∀ gid ∈ ring, ∃ g ∈ X.groups, g.groupId = gid ∧ g.sc = sc) ∧
  (∀ gid ∈ ring.drop 1, ∀ g ∈ X.groups, g.groupId = gid →
    g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
  (∀ (i : Nat) (hi : i < ring.length), ∀ g ∈ X.groups, g.groupId = ring[i]'hi →
    g.prevMeta = ringPrev (ring.map (fmeta X)) i ∧ g.nextMeta = ringNext (ring.map (fmeta X)) i)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E3
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the vacated state

The group of a `Vacated` state with no bit in a mask, not its ring's head, is off its ring;
`queue` appends it and `a_or` sets its slot's `freed_mask` bit. `VD.invQ`: the new state
`stQ` (on `st`'s groups: `stM` of `lk (eP W gW) (eN W gW) ∘ fF g.groupId fm`) meets `StateInv`,
`MExtraInv` and `NoEmptyTrimmed`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The group map of the queued state, on `st`'s groups. -/
noncomputable def fQ (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) (x : GroupDesc) : GroupDesc :=
  lk (eP X g) (eN X g) (fF g.groupId fm x)

/-- The queued state. -/
noncomputable abbrev stQ (st W : MallocngState) (g : GroupDesc) (fm : BitVec 32) : MallocngState :=
  stM st (fQ W g fm) (eAr W g)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E4
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, masks and active heads

`LW st a`: `a` is a byte of the `prev`, `next` or `freed_mask` word of a group's `meta`;
`ActW a`: `a` is a byte of an active-ring head word of `__malloc_context`. `mrepL`: when memory
changes only at such bytes, and holds there the new links, masks and heads, `MRep` passes to
`stM st f ar` for any `f` that changes only those three fields.
(After `CoreFree7.mrepF`, which does this for one `freed_mask` word.)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A byte of a group's `prev`, `next` or `freed_mask` word. -/
noncomputable def LW (st : MallocngState) (a : BitVec 64) : Prop :=
  ∃ x ∈ st.groups, ∃ y, (y < 16 ∨ (28 ≤ y ∧ y < 32)) ∧ a = x.metaAddr + BitVec.ofNat 64 y

/-- A byte of an active-ring head word. -/
noncomputable def ActW (a : BitVec 64) : Prop :=
  ∃ j < 384, a = mallocCtxAddr + BitVec.ofNat 64 (0x50 + j)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

/-- `x` with the ring links and `freed_mask` of `f x`. -/
noncomputable def LkOnly (f : GroupDesc → GroupDesc) (x : GroupDesc) : GroupDesc :=
  { x with prevMeta := (f x).prevMeta, nextMeta := (f x).nextMeta, freedMask := (f x).freedMask }

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E6
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the stores

`chN m M H T`: the four stores of `queue` into a non-empty ring with head `meta` `H` and tail
`meta` `T` (`g->next = H; g->prev = T; T->next = g; H->prev = g`); `chE m M a`: the three stores
into an empty ring (`g->prev = g->next = g; active[sc] = g`, the head word at `a`). The words each
store leaves, and the words they keep.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-- `queue` into a non-empty ring. -/
noncomputable def chN (m : Memory) (M H T : BitVec 64) : Memory :=
  (((m.write64 (M + 8#64) H).write64 (M + 0#64) T).write64 (T + 8#64) M).write64 (H + 0#64) M

/-- `queue` into an empty ring. -/
noncomputable def chE (m : Memory) (M a : BitVec 64) : Memory :=
  ((m.write64 (M + 0#64) M).write64 (M + 0#64 + 8#64) M).write64 a M

section
variable {X : MallocngState} {gM hG tG : GroupDesc}

/-- The link words are read-write. -/
noncomputable def LRw (X : MallocngState) (m : Memory) : Prop :=
  ∀ x ∈ X.groups, Q772.RwN m (x.metaAddr + 0#64) 8 ∧ Q772.RwN m (x.metaAddr + 8#64) 8 ∧
    Q772.RwN m (x.metaAddr + 28#64) 4

end

/-! ## The empty ring -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_Fin
/-!
# q812 `nontrivial_free` (Brief S): the induction and the case split

* `CN k env n`: the contract `ml2_nontrivialFreeOk_v2` restricted to groups with `48 − sc < n`;
* `HQN k`: the remaining freed-bit case (the group has no bit in a mask and is not its ring's
  head: `queue` links it in);
* `HFull k`: the group becomes all free (`okay_to_free`, then either the `a_or` tail with an empty
  group kept, or `free_group`, possibly nested through the recursive call, whose contract is given
  for the larger classes);
* `nf_body`: the case split; `cn_all`: strong induction on `48 − sc`;
* `nf_of`: the published statement's type from `HQN` and `HFull`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR)

/-- The precondition with `48 − sc < n`. -/
noncomputable def NPreLt (env : HeapEnv) (n : Nat) (p : MArgs) (s : State) : Prop :=
  NPre env p s ∧ ∀ g, p.st.groups[p.gPos]? = some g → 48 - g.sc < n

/-- The contract restricted to `48 − sc < n`. -/
noncomputable def CN (k : State → State) (env : HeapEnv) (n : Nat) : Prop :=
  Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
    (Arm64Ct.kernelProgram k) 0x100b320#64 (NPreLt env n) (fun p => p.sec)
    (fun p _ s₀ _ => nSecOut p s₀) (NPost env)

/-- The queue case. -/
noncomputable def HQN (k : State → State) : Prop :=
  ∀ (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc) (h3 : BitVec 8 × BitVec 16)
    (req off : Nat), NC env p s → VD p.st p.gPos p.idx g h3 req off →
    1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32 →
    g.freedMask ||| g.availMask = 0#32 → activeHeadMeta p.st g.sc ≠ g.metaAddr →
    TR k s s (QN env p s)

/-- The all-free case, with the contract for the larger classes. -/
noncomputable def HFull (k : State → State) : Prop :=
  ∀ (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc) (h3 : BitVec 8 × BitVec 16)
    (req off : Nat), NC env p s → VD p.st p.gPos p.idx g h3 req off →
    1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32 →
    CN k env (48 - g.sc) → TR k s s (QN env p s)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K4
/-!
# q812 `nontrivial_free` (Brief S): the all-free case reduced to `free_group`

`KeptK p g`: `okay_to_free(g)` returns 0 (with `freeable`, forced by `GroupWf`): class `7..38`
(`sc < 48` and `is_bouncing`'s range), its own mapping, at least the class stride, alone on its
active ring, `bounces[sc-7] ≥ 100`, and not (`9·cnt ≤ usage_by_class[sc]` and `cnt < 20`).

`HFree k`: the all-free case when `okay_to_free` returns 1 (`free_group`). `hfull_of`: `HFull`
from `HFree` and `caseK`. `nf_of_free`: the published statement's type from `HFree` alone.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)

/-- `okay_to_free(g) == 0`. -/
noncomputable def KeptK (p : MArgs) (g : GroupDesc) : Prop :=
  7 ≤ g.sc ∧ g.sc ≤ 38 ∧ 0 < g.mapPages ∧ sizeClassStride g.sc ≤ g.stride ∧
    g.nextMeta = g.metaAddr ∧ 99 < (p.st.bounces.getD (g.sc - 7) 0#8).toNat ∧
    ¬ (9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat ∧ g.lastIdx + 1 < 20)

/-- The all-free case when `okay_to_free` returns 1: `free_group`. -/
noncomputable def HFree (k : State → State) : Prop :=
  ∀ (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc) (h3 : BitVec 8 × BitVec 16)
    (req off : Nat), NC env p s → VD p.st p.gPos p.idx g h3 req off →
    1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32 →
    ¬ KeptK p g → CN k env (48 - g.sc) → TR k s s (QN env p s)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K5
/-!
# q812 `nontrivial_free` (Brief S): `okay_to_free` dispatch, entry to `0x100b404`

`dHead`: from the entry with `self + mask = all` to the join points of `okay_to_free`'s first tests:
`0x100b7c8` (`sc > 47`), `0x100b3d8` (`sc < 48` and `maplen = 0`, or a one-slot group whose
`maplen·4096 − 16` is below the class stride: free, `if (g->next)` next), and `0x100b404` (the
`g->next != g` test). `RB`: the registers every join point keeps (`x3` mask, `x19` meta, `x21..`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The registers kept at every join point of the dispatch. -/
noncomputable def RB (g : GroupDesc) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  v 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask) ∧ v 19#5 = g.metaAddr ∧
    ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → v j = r j

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K6
/-!
# q812 `nontrivial_free` (Brief S): `HFree` from the five `free_group` join points

`JA`–`JE`: the all-free case at each join point of `okay_to_free`'s dispatch (states at
`0x100b3d8`, `0x100b3dc`, `0x100b4b4`, `0x100b434`, `0x100b7c8` with the registers of `dHead`/`dTail`).
`hfree_of`: `HFree k` from them, so with `nf_of_free` the published statement follows from `JA`–`JE`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)
open Q812L2

/-- The common hypotheses of the join points. -/
noncomputable def JPre (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc)
    (h3 : BitVec 8 × BitVec 16) (req off : Nat) : Prop :=
  NC env p s ∧ VD p.st p.gPos p.idx g h3 req off ∧
    1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32 ∧
    ¬ KeptK p g ∧ CN k env (48 - g.sc)

/-- `0x100b3d8` (`if (g->next)`): no own mapping, or a one-slot group below the class stride. -/
noncomputable def JA (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 →
    (g.mapPages = 0 ∨ (g.lastIdx = 0 ∧ g.mapPages * 4096 - 16 < sizeClassStride g.sc)) →
    ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b3d8#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta ∧
      v 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ v 8#5 = BitVec.ofNat 64 g.sc) →
      TR k s T (QN env p s)

/-- `0x100b3dc` (`free_group`, the group not on a ring): own mapping, `g->next == 0`. -/
noncomputable def JB (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = 0#64 → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b3dc#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 4#5 = 0#64 ∧
      w 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ w 8#5 = BitVec.ofNat 64 g.sc) →
      TR k s T (QN env p s)

/-- `0x100b4b4` (dequeue with `g->next ∉ {0, g}`). -/
noncomputable def JC (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b4b4#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 0#5 = activeHeadMeta p.st g.sc ∧ w 1#5 = 0x1011218#64 ∧
      w 4#5 = g.nextMeta ∧ w 8#5 = BitVec.ofNat 64 g.sc ∧ w 20#5 = 0x1011000#64) → TR k s T (QN env p s)

/-- `0x100b434` (`g` alone on its ring and freed: `ctx.active[sc] = 0`). -/
noncomputable def JD (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = g.metaAddr → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b434#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 8#5 = BitVec.ofNat 64 g.sc ∧ w 20#5 = 0x1011000#64) →
      TR k s T (QN env p s)

/-- `0x100b7c8` (`sc > 47`: an individually mapped group). -/
noncomputable def JE (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → 47 < g.sc →
    ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b7c8#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta) →
      TR k s T (QN env p s)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K7
/-!
# q812 `nontrivial_free` (Brief S): `free_group` with its own mapping, `0x100b4f4`–`0x100b538`

`seqRun`: `maplen != 0` (the `b.eq` to the nested case at `0x100b4fc` not taken), `step_seq` without
the wrap (`seq != 255`: `seq += 1`), `record_seq(sc)` (`unmap_seq[sc-7] = seq` when `sc - 7 < 32`),
on any memory with the flags word, the `seq` byte and the record byte; the memory after it is
`mSeq m q sc`. `stRF`: a step writing a register and the flags.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The context after `step_seq` (no wrap) and `record_seq(sc)`. -/
noncomputable def mSeq (m : Memory) (q : BitVec 8) (sc : Nat) : Memory :=
  if 7 ≤ sc ∧ sc ≤ 38 then
    (m.writeSized .B8 (mallocCtxAddr + 0x390#64) (BitVec.ofNat 64 (q.toNat + 1))).writeSized .B8
      (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) (BitVec.ofNat 64 (q.toNat + 1))
  else m.writeSized .B8 (mallocCtxAddr + 0x390#64) (BitVec.ofNat 64 (q.toNat + 1))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K8
/-!
# q812 `nontrivial_free` (Brief S): `free_group` with its own mapping, `0x100b538`–`0x100b7b0`

`metaRun`: the mapinfo (`x0 = g->mem`, `x1 = maplen·4096`) and `free_meta(g)`: the meta zeroed
(`mZ`, then `+0x20`), then `queue(&ctx.free_meta_head, m)`: an empty free ring (`m->prev = m->next = m`,
head `= m`) or a non-empty one (head `H`, its `prev` `P`: `m->next = H`, `m->prev = P`, `P->next = m`,
`H->prev = m`). The memory at the epilogue is `fqM m M H P H'`, generic in the memory before.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The meta zeroed by the two `stp xzr, xzr`. -/
noncomputable def mZ (m : Memory) (M : BitVec 64) : Memory :=
  (((m.write64 M 0#64).write64 (M + 8#64) 0#64).write64 (M + 0x10#64) 0#64).write64
    (M + 0x10#64 + 8#64) 0#64

/-- The meta zeroed (all 40 bytes). -/
noncomputable def mZ' (m : Memory) (M : BitVec 64) : Memory := (mZ m M).write64 (M + 0x20#64) 0#64

/-- `queue` on an empty free ring. -/
noncomputable def mQE (m : Memory) (M : BitVec 64) : Memory :=
  (((mZ' m M).write64 M M).write64 (M + 8#64) M).write64 (mallocCtxAddr + 0x10#64) M

noncomputable def mQ4 (m : Memory) (M H : BitVec 64) : Memory := (mZ' m M).write64 (M + 8#64) H

noncomputable def mQ6 (m : Memory) (M H P : BitVec 64) : Memory :=
  ((mQ4 m M H).write64 M P).write64 (P + 8#64) M

/-- `queue` on a non-empty free ring. -/
noncomputable def mQN (m : Memory) (M H P H' : BitVec 64) : Memory := (mQ6 m M H P).write64 H' M

/-- The memory after `free_meta`. -/
noncomputable def fqM (m : Memory) (M H P H' : BitVec 64) : Memory :=
  if H = 0#64 then mQE m M else mQN m M H P H'

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K10
/-!
# q812 `nontrivial_free` (Brief S): `free_group`'s usage update, `0x100b3dc`–`0x100b4f4`

`usageRun`: `ctx.usage_by_class[sc] -= last_idx + 1` (`nop; adr x20, ctx; ...; str; b`), from the
join point `0x100b3dc` with `x8 = sc`, `w6 = last_idx`, to the mapping test at `0x100b4f4`, generic
in the memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The usage word of class `sc`. -/
noncomputable abbrev usageA (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K11
/-!
# q812 `nontrivial_free` (Brief S): `step_seq` with the wrap, and `record_seq`

`recRun`: `record_seq(sc)` from `0x100b51c` (`unmap_seq[sc-7] = seq` for `7 ≤ sc ≤ 38`), generic in
the memory and the `seq` byte. `wrapLoop`: the loop `0x100b608`–`0x100b610` zeroing `unmap_seq`
(the copy of `Q812CI.seqLoop` at this address). `seqWrap`: `0x100b4f4`–`0x100b538` for a group with
its own mapping and `seq = 255`: `unmap_seq` zeroed, `seq = 1`, then `record_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2
open Q812CI (zz )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `record_seq(sc)` with `seq = Y`. -/
noncomputable def mRec (m : Memory) (sc : Nat) (Y : BitVec 8) : Memory :=
  if 7 ≤ sc ∧ sc ≤ 38 then
    m.writeSized .B8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) (BitVec.setWidth 64 Y)
  else m

/-- The context after the wrapping `step_seq` (`unmap_seq` zeroed, `seq = 1`) and `record_seq(sc)`. -/
noncomputable def mWrap (m : Memory) (sc : Nat) : Memory :=
  mRec ((zz m (mallocCtxAddr + 0x350#64) 32).writeSized .B8 (mallocCtxAddr + 0x390#64) 1#64) sc 1#8

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K12
/-!
# q812 `nontrivial_free` (Brief S): `free_group`'s common tail, `0x100b4f4` to `QN`

`tailFree`: from the mapping test at `0x100b4f4` for a group with its own mapping: `step_seq`
(`seqRun` for `seq ≠ 255`, `seqWrap` for `seq = 255`), `record_seq`, the mapinfo and `free_meta`
(`metaRun`), the epilogue and the return (`freeEpi`). The hypotheses are the reads and writable
words on the memory before each stage (`m`, `mSq m q sc` after `step_seq`/`record_seq`) and the
post clauses on the final memory `fqM (mSq m q sc) M H P H'`. Every join point of `free_group`
except the nested case reaches `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd)
open Q812L2

/-- The context after `step_seq` and `record_seq(sc)`. -/
noncomputable def mSq (m : Memory) (q : BitVec 8) (sc : Nat) : Memory :=
  if q = 255#8 then mWrap m sc else mSeq m q sc

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K13
/-!
# q812 `nontrivial_free` (Brief S): `JE` and `JB` from the tail's obligations

`TailH`: the hypotheses of `tailFree` on the memory `m` at `0x100b4f4` (reads and writable words
before each stage, the frame at the return, the written set, the low-equivalence of the final
memories, and the post clauses of the final state). `JE_of`: `JE k` (`sc > 47`, `cbnz next` not
taken, `b 0x100b4f4`) from `TailH` on the frame memory. `JB_of`: `JB k` (`usage_by_class[sc]`
decremented, then `0x100b4f4`) from `TailH` on the frame memory with the usage word written.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd)
open Q812L2

/-- The obligations of `tailFree` for the memory `m` at `0x100b4f4`. -/
structure TailH (env : HeapEnv) (p : MArgs) (s : Bool → State) (m : Bool → Memory) (g : GroupDesc)
    (M : BitVec 64) (q : BitVec 8) (H P H' : BitVec 64) (w : MOut) (A : Bool → BitVec 64 → Prop) :
    Prop where
  h32 : 0x20 ≤ (s false).sp.toNat
  hli : g.lastIdx < 32
  hsc : g.sc < 64
  hfr : g.freeable = true
  hmp : 0 < g.mapPages
  hmp40 : g.mapPages < 2 ^ 40
  hF : ∀ b, (m b).read64 (M + 32#64) = Q812C.zF g ∧ (m b).canRead (M + 32#64) 8 = true
  hq : ∀ b, BytesAt (m b) (mallocCtxAddr + 0x390#64) [q]
  hus : q = 255#8 → ∀ b j, j < 32 → IsRw (m b) (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j)
  hrec : 7 ≤ g.sc → g.sc ≤ 38 → ∀ b,
    Q772.RwN (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1
  hF2 : ∀ b, (mSq (m b) q g.sc).read64 (M + 0x20#64) = Q812C.zF g ∧
    (mSq (m b) q g.sc).canRead (M + 0x20#64) 8 = true
  hG : ∀ b, (mSq (m b) q g.sc).read64 (M + 0x10#64) = g.groupAddr ∧
    (mSq (m b) q g.sc).canRead (M + 0x10#64) 8 = true
  r0 : ∀ b, Q772.RwN (mSq (m b) q g.sc) M 8
  r8 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 8#64) 8
  r16 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x10#64) 8
  r24 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x10#64 + 8#64) 8
  r32 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x20#64) 8
  hH : ∀ b, (mZ (mSq (m b) q g.sc) M).read64 (mallocCtxAddr + 0x10#64) = H ∧
    (mZ (mSq (m b) q g.sc) M).canRead (mallocCtxAddr + 0x10#64) 8 = true
  rH : H = 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) (mallocCtxAddr + 0x10#64) 8
  hP : H ≠ 0#64 → ∀ b, (mQ4 (mSq (m b) q g.sc) M H).read64 H = P ∧
    (mQ4 (mSq (m b) q g.sc) M H).canRead H 8 = true
  rP : H ≠ 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) (P + 8#64) 8
  hH' : H ≠ 0#64 → ∀ b, (mQ6 (mSq (m b) q g.sc) M H P).read64 (M + 8#64) = H' ∧
    (mQ6 (mSq (m b) q g.sc) M H P).canRead (M + 8#64) 8 = true
  rH' : H ≠ 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) H' 8
  hfr' : ∀ b o, o + 8 ≤ 0x20 → Q772.RwN (fqM (mSq (m b) q g.sc) M H P H')
    ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8
  hf0 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64) =
    (s b).regs.read 29
  hf8 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) =
    (s b).regs.read 30
  hf16 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64
    ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19
  hf24 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64
    ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20
  hW : ∀ b, Q772.Wrote (A b) (s b).mem (fqM (mSq (m b) q g.sc) M H P H')
  hA : ∀ b a, A b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
    ¬ FrozenStatic a ∧ ¬ InGot a
  hML : ∀ a, ¬ (nSecOut p (s false)).mem a →
    (fqM (mSq (m false) q g.sc) M H P H').read8 a = (fqM (mSq (m true) q g.sc) M H P H').read8 a
  hrs : w.rs = p.rs
  hPost : ∀ b (u : State), u.mem = fqM (mSq (m b) q g.sc) M H P H' → u.os = (s b).os →
    u.tpidrEl0 = (s b).tpidrEl0 →
    StateInv w.st ∧ AvailNotLazy u w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
    MBody env p.L w.st p.rs p.fl u ∧
    FreedMap env p.L p.st w.st p.rs g.groupAddr (Q812C.zF g &&& 0xfffffffffffff000#64)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K15
/-!
# q812 `nontrivial_free` (Brief S): `JD` (a group alone on its ring), `0x100b434`–`0x100b4f4`

`jdRun`: `ctx.active[sc]` (= `m`) loaded and cleared, `m->prev = m->next = 0`, the head test
(`m` was the head), the new head `0` (`cbz`), then `scRun` to `0x100b4f4`. `JDH`, `JD_of`: `JD k`
from the reads on the frame memory and `TailH` on the memory at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `ctx.active[sc]`. -/
noncomputable abbrev activeA (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)

/-- The memory after `active[sc] = 0` and `m->prev = m->next = 0`. -/
noncomputable def mJD (m : Memory) (M : BitVec 64) (sc : Nat) : Memory :=
  ((m.write64 (activeA sc) 0#64).write64 M 0#64).write64 (M + 8#64) 0#64


/-- The reads `jdRun` needs on the memory `m` at `0x100b434`. -/
structure JDH (m : Bool → Memory) (g : GroupDesc) (M U : BitVec 64) : Prop where
  hA : ∀ b, (m b).read64 (activeA g.sc) = M ∧ (m b).canRead (activeA g.sc) 8 = true
  rA : ∀ b, Q772.RwN (m b) (activeA g.sc) 8
  r0 : ∀ b, Q772.RwN (m b) M 8
  r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8
  hA2 : ∀ b, (mJD (m b) M g.sc).read64 (activeA g.sc) = 0#64 ∧
    (mJD (m b) M g.sc).canRead (activeA g.sc) 8 = true
  hF16 : ∀ b, (mJD (m b) M g.sc).read16 (M + 0x20#64) = Q812C.zF16 g ∧
    (mJD (m b) M g.sc).canRead (M + 0x20#64) 2 = true
  hF8 : ∀ b, (mJD (m b) M g.sc).read8 (M + 0x20#64) = Q812C.zF8 g ∧
    (mJD (m b) M g.sc).canRead (M + 0x20#64) 1 = true
  hU : ∀ b, (mJD (m b) M g.sc).read64 (usageA g.sc) = U ∧
    (mJD (m b) M g.sc).canRead (usageA g.sc) 8 = true
  rU : ∀ b, Q772.RwN (mJD (m b) M g.sc) (usageA g.sc) 8

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K16
/-!
# q812 `nontrivial_free` (Brief S): `activate_group`'s exclusive loop, `0x100b5cc`–`0x100b5dc`

`ldaxr w0, [x2]; cmp w3, w0; b.ne (not taken: nothing else writes); stlxr w0, w1, [x2];
cbnz w0, 0x100b5cc`, until the store succeeds (`actIter`, `actLoop`, after `aorIter`/`aorLoop`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR upd fsub32)
open Q812L2

noncomputable def xSa (u : State) (A : BitVec 64) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 0#5 0#64, pc := u.pc + 4#64, mem := Mem.writeSized u.mem MemWidth.W32 A (u.regs.read 1#5) }

noncomputable def xFa (u : State) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 0#5 1#64, pc := u.pc + 4#64 }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K17
/-!
# q812 `nontrivial_free` (Brief S): `activate_group(new head)`, `0x100b584`–`0x100b4e4`

`actRun`: the new head `N = ctx.active[sc] ≠ 0` loaded, its `avail_mask` (0: the `cbnz` to the trap
is not taken), `act = (2 << N->mem->active_idx) - 1`, `freed_mask &= ~act` by the exclusive loop,
`avail_mask = act & freed`, back to `0x100b4e4`. `mAct m N FR ai`: the memory after.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The activation's mask `(2 << ai) - 1`. -/
noncomputable abbrev actM (ai : Nat) : BitVec 32 := (2#32 <<< ai) - 1#32

/-- The memory after `activate_group(N)`: `freed_mask &= ~act`, `avail_mask = act & freed`. -/
noncomputable def mAct (m : Memory) (N : BitVec 64) (FR : BitVec 32) (ai : Nat) : Memory :=
  (m.write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai))).write32 (N + 0x18#64) (actM ai &&& FR)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K18
/-!
# q812 `nontrivial_free` (Brief S): `JC` (dequeue from a ring with other groups), `0x100b4b4`–`0x100b4f4`

`jcRun`: `m->prev->next = m->next; m->next->prev = m->prev`; if `ctx.active[sc] == m` then
`ctx.active[sc] = m->next`; `m->prev = m->next = 0`; if `m` was the head at entry,
`activate_group(new head)` (`actRun'`); then `scRun` to `0x100b4f4`. `mDq`, `mJC`: the memories.
`JCH`, `JC_of`: `JC k` from the reads on the frame memory and `TailH` at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The unlink: `prev->next = next`, `next->prev = prev`. -/
noncomputable def mD1 (m : Memory) (Pv N : BitVec 64) : Memory := (m.write64 (Pv + 8#64) N).write64 N Pv

/-- After the unlink, the head update (when `m` heads its ring) and `m->prev = m->next = 0`. -/
noncomputable def mDq (m : Memory) (M Pv N AH : BitVec 64) (sc : Nat) : Memory :=
  (((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
    (M + 8#64) 0#64)

/-- The memory at `0x100b4e4`. -/
noncomputable def mJC (m : Memory) (M Pv N AH : BitVec 64) (sc : Nat) (FR : BitVec 32) (ai : Nat) : Memory :=
  if M = AH then mAct (mDq m M Pv N AH sc) N FR ai else mDq m M Pv N AH sc


/-- The reads `jcRun` needs on the memory `m` at `0x100b4b4`. -/
structure JCH (m : Bool → Memory) (g : GroupDesc) (M AH Pv N GN U : BitVec 64) (FR : BitVec 32)
    (AI : BitVec 8) : Prop where
  hPv0 : ∀ b, (m b).read64 M = Pv ∧ (m b).canRead M 8 = true
  rPv8 : ∀ b, Q772.RwN (m b) (Pv + 8#64) 8
  hPv1 : ∀ b, ((m b).write64 (Pv + 8#64) N).read64 M = Pv ∧
    ((m b).write64 (Pv + 8#64) N).canRead M 8 = true
  rN : ∀ b, Q772.RwN (m b) N 8
  hAH2 : ∀ b, (mD1 (m b) Pv N).read64 (activeA g.sc) = AH ∧
    (mD1 (m b) Pv N).canRead (activeA g.sc) 8 = true
  hN2 : M = AH → ∀ b, (mD1 (m b) Pv N).read64 (M + 8#64) = N ∧
    (mD1 (m b) Pv N).canRead (M + 8#64) 8 = true
  rA : ∀ b, Q772.RwN (m b) (activeA g.sc) 8
  r0 : ∀ b, Q772.RwN (m b) M 8
  r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8
  hA4 : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (activeA g.sc) = N ∧
    (mDq (m b) M Pv N AH g.sc).canRead (activeA g.sc) 8 = true
  hAv : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x18#64) = 0#32 ∧
    (mDq (m b) M Pv N AH g.sc).canRead (N + 0x18#64) 4 = true
  hG : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (N + 0x10#64) = GN ∧
    (mDq (m b) M Pv N AH g.sc).canRead (N + 0x10#64) 8 = true
  hI : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read8 (GN + 8#64) = AI ∧
    (mDq (m b) M Pv N AH g.sc).canRead (GN + 8#64) 1 = true
  hF : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x1c#64) = FR ∧
    (mDq (m b) M Pv N AH g.sc).canRead (N + 0x1c#64) 4 = true
  hal : (N + 0x1c#64) &&& 3#64 = 0#64
  rF : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x1c#64) 4
  rV : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x18#64) 4
  hF16 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read16 (M + 0x20#64) = Q812C.zF16 g ∧
    (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 2 = true
  hF8 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read8 (M + 0x20#64) = Q812C.zF8 g ∧
    (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 1 = true
  hU : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read64 (usageA g.sc) = U ∧
    (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (usageA g.sc) 8 = true
  rU : ∀ b, Q772.RwN (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)) (usageA g.sc) 8

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K19
/-!
# q812 `nontrivial_free` (Brief S): `JA` (the `if (g->next)` join) for groups with their own mapping

`jd440`: `jdRun` from `0x100b440` (`x0` = the loaded head `= m`). `jaRing`: `0x100b49c`–`0x100b4b0`
(`active[sc]` loaded, `m == m->next`: to `0x100b440`; else to the dequeue at `0x100b4b4`).
`JAz k`: `JA` for `maplen = 0` (the nested case, not done here). `JA_of`: `JA k` from `JAz k` and,
for `0 < maplen`, the obligations of the three paths (`next = 0`: as `JB`; `next = m`: `JDH`;
otherwise `JCH` and the head read), each with `TailH` at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `JA` for a group without its own mapping (`maplen = 0`): the nested case. -/
noncomputable def JAz (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
    ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b3d8#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta ∧
      v 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ v 8#5 = BitVec.ofNat 64 g.sc) →
      TR k s T (QN env p s)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K20
/-!
# q812 `nontrivial_free` (Brief S): the published statement from the remaining obligations

`OB`, `OC`, `OD`, `OE`: the memory/model obligations of `free_group` for a group with its own
mapping, at the join points `0x100b3dc`/`0x100b3d8` (`next = 0`), `0x100b4b4`/`0x100b49c`
(`next ∉ {0, m}`), `0x100b434`/`0x100b440` (`next = m`), `0x100b7c8` (`sc > 47`): the reads
`JCH`/`JDH` on the frame memory and `TailH` on the memory at `0x100b4f4`. `JAz`: the nested case.
`nf_of_obl`: the published statement's type from them.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)
open Q812L2

/-- `next = 0`, own mapping. -/
noncomputable def OB (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = 0#64 →
    ∃ q H P H' w A, TailH env p s (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) g
      g.metaAddr q H P H' w A

/-- `next ∉ {0, m}`, own mapping. -/
noncomputable def OC (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
    ∃ Pv GN U FR AI q H P H' w A,
      (∀ b, (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read64 (activeA g.sc) =
        activeHeadMeta p.st g.sc ∧
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).canRead (activeA g.sc) 8 = true) ∧
      JCH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
        (activeHeadMeta p.st g.sc) Pv g.nextMeta GN U FR AI ∧
      TailH env p s (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr Pv
        g.nextMeta (activeHeadMeta p.st g.sc) g.sc FR (AI.toNat % 32)).write64
        (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A

/-- `next = m`, own mapping. -/
noncomputable def OD (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = g.metaAddr →
    ∃ U q H P H' w A, JDH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr U ∧
      TailH env p s (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
        (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A

/-- `sc > 47`. -/
noncomputable def OE (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → 47 < g.sc →
    ∃ q H P H' w A, TailH env p s (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g
      g.metaAddr q H P H' w A

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R1
/-!
# q812 `nontrivial_free` (Brief S): the model of `free_group` for a group on no ring

`stE X i M`: `X` with group `i` erased and its meta `M` pushed on the free-meta ring (what
`free_group` does to the model for a group that is on no active ring: `next = 0` or `sc > 47`).
`siE`: `StateInv` of `stE` when group `i` has meta `M`, no parent slot, no nested children and is
on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- Group `i` erased, `M` pushed on the free-meta ring. -/
noncomputable def stE (X : MallocngState) (i : Nat) (M : BitVec 64) : MallocngState :=
  { X with groups := X.groups.eraseIdx i, freeMetaRing := X.freeMetaRing ++ [M] }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R2
/-!
# q812 `nontrivial_free` (Brief S): the post state of `free_group` for a group on no ring

* `all_bits`: `self + mask = all` gives every other slot's bit in `mask`;
* `VD.nsW`: so the emptied group has no `nestedGroup` slot;
* `si_fields`: `StateInv` survives changing `usageByClass`, `seq`, `unmapSeq` (lengths kept);
* `postE`: the vacated state with the group erased, its meta pushed on the free-meta ring,
  `nextAllocId` back to the vacated state's, and new usage/seq/unmap_seq;
* `VD.siPost`, `VD.mxPost`, `VD.netPost`: its `StateInv`, `MExtraInv`, `NoEmptyTrimmed` for a
  group with its own mapping that is on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The model after `free_group` for a group on no ring. -/
noncomputable def postE (st : MallocngState) (gPos idx req off : Nat) (M : BitVec 64) (u : List (BitVec 64))
    (q : BitVec 8) (us : List (BitVec 8)) : MallocngState :=
  { stE (withUserSlot st gPos idx req off) gPos M with
    nextAllocId := st.nextAllocId, usageByClass := u, seq := q, unmapSeq := us }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R6
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the post state for a group on no ring

The bytes `free_group` writes for a group on no ring (`EW`): the group's 40-byte `meta`, the
`prev`/`next` words of the free `meta`s, and the context words `free_meta_head` (0x10),
`usage_by_class` and `unmap_seq` (0x1d0–0x370) and `seq` (0x390). `mrepE`: `MRep` of `postE` in a
memory that differs from the entry memory only there, given the new context words and the new
free ring's links.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A `meta` slot address of some `meta_area` page. -/
noncomputable def MS (m : BitVec 64) : Prop :=
  ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
    m = B + BitVec.ofNat 64 (24 + 40 * k)

/-- The context bytes written. -/
noncomputable def CW (a : BitVec 64) : Prop :=
  ∃ j, ((0x10 ≤ j ∧ j < 0x18) ∨ (0x1d0 ≤ j ∧ j < 0x370) ∨ j = 0x390) ∧
    a = mallocCtxAddr + BitVec.ofNat 64 j

/-- The heap bytes written: the group's `meta`, the free `meta`s' links. -/
noncomputable def HW (X : MallocngState) (M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ y < 40, a = M + BitVec.ofNat 64 y) ∨
    (∃ f ∈ X.freeMetaRing, ∃ y < 16, a = f + BitVec.ofNat 64 y)

noncomputable def EW (X : MallocngState) (M : BitVec 64) (a : BitVec 64) : Prop := HW X M a ∨ CW a

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R8
/-!
# q812 `nontrivial_free` (Brief S): the store chain of `free_group` for a group on no ring

`gE m0 sc V q M H P H'`: the memory after `usage_by_class[sc] = V`, `step_seq`/`record_seq`
(`mSq`) and `free_meta` (`fqM`) from `m0`. `gE_wrote`: it writes only `EW` bytes (given those are
read-write in `m0`, and `P`, `H'` free `meta`s when the free ring is non-empty); `gE_congr`: it
maps memories agreeing at a byte to memories agreeing there.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz )

/-- `usage`, `seq`, `free_meta` stores. -/
noncomputable def gE (m0 : Memory) (sc : Nat) (V : BitVec 64) (q : BitVec 8) (M H P H' : BitVec 64) : Memory :=
  fqM (mSq (m0.write64 (usageA sc) V) q sc) M H P H'

section
variable {X : MallocngState} {M : BitVec 64}

/-- What `gE` needs read-write in `m0`. -/
structure ERw (X : MallocngState) (M : BitVec 64) (m0 : Memory) (sc : Nat) : Prop where
  rU : sc < 48
  rC : ∀ j, ((0x10 ≤ j ∧ j < 0x18) ∨ (0x1d0 ≤ j ∧ j < 0x370) ∨ j = 0x390) →
    IsRw m0 (mallocCtxAddr + BitVec.ofNat 64 j)
  rM : ∀ y, y < 40 → IsRw m0 (M + BitVec.ofNat 64 y)
  rF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m0 (f + BitVec.ofNat 64 y)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R9
/-!
# q812 `nontrivial_free` (Brief S): the context words after `free_group`'s stores

`seqN`, `usN`, `usL`: the new `seq` byte and `unmap_seq` bytes. `mSq_wroteS`: `mSq` writes only
`unmap_seq`/`seq` bytes (`SQ`); `fqM_wroteH`: `fqM` writes only the `meta`, the free `meta`s'
links and `free_meta_head` (`HQ`). `mSq_seq`, `mSq_us`: the bytes `mSq` leaves. `gE_usage`,
`gE_seq`, `gE_us`, `gE_head`: the context words of `gE m0 …`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz )

/-- The new `seq`. -/
noncomputable def seqN (q : BitVec 8) : BitVec 8 :=
  if q = 255#8 then 1#8 else (BitVec.ofNat 64 (q.toNat + 1)).setWidth 8

/-- The new `unmap_seq[i]`. -/
noncomputable def usN (us : List (BitVec 8)) (q : BitVec 8) (sc i : Nat) : BitVec 8 :=
  if 7 ≤ sc ∧ sc ≤ 38 ∧ i = sc - 7 then seqN q else if q = 255#8 then 0#8 else us.getD i 0#8

noncomputable def usL (us : List (BitVec 8)) (q : BitVec 8) (sc : Nat) : List (BitVec 8) :=
  (List.range 32).map (usN us q sc)

/-- `unmap_seq` and `seq` bytes. -/
noncomputable def SQ (a : BitVec 64) : Prop :=
  ∃ j, ((0x350 ≤ j ∧ j < 0x370) ∨ j = 0x390) ∧ a = mallocCtxAddr + BitVec.ofNat 64 j

/-- The `meta`, the free `meta`s' links, `free_meta_head`. -/
noncomputable def HQ (X : MallocngState) (M : BitVec 64) (a : BitVec 64) : Prop :=
  HW X M a ∨ ∃ j, (0x10 ≤ j ∧ j < 0x18) ∧ a = mallocCtxAddr + BitVec.ofNat 64 j

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R11
/-!
# q812 `nontrivial_free` (Brief S): the context words of `gE m0 …`

`gE_usage`, `gE_seq`, `gE_us`, `gE_head`: `usage_by_class` with entry `sc` replaced by `V`, the
`seq` byte `seqN q`, the `unmap_seq` bytes `usN`, and `free_meta_head` = the head of the free ring
with `M` appended, from the entry words and read-write facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The bytes of `usage_by_class[sc]`. -/
noncomputable def US (sc : Nat) (a : BitVec 64) : Prop := ∃ i < 8, a = usageA sc + BitVec.ofNat 64 i

/-- What `gE`'s value lemmas need at entry. -/
structure EV (X : MallocngState) (M : BitVec 64) (m0 : Memory) (sc : Nat) (H P H' : BitVec 64) : Prop where
  hsc : sc < 48
  rC : ∀ j, ((0x10 ≤ j ∧ j < 0x18) ∨ (0x1d0 ≤ j ∧ j < 0x370) ∨ j = 0x390) →
    IsRw m0 (mallocCtxAddr + BitVec.ofNat 64 j)
  rM : ∀ y, y < 40 → IsRw m0 (M + BitVec.ofNat 64 y)
  rF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m0 (f + BitVec.ofNat 64 y)
  hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing
  hHW : ∀ a, HW X M a → ¬ InImage a

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R13
/-!
# q812 `nontrivial_free` (Brief S): word preservation lemmas for the free ring

`slot_word_ne`: words of distinct `meta` slots (or disjoint offsets of one slot) are apart.
`keepW`: a `meta` word survives a store to another `meta` word. `keepI`: a heap word survives
stores to image bytes. `keepZ`: a `meta` word of another slot survives `mZ'`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The bytes of the `meta` at `M`. -/
noncomputable def MB (M : BitVec 64) (a : BitVec 64) : Prop := ∃ y < 40, a = M + BitVec.ofNat 64 y

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R14
/-!
# q812 `nontrivial_free` (Brief S): the free ring after `free_meta`

`fqM_free`: after `fqM m M H P H'` on a memory `m` holding the free ring `F` (with `H` its head,
`P` its tail, `H' = H`), every `meta` of `F ++ [M]` has the links of the ring with `M` appended.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- What `fqM_free` needs: the free ring `F`, the new `meta` `M`, read-write words. -/
structure FQ (F : List (BitVec 64)) (M : BitVec 64) (m : Memory) (H P H' : BitVec 64) : Prop where
  fms : ∀ f ∈ F, MS f
  mms : MS M
  mF : M ∉ F
  nd : F.Nodup
  nz : ∀ f ∈ F, f ≠ 0#64
  hold : ∀ i (h : i < F.length), FreeMetaRep m F i (F[i]'h)
  hH : H = F.headD 0#64
  hP : F ≠ [] → P = ringPrev F 0
  hH' : H' = H
  rM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)
  rF : ∀ f ∈ F, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R23
/-!
# q812 `nontrivial_free` (Brief S): the store chain without the usage store (`sc > 47`)

`EV0`: the entry facts on the memory `m1` the chain `fqM (mSq m1 q sc) …` starts from. The written
set, the ctx words (usage unchanged, seq, unmap_seq, head) and the free ring after the chain.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

structure EV0 (X : MallocngState) (M : BitVec 64) (m1 : Memory) (H P H' : BitVec 64) : Prop where
  rC : ∀ j, ((0x10 ≤ j ∧ j < 0x18) ∨ (0x1d0 ≤ j ∧ j < 0x370) ∨ j = 0x390) →
    IsRw m1 (mallocCtxAddr + BitVec.ofNat 64 j)
  rM : ∀ y, y < 40 → IsRw m1 (M + BitVec.ofNat 64 y)
  rF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m1 (f + BitVec.ofNat 64 y)
  hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing
  hHW : ∀ a, HW X M a → ¬ InImage a

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R27
/-!
# q812 `nontrivial_free` (Brief S): the model for `next = m` (the group alone on its ring)

`ring_one`: a group whose `next` is its own meta is alone on its ring. `stD X i M sc`: `stE` with
ring `sc` emptied. `siD`: its `StateInv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- `stE` with ring `sc` emptied. -/
noncomputable def stD (X : MallocngState) (i : Nat) (M : BitVec 64) (sc : Nat) : MallocngState :=
  { stE X i M with activeRings := X.activeRings.set sc [] }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R28
/-!
# q812 `nontrivial_free` (Brief S): the post state for `next = m`

`postD`: `postE` with ring `sc` emptied. `VD.siPostD`: its StateInv. `VD.mrepD`: its MRep from the
written set `EW ∨ ActW` and the new context words (active heads given).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The model after `free_group` for a group alone on ring `sc`. -/
noncomputable def postD (st : MallocngState) (gPos idx req off : Nat) (M : BitVec 64) (u : List (BitVec 64))
    (q : BitVec 8) (us : List (BitVec 8)) (sc : Nat) : MallocngState :=
  { stD (withUserSlot st gPos idx req off) gPos M sc with
    nextAllocId := st.nextAllocId, usageByClass := u, seq := q, unmapSeq := us }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R30
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields on any base memory; the `mJD` stores

`tR1G`, `tR2G`: the read fields of TailH for `(m0.write64 usage Vv)` and its `mSq`, from `EV` at
`m0` and the words at `m0`. `JW`, `mJD_wrote`: `mJD` writes `active[sc]` and the first 16 bytes of
the meta.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## `mJD` -/

/-- The bytes `mJD` writes: `active[sc]` and the meta's first 16 bytes. -/
noncomputable def JW (sc : Nat) (M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ j < 8, a = activeA sc + BitVec.ofNat 64 j) ∨ (∃ y < 16, a = M + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R36
/-!
# q812 `nontrivial_free` (Brief S): the survivors after an unlink from a ring with other groups

`fixC Pv N hd x`: the group with meta `N` gets `prev := Pv`, the one with meta `Pv` gets
`next := N`, and (when the freed group headed its ring, `hd`) the group with meta `N` is
activated (`avail := act &&& freed`, `freed &&&= ~act`). `act_*`: the activation's mask facts.
`wf_upd`: `GroupWf` of a group with new links and masks, given the mask facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The survivor update for `next ∉ {0, m}`. -/
noncomputable def fixC (Pv N : BitVec 64) (hd : Bool) (x : GroupDesc) : GroupDesc :=
  { x with prevMeta := if x.metaAddr = N then Pv else x.prevMeta, nextMeta := if x.metaAddr = Pv then N else x.nextMeta, availMask := if hd = true ∧ x.metaAddr = N then actM x.activeIdx &&& x.freedMask else x.availMask, freedMask := if hd = true ∧ x.metaAddr = N then x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) else x.freedMask }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R37
/-!
# q812 `nontrivial_free` (Brief S): the model for `next ∉ {0, m}`

`CI X i y ri`: group `y` (position `i`) is entry `ri` of its ring, which has another member.
`stC X i M y ri`: `y` erased, the survivors relinked/activated by `fixC`, `y` erased from its
ring, `M` pushed on the free-meta ring. Basic facts: membership, ids, metas, `fmeta`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The ring of `y`. -/
noncomputable abbrev cR (X : MallocngState) (y : GroupDesc) : List Nat := X.activeRings.getD y.sc []
/-- Its metas. -/
noncomputable abbrev cA (X : MallocngState) (y : GroupDesc) : List (BitVec 64) := (cR X y).map (fmeta X)
noncomputable abbrev cPv (X : MallocngState) (y : GroupDesc) (ri : Nat) : BitVec 64 := ringPrev (cA X y) ri
noncomputable abbrev cN (X : MallocngState) (y : GroupDesc) (ri : Nat) : BitVec 64 := ringNext (cA X y) ri

/-- The model state for `next ∉ {0, m}` (before the usage/seq updates). -/
noncomputable def stC (X : MallocngState) (i : Nat) (M : BitVec 64) (y : GroupDesc) (ri : Nat) : MallocngState :=
  { X with groups := (X.groups.eraseIdx i).map (fixC (cPv X y ri) (cN X y ri) (decide (ri = 0))), freeMetaRing := X.freeMetaRing ++ [M], activeRings := X.activeRings.set y.sc ((cR X y).eraseIdx ri) }

/-- `y` is entry `ri` of a ring with another member. -/
structure CI (X : MallocngState) (i : Nat) (y : GroupDesc) (ri : Nat) : Prop where
  hsi : StateInv X
  hy : X.groups[i]? = some y
  hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o
  h48 : y.sc < 48
  hri : ri < (cR X y).length
  hR : (cR X y)[ri]'hri = y.groupId
  h2 : 2 ≤ (cR X y).length

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.hsc (C : CI X i y ri) : y.sc < X.activeRings.length := by
  have := C.hsi.2.2.2.2.2.1; have := C.h48; omega

theorem CI.A_len (C : CI X i y ri) : (cA X y).length = (cR X y).length := List.length_map _

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R39
/-!
# q812 `nontrivial_free` (Brief S): the other rings after the unlink

`CI.np`: a group whose meta is `cN` or `cPv` is on `y`'s ring. `fixC_id`: `fixC` leaves the
others alone. `CI.ringOther`: `RingOk` of `stC` for every other ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.stC_len (C : CI X i y ri) :
    (stC X i M y ri).activeRings.length = X.activeRings.length := List.length_set

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R41
/-!
# q812 `nontrivial_free` (Brief S): the post model for `next ∉ {0, m}`

`ring_two`: a group whose `next` is neither `0` nor its own meta is entry `ri` of a ring with
another member. `postC`: `stC` on the vacated state with `nextAllocId`, usage, seq, unmap_seq.
`VD.ci`, `VD.siPostC`: its `StateInv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The model after `free_group` for a group on a ring with other groups. -/
noncomputable def postC (st : MallocngState) (gPos idx req off : Nat) (M : BitVec 64) (u : List (BitVec 64))
    (q : BitVec 8) (us : List (BitVec 8)) (y : GroupDesc) (ri : Nat) : MallocngState :=
  { stC (withUserSlot st gPos idx req off) gPos M y ri with
    nextAllocId := st.nextAllocId, usageByClass := u, seq := q, unmapSeq := us }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R42
/-!
# q812 `nontrivial_free` (Brief S): states that differ by `fixC` on the groups

`FX X Y Pv N hd`: `Y`'s groups are `X`'s mapped by `fixC Pv N hd`, the other fields `postE`'s
post lemmas read are equal. `FX.mx/net/blocks/cnt/flight/region/fm/rt`: `MExtraInv`,
`NoEmptyTrimmed`, `userBlocks`, the meta count, `FlightOk`, `InMRegion`, `FreedMap` and `RT`
carry over. `postC_fx`: `postC` is `postE` up to `fixC`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

structure FX (X Y : MallocngState) (Pv N : BitVec 64) (hd : Bool) : Prop where
  gr : Y.groups = X.groups.map (fixC Pv N hd)
  ma : Y.metaAreas = X.metaAreas
  fm : Y.freeMetaRing = X.freeMetaRing
  amc : Y.availMetaCount = X.availMetaCount
  bs : Y.brkStart = X.brkStart
  bc : Y.brkCur = X.brkCur
  sh : Y.metaAllocShift = X.metaAllocShift
  init : Y.initDone = X.initDone
  nai : Y.nextAllocId = X.nextAllocId

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R44
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, both masks and active heads

As `NtFree_E4` (`LW`, `mrepL`), with the `avail_mask` word too (`LW2`, `LkOnly2`, `mrepL2`): the
activation in `free_group`'s dequeue (`activate_group`) stores `avail_mask` and `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A byte of a group's `prev`, `next`, `avail_mask` or `freed_mask` word. -/
noncomputable def LW2 (st : MallocngState) (a : BitVec 64) : Prop :=
  ∃ x ∈ st.groups, ∃ y, (y < 16 ∨ (24 ≤ y ∧ y < 32)) ∧ a = x.metaAddr + BitVec.ofNat 64 y

/-- `x` with the ring links and masks of `f x`. -/
noncomputable def LkOnly2 (f : GroupDesc → GroupDesc) (x : GroupDesc) : GroupDesc :=
  { x with prevMeta := (f x).prevMeta, nextMeta := (f x).nextMeta, availMask := (f x).availMask, freedMask := (f x).freedMask }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R45
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the model for `next ∉ {0, m}`

`fZ`, `stZ`: the state after the dequeue stores (`mJC`): the survivors `fixC`ed, the freed group
with zero links, `y`'s ring entry erased. `VD.postCEq`: `postC` as an update of `st`.
`VD.mrepC`: `MRep` of `postC` from `MRep` of `stZ` and the stores of `gE` (`EW ∨ ActW`) with the new
context words, as `VD.mrepD`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The groups after the dequeue stores. -/
noncomputable def fZ (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) : GroupDesc :=
  if x.groupId = y.groupId then { x with prevMeta := 0#64, nextMeta := 0#64 }
  else fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) x

/-- The state after the dequeue stores. -/
noncomputable def stZ (st X : MallocngState) (y : GroupDesc) (ri : Nat) : MallocngState :=
  stM st (fZ X y ri) (X.activeRings.set y.sc ((cR X y).eraseIdx ri))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R46
/-!
# q812 `nontrivial_free` (Brief S): the stores of `mJC` (dequeue from a ring with other groups)

`CJ sc M Pv N hd`: the bytes `mJC` writes (`Pv->next`, `N->prev`, `active[sc]` and `N`'s masks
when `hd`, `M`'s links). `mJC_wrote`. `md`: equal meta-slot addresses have equal slot and offset.
`cj_meta`/`cj_ctx`: bytes `mJC` leaves alone.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The bytes `mJC` writes. -/
noncomputable def CJ (sc : Nat) (M Pv N : BitVec 64) (hd : Bool) (a : BitVec 64) : Prop :=
  (hd = true ∧ ∃ j < 8, a = activeA sc + BitVec.ofNat 64 j) ∨ (∃ y < 16, a = M + BitVec.ofNat 64 y) ∨
    (∃ y, 8 ≤ y ∧ y < 16 ∧ a = Pv + BitVec.ofNat 64 y) ∨ (∃ y < 8, a = N + BitVec.ofNat 64 y) ∨
    (hd = true ∧ ∃ y, 24 ≤ y ∧ y < 32 ∧ a = N + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R47
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` leaves

`JCR m M Pv N AH sc`: the entry facts for `mJC` (meta slots, distinctness, read-write words, the
metas off the image). `JCR.wN`, `wP`, `wM0`, `wM8`, `wAv`, `wFr`, `wA`: the words it stores, as read
at the end. `JCR.wrote`, `JCR.keep`: the written set and the bytes it leaves.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The entry facts for `mJC`. -/
structure JCR (m : Memory) (M Pv N AH : BitVec 64) (sc : Nat) : Prop where
  hM : MS M
  hPv : MS Pv
  hN : MS N
  hMP : M ≠ Pv
  hMN : M ≠ N
  hsc : sc < 48
  rP8 : Q772.RwN m (Pv + 8#64) 8
  rN : Q772.RwN m N 8
  r0 : Q772.RwN m M 8
  r8 : Q772.RwN m (M + 8#64) 8
  rA : M = AH → Q772.RwN m (activeA sc) 8
  r18 : M = AH → Q772.RwN m (N + 0x18#64) 4
  r1c : M = AH → Q772.RwN m (N + 0x1c#64) 4
  ni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R49
/-!
# q812 `nontrivial_free` (Brief S): active heads after the unlink

`CI.hd_iff`: `y` heads its ring (`M = AH`) iff `ri = 0`. `fmeta_stM`. `hdv`: the active head words
after the dequeue (`N` for `y`'s class when `y` was the head, else unchanged). `CI.ahmY`: any
state with `y`'s ring entry erased and the other metas found as in `X` has those heads.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

/-- The active head words after the dequeue. -/
noncomputable def hdv (X : MallocngState) (y : GroupDesc) (ri sc : Nat) : BitVec 64 :=
  if sc = y.sc ∧ ri = 0 then cN X y ri else activeHeadMeta X sc

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R54
/-!
# q812 `nontrivial_free` (Brief S): `JCH` for `next ∉ {0, m}`

`DQ`: the bytes `mDq` writes (`mJC` without the activation's mask stores). `JCR.wDq`, `JCR.wAq`
(`active[sc] = N` after the dequeue), `kmm`/`kimg` (a store to a meta word or an image word keeps
another's bytes), `VD.ahmW`. `NC.jch`: every `JCH` field on the frame memories.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

/-- The bytes `mDq` writes. -/
noncomputable def DQ (sc : Nat) (M Pv N : BitVec 64) (hd : Bool) (a : BitVec 64) : Prop :=
  (hd = true ∧ ∃ j < 8, a = activeA sc + BitVec.ofNat 64 j) ∨ (∃ y < 16, a = M + BitVec.ofNat 64 y) ∨
    (∃ y, 8 ≤ y ∧ y < 16 ∧ a = Pv + BitVec.ofNat 64 y) ∨ (∃ y < 8, a = N + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R56
/-!
# q812 `nontrivial_free` (Brief S): the nested case `JAz` reduced to its tails

`TZ k env p s g m`: from any state at `0x100b4f4` (the shared tail after `usage_by_class[sc] -= cnt`,
memory `m`) the run reaches the stop with `QN`; for `maplen = 0` this is the nested branch
(`get_meta(g->mem)`, `g->mem->meta = 0`, the recursive `nontrivial_free`, `free_meta`). `JAz_of`:
`JAz k` from the three dequeue paths' obligations (as in `JA_of`, with `TZ` for `TailH`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- From `0x100b4f4` with memory `m` (after the usage store), the run reaches the stop with `QN`. -/
noncomputable def TZ (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc)
    (m : Bool → Memory) : Prop :=
  ∀ (E S : Bool → State) (v : Bool → BitVec 5 → BitVec 64) (ps : Bool → Option PState),
    (∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr) →
    (E false).exclFails = (E true).exclFails →
    (∀ b, SV (E b) (S b) 0x100b4f4#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (v b) (ps b) (s b).os) →
    (∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) → (∀ b, v b 19#5 = g.metaAddr) →
    (∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j) →
    TR k s S (QN env p s)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R57
/-!
# q812 `nontrivial_free` (Brief S): the goal from the nested tails alone

`NZ k`: for a group without its own mapping, `TZ` (from `0x100b4f4` to the stop) after each of the
three dequeue paths (`next = 0`; `next = m`; otherwise, with the ring neighbours of `CI`).
`jaz_of_nz`: `JAz k` from `NZ k` (the dequeue facts `JDH`/`JCH` are proved for any mapping).
`nf_of_nz`: the published statement's type from `∀ k, KernelOk k → NZ k` (the cases with their own
mapping, `OB`/`OC`/`OD`/`OE`, are all proved).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

/-- The nested tails. -/
noncomputable def NZ (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
    ∀ V : VD p.st p.gPos p.idx g h3 req off,
    (g.nextMeta = 0#64 →
      TZ k env p s g (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))) ∧
    (g.nextMeta = g.metaAddr →
      TZ k env p s g (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))) ∧
    (∀ ri, CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri →
      ∀ xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups,
      xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      g.nextMeta = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
      TZ k env p s g (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc xN.freedMask
        (((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R58
/-!
# q812 `nontrivial_free` (Brief S): the nested tail to `0x100b624`

`zRun`: `0x100b4f4`–`0x100b4fc` with `maplen = 0` (`ldr x1, [x19, #32]`; `ands x1, x1, #~0xfff`;
`b.eq` taken to `0x100b624`, the nested branch `get_meta(g->mem)`). `TZ6`: from `0x100b624` to the stop.
`TZ_of`: `TZ` from `TZ6` and the flags word of `g`'s meta in the memory at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

/-- From `0x100b624` (the nested branch, `x1 = 0`, flags of `0`) with memory `m`, the run reaches the
stop with `QN`. -/
noncomputable def TZ6 (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) (g : GroupDesc)
    (m : Bool → Memory) : Prop :=
  ∀ (E S : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
    (∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr) →
    (E false).exclFails = (E true).exclFails →
    (∀ b, SV (E b) (S b) 0x100b624#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (w b) (some (flog 0#64))
      (s b).os) →
    (∀ b, w b 0#5 = BitVec.ofNat 64 g.sc) → (∀ b, w b 19#5 = g.metaAddr) →
    (∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → w b j = (s b).regs.read j) →
    TR k s S (QN env p s)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R59
/-!
# q812 `nontrivial_free` (Brief S): the goal from the nested tails at `0x100b624`

`kzF`: the flags word of `g`'s meta survives the usage store. `NZ6 k`: `NZ` with `TZ6` (from
`0x100b624`, the nested branch) for `TZ`. `nz_of_nz6`, `nf_of_nz6`: the published statement's type
from `∀ k, KernelOk k → NZ6 k`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

/-- The nested tails, from `0x100b624`. -/
noncomputable def NZ6 (k : State → State) : Prop :=
  ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
    ∀ V : VD p.st p.gPos p.idx g h3 req off,
    (g.nextMeta = 0#64 →
      TZ6 k env p s g (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))) ∧
    (g.nextMeta = g.metaAddr →
      TZ6 k env p s g (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))) ∧
    (∀ ri, CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri →
      ∀ xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups,
      xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      g.nextMeta = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
      TZ6 k env p s g (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc xN.freedMask
        (((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N1
/-!
# q812 `nontrivial_free` (Brief S): the nested case, a stand-in for the freed child

The models of `free_group` (`stE`, `stD`, `stC`, with `siE`, `siD`, `CI.si`) need the freed group to
have no parent. For a nested group `y` (in slot `pidx` of its parent `pid`) we apply them to `fkS X …`:
`X` with `y` replaced by a stand-in `fakeG y A f` (its own mapping, two slots, slot 0 a user block of
size 0, the same id, meta, class, links) and the parent's slot `pidx` turned into a user block of size
0 (`rqG`). The models erase `y` anyway; this file proves `GroupWf` of the stand-in.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

/-- The stand-in for the nested group `y`: own mapping (65 pages at `0x10000`), two slots, slot 0 a
user block `A` of size 0; slot 1 the user block `A + 1` (`f = 0`) or free with its freed bit
(`f = 2`). -/
noncomputable def fakeG (y : GroupDesc) (A : Nat) (f : BitVec 32) : GroupDesc :=
  { y with
    lastIdx := 1
    activeIdx := 1
    availMask := 0#32
    freedMask := f
    slots := [SlotStatus.userAlloc A 0 0,
      (if f = 0#32 then SlotStatus.userAlloc (A + 1) 0 0 else SlotStatus.free none)]
    mapPages := 65
    groupAddr := 0x10000#64
    nestedBytes := 0
    parentSlot := none }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N2
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `StateInv` of the stand-in state

`fkS X y A f pid pidx PA N`: `X` with the nested group `y` replaced by `fakeG y A f` and slot `pidx` of
its parent `pid` turned into the user block `PA` of size 0 (`rqG`), `nextAllocId := N`.
`FK.si`: `StateInv` of it, from `StateInv X` (`FK`), fresh ids `PA < A`, `A + 1 < N` (every other id
below `PA`), and `f` matching `y`'s place on its ring (`0` off the ring, `≠ 0` past its head).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## Lists -/

/-! ## The stand-in state -/

/-- The group map: `y` to its stand-in, the parent's slot to a user block. -/
noncomputable def fkG (y : GroupDesc) (A : Nat) (f : BitVec 32) (pid pidx PA : Nat) (x : GroupDesc) : GroupDesc :=
  if x.groupId = y.groupId then fakeG y A f else rqG pid pidx (.userAlloc PA 0 0) x

noncomputable def fkS (X : MallocngState) (y : GroupDesc) (A : Nat) (f : BitVec 32) (pid pidx PA N : Nat) :
    MallocngState :=
  { X with nextAllocId := N, groups := X.groups.map (fkG y A f pid pidx PA) }

/-- A nested group `y` in slot `pidx` of `pg`, with no nested slot itself. -/
structure FK (X : MallocngState) (y pg : GroupDesc) (pidx preq poff : Nat) : Prop where
  hsi : StateInv X
  hy : y ∈ X.groups
  hpg : pg ∈ X.groups
  h48 : y.sc < 48
  hps : y.parentSlot = some (pg.groupId, pidx)
  hpi : pidx < pg.slots.length
  hpsl : pg.slots[pidx] = .nestedGroup y.groupId preq poff
  hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N4
/-!
# q812 `nontrivial_free` (Brief S): the nested case, the inner call's vacated state

`innerSt Z F n u pid pidx hd`: a model state `Z` (the child erased, the parent's slot a user block
`n` of size 0) with the free ring `F` (the child's meta not pushed: it is in flight), `nextAllocId = n`,
usage `u`, and the parent's slot `pidx` free with header `hd` (as the memory has it). `wuZ`: the same
with the slot handed out (`withUserSlot`'s state). `vac_inner`: `Vacated (innerSt …) pPos pidx` from
`StateInv Z` and `MExtraInv`/`NoEmptyTrimmed` of a state whose groups `Z`'s map to.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

/-- The inner call's vacated state. -/
noncomputable def innerSt (Z : MallocngState) (F : List (BitVec 64)) (n : Nat) (u : List (BitVec 64))
    (pid pidx : Nat) (hd : BitVec 8 × BitVec 16) : MallocngState :=
  { Z with freeMetaRing := F, nextAllocId := n, usageByClass := u,
           groups := Z.groups.map (rqG pid pidx (.free (some hd))) }

/-- The inner vacated state with the slot handed out. -/
noncomputable def wuZ (Z : MallocngState) (F : List (BitVec 64)) (n : Nat) (u : List (BitVec 64)) : MallocngState :=
  { Z with freeMetaRing := F, nextAllocId := n + 1, usageByClass := u }

/-- The groups of `Z` map to groups of `X` with the same id, class, mapping and slot count, empty
only if the `X` group is. -/
noncomputable def GRel (Z X : MallocngState) : Prop :=
  ∀ z ∈ Z.groups, ∃ x ∈ X.groups, z.groupId = x.groupId ∧ z.sc = x.sc ∧ z.mapPages = x.mapPages ∧
    z.lastIdx = x.lastIdx ∧ (GroupEmpty z → GroupEmpty x)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N5
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `Vacated` of the inner call's state, per path

`VD.fk`: a nested emptied group (`mapPages = 0`) gives `FK` (its parent `pg`, slot `pidx`).
`xS V pg pidx f`: the stand-in state on `W = withUserSlot st gPos idx req off` with ids
`PA = st.nextAllocId`, `A = PA + 1`, `N = PA + 3`. Generic over the survivor map `hm`
(`id` for `stE`/`stD`, `fixC …` for `stC`): `FK.erase` (survivors are `rqG` images of `W`'s other
groups), `FK.grel`, `FK.aids`, `FK.ppos`, then `FK.vac`: `Vacated (innerSt Z …) pPos pidx` for any model
`Z` whose groups are the survivors mapped by `hm` and whose free ring is `W`'s with the child's meta
pushed. `VD.siE'`, `VD.siD'`, `VD.siC'`: `StateInv` of the three models on the stand-in state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {y pg : GroupDesc} {pidx preq poff : Nat} {A : Nat} {f : BitVec 32}
  {PA N gPos : Nat}

/-- A survivor map keeping ids, classes, mappings, slot counts and slots. -/
noncomputable def SMap (hm : GroupDesc → GroupDesc) : Prop :=
  ∀ z, (hm z).groupId = z.groupId ∧ (hm z).sc = z.sc ∧ (hm z).mapPages = z.mapPages ∧
    (hm z).lastIdx = z.lastIdx ∧ (hm z).slots = z.slots

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N6
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `Vacated` of the inner state for each path

On `W = withUserSlot st gPos idx req off` with the emptied nested group `gW` (`VD`, `mapPages = 0`):
`VD.fk` (its parent `pg` and slot `pidx`), `nxS V pg pidx f` (the stand-in state), and for the three
dequeue paths the model `Z` and `Vacated (innerSt Z W.freeMetaRing st.nextAllocId u pg.groupId pidx hd)`:
`VD.vacE` (`next = 0`: `stE`), `VD.vacD` (`next = m`: `stD`), `VD.vacC` (`next ∉ {0, m}`: `stC`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The stand-in state. -/
noncomputable abbrev nxS (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat) (f : BitVec 32) :
    MallocngState :=
  fkS (withUserSlot st gPos idx req off) V.gW (st.nextAllocId + 1) f pg.groupId pidx st.nextAllocId
    (st.nextAllocId + 3)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N8
/-!
# q812 `nontrivial_free` (Brief S): the nested branch's `get_meta`, `0x100b624`–`0x100b720`

`nzRun`: from `0x100b624` (`x19` the child's meta `M0`, whose `mem` is `P`), the inlined
`get_meta(P)` on the parent (`AZ` reads, `NN` arithmetic: every check passes), `*(P) = 0`
(`str xzr, [x3]`) and `bl nontrivial_free`: at `0x100b320` with `x0` the parent's meta,
`x1` the slot, `x20 = 0x1011000`, `x30 = 0x100b724`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog AZ)
open Q812L2
open Q812Re (gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The arithmetic of the nested `get_meta`: every check passes. -/
structure NN (P : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32)
    (F : BitVec 64) (U : BitVec 16) : Prop where
  p16 : P &&& 0xf#64 = 0#64
  li : hb.toNat % 32 ≤ F8.toNat % 32
  av : AV.getLsbD (hb.toNat % 32) = false
  fm : FM.getLsbD (hb.toNat % 32) = false
  sc : F16.toNat / 64 % 64 ≤ 47
  c1 : (hb.toNat % 32) * U.toNat ≤ W.toNat
  c2 : W.toNat < (hb.toNat % 32) * U.toNat + U.toNat
  mp : F.toNat / 4096 ≠ 0 → W.toNat + 1 ≤ F.toNat / 4096 * 256

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- What the run hands on at `0x100b320`. -/
noncomputable def NzOut (k : State → State) (s E : Bool → State) (SP : BitVec 64) (m : Bool → Memory)
    (O : Bool → LinuxOsState) (Q : (Bool → State) → Prop) (P M : BitVec 64) (hb : BitVec 8)
    (v : Bool → BitVec 5 → BitVec 64) : Prop :=
  ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
    SV (E b) (T b) 0x100b320#64 SP ((m b).write64 P 0#64) w none (O b) ∧ w 0#5 = M ∧
      w 1#5 = BitVec.ofNat 64 (hb.toNat % 32) ∧ w 20#5 = 0x1011000#64 ∧ w 30#5 = 0x100b724#64 ∧
      ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j.toNat ≠ 4 →
        j.toNat ≠ 5 → j.toNat ≠ 20 → j.toNat ≠ 30 → w j = v b j) → TR k s T Q

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N9
/-!
# q812 `nontrivial_free` (Brief S): the nested call at `0x100b720`

`nzInner`: at `0x100b320` after `bl` (`x0` the parent's meta, `x1` the slot, `x30 = 0x100b724`, the
memory `mC` written from the entry's only where `A` allows, the same in both runs off the caller's
secrets and the frame), the induction hypothesis `CN k env (48 - g.sc)` applied to `qN p s₀ Z pPos
pidx M` (the vacated state `Z`, the child's meta `M` in flight), given the inner precondition's
state clauses (`Vacated`, `AvailNotLazy`, `MBody`) and that the parent's class is above `g`'s.
The secrets of the call: every register but `x0`, `x1`, `x30` (and `x31` unless the caller's), the
flags, the caller's secret bytes and the frame.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd)
open Q812L2
open Q812CF4 (ML)

/-- The secrets at the nested call. -/
noncomputable def secQ (p : MArgs) (s₀ : State) : Arm64Ct.Secrets :=
  { regs := fun i => i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 30#5 ∧ (i = 31#5 → p.sec.regs i), vlo := p.sec.vlo,
    vhi := p.sec.vhi, flags := True, mem := fun a => p.sec.mem a ∨ Win s₀.sp 0x20 a }

/-- The nested call's parameter. -/
noncomputable def qN (p : MArgs) (s₀ : State) (Z : MallocngState) (pPos pidx : Nat) (M : BitVec 64) : MArgs :=
  { sec := secQ p s₀, L := p.L, st := Z, rs := p.rs, fl := p.fl ++ [M], stackLo := p.stackLo,
    sc := 0, req := 0, gPos := pPos, idx := pidx, B := 0 }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N12
/-!
# q812 `nontrivial_free` (Brief S): `free_meta` of the in-flight `meta` after the nested call

`PQ X M m`: the facts `free_meta(M)` needs on the memory `m` at the nested call's return, for the
pure state `X` the call returned (its free ring represented and read-write, `M` a carved slot off
the ring, the written heap bytes off the image). `PQ.of`: from `StateInv X` and `MBody … (fl ++ [M])`.
Then, with `H` the ring's head and `P` its tail: the reads of `metaRun2` (`PQ.reads`), the written
set (`PQ.wrote`), the new ring (`PQ.free`) and head word (`PQ.head`) after `fqM m M H P H`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- What `free_meta(M)` needs on the memory `m`. -/
structure PQ (X : MallocngState) (M : BitVec 64) (m : Memory) : Prop where
  fms : ∀ f ∈ X.freeMetaRing, MS f
  mms : MS M
  mF : M ∉ X.freeMetaRing
  nd : X.freeMetaRing.Nodup
  nz : ∀ f ∈ X.freeMetaRing, f ≠ 0#64
  hold : ∀ i (h : i < X.freeMetaRing.length), FreeMetaRep m X.freeMetaRing i (X.freeMetaRing[i]'h)
  head : U64At m (mallocCtxAddr + 0x10#64) (X.freeMetaRing.headD 0#64)
  rM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)
  rF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y)
  rC : ∀ j, (0x10 ≤ j ∧ j < 0x18) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j)
  hHW : ∀ a, HW X M a → ¬ InImage a

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N13
/-!
# q812 `nontrivial_free` (Brief S): the state after `free_meta` of the in-flight `meta`

`pushS X M`: `X` with `M` appended to the free ring. `post_push`: from the nested call's post
clauses for `X` at `u` with `M` in flight (`StateInv`, `AvailNotLazy`, `MExtraInv`, `NoEmptyTrimmed`,
`MBody … (fl ++ [M])`), the same clauses for `pushS X M` at any `v` whose memory is `fqM` of `u`'s
(`fl` in flight). `freed_push`: the outer `FreedMap` (from the caller's state `st`) from the inner
one (from the inner state `Zi`), given that `Zi`'s regions and groups are `st`'s (`RT`, both ways)
with the same physical memory, `initDone` and `nextAllocId`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- `M` appended to the free ring. -/
noncomputable abbrev pushS (X : MallocngState) (M : BitVec 64) : MallocngState :=
  { X with freeMetaRing := X.freeMetaRing ++ [M] }

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N15
/-!
# q812 `nontrivial_free` (Brief S): the inner state against the caller's

`ZR st Zi gPos g`: `Zi`'s groups are `st`'s less the one at `gPos` (`g`, with no mapping of its
own) up to the fields the regions use (`gKey`), with `st`'s `meta_area` pages, break, reservation
count, `initDone` and `nextAllocId`. Then `nzAfter`'s relation facts: `RT st Zi`, `st`'s regions
in `Zi`'s and the same physical memory. `VD.zr`: `ZR` for every inner state built on the stand-in
state (any survivor map keeping `gKey`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-! ## Lists -/

/-! ## The relation -/

structure ZR (st Zi : MallocngState) (gPos : Nat) (g : GroupDesc) : Prop where
  hg : st.groups[gPos]? = some g
  mp : g.mapPages = 0
  keys : Zi.groups.map gKey = (st.groups.map gKey).eraseIdx gPos
  ma : Zi.metaAreas = st.metaAreas
  bs : Zi.brkStart = st.brkStart
  bc : Zi.brkCur = st.brkCur
  sh : Zi.metaAllocShift = st.metaAllocShift
  ini : Zi.initDone = st.initDone
  nid : Zi.nextAllocId = st.nextAllocId

/-! ## The inner states -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N19
/-!
# q812 `nontrivial_free` (Brief S): the inner state's user blocks

`ub x`: the user blocks of group `x`. Turning the parent's nested slot into a free slot and fixing
ring links keeps them (`ub_rq`, `ub_fixC`); the child holds none (`GroupEmpty`). `VD.blocksZi`: the
inner state's user blocks are the caller's.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-- The user blocks of one group. -/
noncomputable def ub (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N20
/-!
# q812 `nontrivial_free` (Brief S): the parent's slot and the child's header word

`hdOf x i o`: the 4-byte in-band header of slot `i` of `x` holding a nested group at offset `o`
(as a free slot's header: `free (some hdOf)` names the same bytes). `groupRep_rqFree`: a group's
representation with that slot turned free. `nix_apart`: a byte of a group's footprint outside its
slots' interiors (`NIX`) is off the footprint of every other group with no nested slot (the child
being freed), so the store to the child's header word keeps every other group's representation.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-- The header of a slot holding a nested group at offset `o`. -/
noncomputable def hdOf (x : GroupDesc) (i o : Nat) : BitVec 8 × BitVec 16 :=
  if o = 0 then (BitVec.ofNat 8 (i % 32) ||| 0xc0#8, BitVec.ofNat 16 (i * (x.stride / 16) + o))
  else (0xe0#8, BitVec.ofNat 16 o)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N22
/-!
# q812 `nontrivial_free` (Brief S): the inner state's groups in memory

`NzW X P a`: a byte the nested branch's stores may hit without touching a group's representation:
off the group mappings and `meta_area` pages of `X`, or the child's header word at `P`.
`VD.grpKeep`: a group other than the child keeps its representation through such stores.
`VD.grpZi`: every group of the inner state (the parent with its slot freed) is represented.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-- A byte the nested branch's stores may hit. -/
noncomputable def NzW (X : MallocngState) (P : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InTopGroup X a ∧ ¬ InMetaArea X a) ∨ ∃ j, j < 8 ∧ a = P + BitVec.ofNat 64 j

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N23
/-!
# q812 `nontrivial_free` (Brief S): the nested `get_meta`'s reads from the representation

`azN_of`: for the child group at `P = x.slotAddr idx + 16 * off` held in slot `idx` (a
`nestedGroup` slot) of group `x`, the bytes the inlined `get_meta(P)` reads (`AZ`): the slot
header `[0, idx % 32 | 0xc0, idx * (stride / 16) + off]`, the parent's `meta` pointer, the parent's
`meta` fields, the `meta_area` check word and the context secret — from the parent's `GroupRep`,
its `meta_area`'s `MetaAreaRep` and the context's secret word.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (AZ )

/-- The nested slot's header byte. -/
noncomputable def hbN (idx : Nat) : BitVec 8 := BitVec.ofNat 8 (idx % 32) ||| 0xc0#8

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N24
/-!
# q812 `nontrivial_free` (Brief S): path E before the nested call, the representation

At `0x100b624` on the `next = 0` path the memory is the entry's with the prologue's frame and the
new usage word for `g.sc` written (`A1`: the frame window or that word). `NC.y1`: it represents
the caller's state with the usage updated and the child's group dropped (`Y1`), every byte of the
caller's regions being untouched.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- The bytes written before the nested branch on path E: the frame or the usage word. -/
noncomputable def A1 (B : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  Win B 0x20 a ∨ ∃ j, j < 8 ∧ a = mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc + j)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N25
/-!
# q812 `nontrivial_free` (Brief S): path E at the nested call, the representation

After `*(P) = 0` (the child's header word, `P = g.groupAddr`) the memory represents the inner
state of path E: the caller's with the usage updated, the child dropped and the parent's slot
turned free (`NC.ziE`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- The child's header word. -/
noncomputable def PW (P : BitVec 64) (a : BitVec 64) : Prop := ∃ j, j < 8 ∧ a = P + BitVec.ofNat 64 j

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N29
/-!
# q812 `nontrivial_free` (Brief S): path E, the nested `get_meta`'s inputs at `0x100b624`

From the memory at `0x100b624` on path E (`(nM …).write64 (usageA g.sc) Vu`): `NC.azE` (`AZ` for
the parent's slot, with `P = g.groupAddr`), `NN` (`NC.nnE`), `NC.p0E` (`meta->mem = P`),
`NC.tblE` (the class-size table entry for the parent's class) and `NC.rPE` (`*(P)` writable).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2
open Q812C (AZ)

/-- The flags word of a group. -/
noncomputable abbrev pkF (x : GroupDesc) : BitVec 64 := packMetaFlags x.lastIdx x.freeable x.sc x.mapPages

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N31
/-!
# q812 `nontrivial_free` (Brief S): path D (`next = m`) before the nested branch, the representation

On path D the memory at `0x100b624` is the entry's with the frame, `mJD` (`active[sc] = 0`,
`m->prev = m->next = 0`) and the usage word written (`AD`). `VD.grpKeepM`: groups other than the
child keep their representation through stores off the regions or into the child's `meta`.
`NC.yD`: the memory represents the caller's state with the usage updated, the child dropped and its
ring emptied.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- The bytes written before the nested branch on path D. -/
noncomputable def AD (B : BitVec 64) (sc : Nat) (M : BitVec 64) (a : BitVec 64) : Prop := A1 B sc a ∨ JW sc M a

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N36
/-!
# q812 `nontrivial_free` (Brief S): path C at the nested call

`AC`: the bytes written before the nested branch on path C (frame, usage word, `mJC`'s stores).
`NC.cjL`, `NC.acA`, `NC.wC`: they are writable and in the footprint. `VD.grpZiC`, `NC.zi2C`, `NC.ziC`:
after `*(P) = 0` the memory represents the inner state. `NC.mbC`, `NC.anlC`: the inner precondition's
state clauses. `NC.p0C`, `NC.roC`, `NC.rPC`, `NC.frC`, `NC.azR`: the reads of the nested `get_meta`
and the frame words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2
open Q812C (AZ)

/-- The bytes written before the nested branch on path C. -/
noncomputable def AC (B : BitVec 64) (sc : Nat) (M Pv N : BitVec 64) (hd : Bool) (a : BitVec 64) : Prop :=
  A1 B sc a ∨ CJ sc M Pv N hd a

end Q812NF
end


