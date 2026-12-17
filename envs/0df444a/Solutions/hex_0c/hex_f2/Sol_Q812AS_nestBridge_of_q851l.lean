-- Prove2me | solution 1 for Q812AS.nestBridge_of_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:14:56.024647+00:00
-- url     : https://prove2.me/submissions/987dec16-fa13-4b3d-909a-1eb5c679fd40

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000

section
-- module Solutions.Q851L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

end Q772
end

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `frame` and `bound` -/


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

end Q772
end

section
-- module Solutions.Q851L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _


end Q772
end

section
-- module Solutions.Q851L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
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
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add, toNat_add_ofNat]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk


/-! ## Memory transfer -/

/-! ## Groups in memory -/

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki


/-! ## The context and `meta` areas -/

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

/-- The low 16 bits and the low byte of a word at `a`. -/
theorem u64_low {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read16 a = v.extractLsb' 8 8 ++ v.extractLsb' 0 8 ∧ m.canRead a 2 = true ∧
    m.read8 a = v.extractLsb' 0 8 ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (by simp [leBytes64])), ?_,
    Q772.canRead_rw (rwN_of h 1 (by simp [leBytes64]))⟩
  · unfold Mem.read16
    rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]; rfl
  · have := (h 0 (by simp [leBytes64, leBytes32, leBytes16])).2
    rw [show a + BitVec.ofNat 64 0 = a by simp] at this
    exact this

/-! ## The flags word of a `meta` -/

theorem toNat_pack (li : Nat) (sc : Nat) (mp : Nat) (hmp : mp < 2 ^ 52) :
    (packMetaFlags li true sc mp).toNat = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
  unfold packMetaFlags
  simp only [if_true, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : li % 32 % 2 ^ 64 = li % 32 := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 : Nat) % 2 ^ 64 = 32 := rfl
  have h3 : sc % 64 % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = sc % 64 * 64 := by
    rw [Nat.mod_eq_of_lt (a := sc % 64) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : mp % 2 ^ 64 * 2 ^ 12 % 2 ^ 64 = mp * 4096 := by
    rw [Nat.mod_eq_of_lt (a := mp) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  have e1 : li % 32 ||| 32 = li % 32 + 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.or_two_pow_eq_add_of_lt (by omega)]
  have e2 : li % 32 + 32 ||| sc % 64 * 64 = li % 32 + 32 + sc % 64 * 64 := by
    rw [Nat.or_comm, show sc % 64 * 64 = 2 ^ 6 * (sc % 64) by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have e3 : li % 32 + 32 + sc % 64 * 64 ||| mp * 4096 = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
    rw [Nat.or_comm, show mp * 4096 = 2 ^ 12 * mp by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e1, e2, e3]

/-! ## Read-only data: the size-class table -/

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem sc_table : ∀ sc, sc < 48 →
    scriptElfAt (0x4d9 + 2 * sc) ++ scriptElfAt (0x4d8 + 2 * sc) =
      BitVec.ofNat 16 (sizeClassUnits sc) := by
  decide +kernel

theorem table_read {m : Memory} (h : RoData m) {sc : Nat} (hsc : sc < 48) :
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) = BitVec.ofNat 16 (sizeClassUnits sc) ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) 2 = true := by
  have e0 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 0#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e1 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 1#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d9 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  refine ⟨?_, canRead_of 2 _ (fun i hi => ?_)⟩
  · unfold Mem.read16
    rw [e0, e1, (h _ (by omega)).2.2, (h _ (by omega)).2.2]
    exact sc_table sc hsc
  · have e : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + BitVec.ofNat 64 i =
        0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e]
    exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.ReallocQa
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-! ## `StateInv` -/

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem rw_top {s : State} (hrep : MRep s st) {a : BitVec 64} (h : InTopGroup st a) :
    IsRw s.mem a := by
  obtain ⟨g0, hg0, hp, hr⟩ := h
  have hrw := ((hrep.2.2.2.1 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.1 hp).2
  have e : g0.groupAddr + BitVec.ofNat 64 (a.toNat - g0.groupAddr.toNat) = a := by
    unfold InRange at hr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← e]
  unfold InRange at hr
  exact hrw _ (by omega)

end

/-! ## `set_size`'s memory -/

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)

end

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.L2Step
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

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreImplE
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem tA_add (G : BitVec 64) (S idx c d : Nat) :
    tA G S idx c + BitVec.ofNat 64 d = tA G S idx (c + d) := by
  unfold tA; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem wS_bytes (sz : MemWidth) : sz.bytes ≤ 8 := by cases sz <;> decide

theorem rd_wS_ne {m : Memory} (sz : MemWidth) (ea x a : BitVec 64)
    (h : ∀ j, j < sz.bytes → a ≠ ea + BitVec.ofNat 64 j) :
    (m.writeSized sz ea x).read8 a = m.read8 a := by
  cases sz
  · simp only [Mem.writeSized]; rw [Q772.read8_write8, if_neg]
    have := h 0 (by decide); simpa using this
  · simp only [Mem.writeSized, Mem.write16]
    rw [Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write32]
    rw [Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write64]
    rw [Q772.read8_write8, if_neg (h 7 (by decide)), Q772.read8_write8, if_neg (h 6 (by decide)),
      Q772.read8_write8, if_neg (h 5 (by decide)), Q772.read8_write8, if_neg (h 4 (by decide)),
      Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]

/-- Distinct bytes of the region are distinct addresses. -/
theorem tA_ne {G : BitVec 64} {S idx c c' : Nat} (hb : G.toNat + 12 + idx * S + S < 2 ^ 64)
    (hc : c < S) (hc' : c' < S) (h : c ≠ c') : tA G S idx c ≠ tA G S idx c' := by
  intro e
  have := congrArg BitVec.toNat e
  unfold tA at this
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

/-- A write of `sz` bytes at region byte `c` does not touch region byte `c'` outside it. -/
theorem rd_wS_tA {m : Memory} {G : BitVec 64} {S idx c c' : Nat}
    (hb : G.toNat + 12 + idx * S + S < 2 ^ 64) (sz : MemWidth) (x : BitVec 64)
    (hc : c + sz.bytes ≤ S) (hc' : c' < S) (h : c' < c ∨ c + sz.bytes ≤ c') :
    (m.writeSized sz (tA G S idx c) x).read8 (tA G S idx c') = m.read8 (tA G S idx c') := by
  refine rd_wS_ne sz _ x _ (fun j hj => ?_)
  rw [tA_add]
  exact tA_ne hb hc' (by omega) (by omega)

theorem rwN_tA {m : Memory} {G : BitVec 64} {S idx c n : Nat}
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) (hc : c + n ≤ S) : Q772.RwN m (tA G S idx c) n :=
  fun i hi => by rw [tA_add]; exact h _ (by omega)

theorem tSm_le : ∀ x, x < 256 → x ≤ tSm x ∧ tSm x ≤ 2 * x := by decide

theorem tOff_le (o sl : Nat) (ho : o < 256) : tOff o sl ≤ sl ∧ tOff o sl ≤ o := by
  unfold tOff
  split
  · omega
  · have h1 := tSm_le sl (by omega)
    have h2 : o &&& tSm sl ≤ tSm sl := Nat.and_le_right
    have h3 : o &&& tSm sl ≤ o := Nat.and_le_left
    split <;> omega

theorem rr_wS {m : Memory} {G : BitVec 64} {S idx : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) : ∀ c, c < S → IsRw (m.writeSized sz ea x) (tA G S idx c) :=
  fun c hc => rw_wS sz ea x (h c hc)

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplP
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 2, Brief N: the pure commit of a claimed slot (`Q812CI`)

`__libc_malloc_impl` hands out slot `idx` of group `gid`: its bit leaves `avail_mask` and the slot
becomes a user block with a fresh allocation id (`cmS`). Every invariant of the pure state that
`MInv_v3` asks for carries over (`StateInv`, from `MExtraExcept` also `MExtraInv` and
`NoEmptyTrimmed`, `MSep`), and the user blocks gain the new block (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-! ## Bits -/

/-! ## The commit -/

theorem clG_ne {gid idx : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : clG gid idx x = x := by
  unfold clG; rw [if_neg h]

theorem nodup_idx {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length)
    (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hj; omega)) h.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hi; omega)) h.1
      | succ j =>
        simp only [List.getElem_cons_succ] at e
        have := nodup_idx h.2 (by simp at hi; omega) (by simp at hj; omega) e
        omega

/-- `claimSlot` in the `map` form. -/
theorem claim_eq {st : MallocngState} {gPos idx : Nat} {g : GroupDesc}
    (hg : st.groups[gPos]? = some g) (hn : (st.groups.map GroupDesc.groupId).Nodup) :
    claimSlot st gPos idx = { st with groups := st.groups.map (clG g.groupId idx) } := by
  unfold claimSlot
  congr 1
  obtain ⟨hp, hgp⟩ := List.getElem?_eq_some_iff.1 hg
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_modify, List.getElem_map]
  by_cases hj : gPos = j
  · subst hj; rw [if_pos rfl, hgp]; unfold clG; rw [if_pos rfl]
  · rw [if_neg hj, clG_ne]
    intro he
    have hj' : j < st.groups.length := by simpa using h2
    have e1 : (st.groups.map GroupDesc.groupId)[j]'(by simpa using hj') =
        (st.groups.map GroupDesc.groupId)[gPos]'(by simpa using hp) := by
      simp only [List.getElem_map]; rw [he, hgp]
    exact hj (nodup_idx hn _ _ e1).symm

/-! ## The claim's facts -/

/-! ## `StateInv` -/

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplG
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot's region

`GF`: a free slot `idx` of a group `g` of a well-formed, separated state. Its region
`[12 + idx S, 12 + (idx + 1) S)` lies in a top group's mapping, off every other group's bookkeeping
bytes, every `meta_area` page and every live block (copies of `Q812Rq.GX`'s lemmas for a free slot).
`grp_slot`, `mrep_cm`: the representation after a write confined to the region that makes the slot
the committed user slot.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

open Q812Rq (InReg rw_top metaIn)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem GF.F (X : GF env st rs L g idx) : GFacts g := gfacts (si_wf X.hsi g X.hg)

theorem GF.reg_lt (X : GF env st rs L g idx) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GF.toNat (X : GF env st rs L g idx) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GF.fp (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GF.top (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GF.sep (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ env.others a ∧ ¬ InImage a := by
  have := X.hsep.1 a (Or.inl (X.top ha))
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem GF.noMeta (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

/-- No byte of a free slot's region is live. -/
theorem GF.live (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : ¬ InLive L a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  obtain ⟨h, hs⟩ := X.hfree
  have hsr : SR g idx (g.slots[idx]'X.hidx) y := ⟨h1, h2, fun o r hsl => by
    rw [hs] at hsl; simp [slotInt] at hsl⟩
  obtain ⟨hy, hn⟩ := SR_nix X.F X.hidx hsr
  exact (frame_noLive X.hsi X.hsep X.habs X.hg hy hn).1

theorem GF.idx32 (X : GF env st rs L g idx) : idx < 32 := by
  have := X.F.len
  have := X.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf X.hsi g X.hg
  omega

end

/-! ## The group after a write confined to one slot's region -/

theorem fmeta_cl (st : MallocngState) (gid idx : Nat) (i : Nat) :
    Q812Rq.fmeta { st with groups := st.groups.map (clG gid idx) } i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (clG gid idx)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ clG gid idx) = (fun x => x.groupId == i) := by
    funext x; unfold clG; simp only [Function.comp]; split <;> rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => unfold clG; simp only [Option.map_some]; split <;> rfl

theorem activeHead_cl (st : MallocngState) (gid idx : Nat) (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.map (clG gid idx) } sc = activeHeadMeta st sc := by
  have := fmeta_cl st gid idx
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (clG gid idx)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplF
/-!
# q812 `__libc_malloc_impl` (Brief N): the slot `enframe` writes

`enM` writes only bytes of the slot's region, keeps permissions and VM metadata (`Wrote`), and
leaves the slot laid out as the user slot of `req` bytes at offset `off` (`SlotRep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

/-- Byte `j` of a write of `x` at region byte `c`. -/
theorem rd_same {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c j : Nat} (hj : j < sz.bytes) (hc : c + sz.bytes ≤ Z) :
    (m.writeSized sz (tA G Z idx c) x).read8 (tA G Z idx (c + j)) = x.extractLsb' (8 * j) 8 := by
  have hb := wS_bytes sz
  have ne : ∀ k, k < sz.bytes → k ≠ j → tA G Z idx (c + j) ≠ tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk hkj => by rw [tA_add]; exact tA_ne hGb (by omega) (by omega) (by omega)
  have eq : ∀ k, k = j → tA G Z idx (c + j) = tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk => by rw [tA_add, hk]
  have e0 : tA G Z idx c + 0#64 = tA G Z idx c + BitVec.ofNat 64 0 := rfl
  have e1 : tA G Z idx c + 1#64 = tA G Z idx c + BitVec.ofNat 64 1 := rfl
  have e2 : tA G Z idx c + 2#64 = tA G Z idx c + BitVec.ofNat 64 2 := rfl
  have e3 : tA G Z idx c + 3#64 = tA G Z idx c + BitVec.ofNat 64 3 := rfl
  cases sz
  · simp only [MemWidth.bytes] at hj
    have : j = 0 := by omega
    subst this
    simp only [Mem.writeSized]
    rw [Q772.read8_write8, if_pos (by simp)]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write16, e0, e1]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write32, e0, e1, e2, e3]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 2 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 3 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · exact absurd rfl hsz

/-- A byte of the region after a write inside it. -/
theorem rd_gen {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c0 c : Nat} (hc0 : c0 + sz.bytes ≤ Z)
    (hc : c < Z) :
    (m.writeSized sz (tA G Z idx c0) x).read8 (tA G Z idx c) =
      if c0 ≤ c ∧ c < c0 + sz.bytes then x.extractLsb' (8 * (c - c0)) 8 else m.read8 (tA G Z idx c) := by
  split
  · rename_i h
    have e : c = c0 + (c - c0) := by omega
    conv => lhs; rw [e]
    exact rd_same hGb sz hsz x (by omega) hc0
  · rename_i h
    exact rd_wS_tA hGb sz x hc0 hc (by omega)

theorem rd_tM1 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM1 G Z idx off m).read8 (tA G Z idx c) =
      if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold tM1
  by_cases h0 : off = 0
  · simp [h0]
  rw [if_neg h0]
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | (obtain rfl : c = 1 := (by omega); decide)

theorem rd_tM2 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM2 G Z idx off m).read8 (tA G Z idx c) =
      if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if c = 16 * off + 1 then (BitVec.ofNat 64 idx).extractLsb' 0 8
      else m.read8 (tA G Z idx c) := by
  unfold tM2
  rw [rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (obtain rfl : c = 16 * off + 1 := (by omega); simp)

theorem rd_tM3 {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (tM3 G Z idx req off m).read8 (tA G Z idx c) =
      if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else m.read8 (tA G Z idx c) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  unfold tM3
  by_cases r0 : tRem Z req off = 0
  · rw [if_pos r0]; simp [r0]
  rw [if_neg r0]
  by_cases r4 : tRem Z req off ≤ 4
  · rw [if_pos r4, rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
    simp only [MemWidth.bytes]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | simp
  rw [if_neg r4]
  rw [rd_gen hGb .W32 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | skip

/-- A region byte after all of `enframe`'s writes. -/
theorem rd_enM {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      if c = 16 * off + 1 then (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req off) + idx)).extractLsb' 0 8
      else if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold enM tM4
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_tM3 hGb hfit hc, rd_tM2 hGb (by omega) hc, rd_tM1 hGb (by omega) hc]
  simp only [MemWidth.bytes]
  by_cases h : c = 16 * off + 1
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h, h]; simp
  · simp only [h, if_false, show ¬(16 * off + 1 ≤ c ∧ c < 16 * off + 1 + 1) by omega]

theorem rw_enM {m : Memory} {a : BitVec 64} (G : BitVec 64) (Z idx req off : Nat) (h : IsRw m a) :
    IsRw (enM G Z idx req off m) a := by
  have h1 : IsRw (tM1 G Z idx off m) a := by
    unfold tM1; split
    · exact h
    · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h))
  have h2 : IsRw (tM2 G Z idx off (tM1 G Z idx off m)) a := rw_wS _ _ _ (rw_wS _ _ _ h1)
  have h3 : IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) a := by
    unfold tM3; split
    · exact h2
    · split
      · exact rw_wS _ _ _ h2
      · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h2))
  unfold enM tM4; exact rw_wS _ _ _ h3

theorem tA_subN (G : BitVec 64) (S idx c d : Nat) (h : d ≤ c) :
    tA G S idx c - BitVec.ofNat 64 d = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem slot_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotAddr idx = tA G Z idx 4 := by
  unfold GroupDesc.slotAddr tA; rw [hG, hZ]; congr 2; omega

theorem wrote_wS {m : Memory} {G : BitVec 64} {Z idx : Nat} (sz : MemWidth) (hsz : sz ≠ .X64)
    (x : BitVec 64) {c0 : Nat} (hc0 : c0 + sz.bytes ≤ Z) (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (m.writeSized sz (tA G Z idx c0) x) := by
  have hin : Q772.InSet (RegA G Z idx) (tA G Z idx c0) sz.bytes :=
    fun i hi => ⟨c0 + i, by omega, (tA_add _ _ _ _ _)⟩
  have hn : Q772.RwN m (tA G Z idx c0) sz.bytes := rwN_tA hrw hc0
  cases sz
  · exact Q772.Wrote.w8 _ ⟨c0, by simp [MemWidth.bytes] at hc0; omega, rfl⟩ (hrw c0 (by simp [MemWidth.bytes] at hc0; omega))
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact absurd rfl hsz

theorem wrote_enM {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (enM G Z idx req off m) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  have b8 : MemWidth.B8.bytes = 1 := rfl
  have h16 : MemWidth.H16.bytes = 2 := rfl
  have h32 : MemWidth.W32.bytes = 4 := rfl
  have w1 : Q772.Wrote (RegA G Z idx) m (tM1 G Z idx off m) ∧
      ∀ c, c < Z → IsRw (tM1 G Z idx off m) (tA G Z idx c) := by
    unfold tM1; split
    · exact ⟨Q772.Wrote.refl _ _, hrw⟩
    · refine ⟨((wrote_wS .B8 (by decide) _ (by omega) hrw).trans
        (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ hrw))).trans
        (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ hrw))), ?_⟩
      exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ hrw))
  obtain ⟨w1, r1⟩ := w1
  have w2 : Q772.Wrote (RegA G Z idx) m (tM2 G Z idx off (tM1 G Z idx off m)) :=
    (w1.trans (wrote_wS .B8 (by decide) _ (by omega) r1)).trans
      (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ r1))
  have r2 : ∀ c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off m)) (tA G Z idx c) :=
    rr_wS _ _ _ (rr_wS _ _ _ r1)
  have w3 : Q772.Wrote (RegA G Z idx) m (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) ∧
      ∀ c, c < Z → IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) (tA G Z idx c) := by
    unfold tM3; split
    · exact ⟨w2, r2⟩
    · split
      · exact ⟨w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2), rr_wS _ _ _ r2⟩
      · refine ⟨((w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2)).trans
          (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ r2))).trans
          (wrote_wS .W32 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ r2))), ?_⟩
        exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ r2))
  obtain ⟨w3, r3⟩ := w3
  unfold enM tM4
  exact w3.trans (wrote_wS .B8 (by decide) _ (by omega) r3)

theorem regA_in {g : GroupDesc} {idx : Nat} {a : BitVec 64} (h : RegA g.groupAddr g.stride idx a) :
    Q812Rq.InReg g idx a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨12 + idx * g.stride + c, by omega, by omega, rfl⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplQ
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed state `claimSlot`

`claimSlot st gPos idx` (in the `map clG` form `clS`) differs from `st` only in one group's
`avail_mask`: every region, the user blocks, the physical bytes and the counts are the same, so
`MSep`, `MAbs`, `MAnon`, `AvailInReserve`, `RegionsMapped`, `MetaAccounted`, `FlightOk` and
`MStart` carry over both ways.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

section
variable {gid idx : Nat} {x : GroupDesc}

theorem clG_id : (clG gid idx x).groupId = x.groupId := by unfold clG; split <;> rfl
theorem clG_addr : (clG gid idx x).groupAddr = x.groupAddr := by unfold clG; split <;> rfl
theorem clG_mp : (clG gid idx x).mapPages = x.mapPages := by unfold clG; split <;> rfl
theorem clG_meta : (clG gid idx x).metaAddr = x.metaAddr := by unfold clG; split <;> rfl
theorem clG_slots : (clG gid idx x).slots = x.slots := by unfold clG; split <;> rfl
theorem clG_stride : (clG gid idx x).stride = x.stride := by unfold clG; split <;> rfl
theorem clG_slotAddr (i : Nat) : (clG gid idx x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [clG_addr, clG_stride]
end

theorem mem_cl {st : MallocngState} {gid idx : Nat} {y : GroupDesc} (hy : y ∈ (clS st gid idx).groups) :
    ∃ x ∈ st.groups, clG gid idx x = y := List.mem_map.1 hy

theorem cl_mem {st : MallocngState} {gid idx : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    clG gid idx x ∈ (clS st gid idx).groups := List.mem_map_of_mem hx

theorem top_cl {st : MallocngState} {gid idx : Nat} {a : BitVec 64} :
    InTopGroup (clS st gid idx) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp, clG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, cl_mem hx, by rw [clG_mp]; exact h1, by rw [clG_mp, clG_addr]; exact h2⟩

theorem reg_cl {st : MallocngState} {gid idx : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (clS st gid idx) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_cl]; exact Iff.rfl

theorem msep_cl {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx : Nat} :
    MSep env (clS st gid idx) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (cl_mem hx1) _ (cl_mem hx2) (by rw [clG_mp]; exact p1) (by rw [clG_mp]; exact p2)
      (by rw [clG_id, clG_id]; exact hid) a (by rw [clG_mp, clG_addr]; exact r1)
    rw [clG_mp, clG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_cl hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_cl hy2
    rw [clG_mp] at p1 p2; rw [clG_id, clG_id] at hid; rw [clG_mp, clG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_cl (st : MallocngState) (gid idx : Nat) : userBlocks (clS st gid idx) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  congr 1; funext x
  unfold Q812Rq.UB; rw [clG_slots]
  congr 1; funext y
  rcases y with ⟨sl, i⟩
  cases sl <;> simp only [clG_slotAddr]

theorem mabs_cl {st : MallocngState} {gid idx : Nat} {L : Live} :
    MAbs (clS st gid idx) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_cl]

theorem manon_cl {s : State} {st : MallocngState} {gid idx : Nat} :
    MAnon s (clS st gid idx) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (cl_mem hx) (by rw [clG_mp]; exact hm) i (by rw [clG_mp]; exact hi)
    rwa [clG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp] at hm hi; rw [clG_addr]
    exact h x hx hm i hi

theorem len_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.length = st.groups.length := by
  unfold clS; simp

theorem metas_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold clS; rw [List.map_map]; exact List.map_congr_left (fun x _ => clG_meta)

theorem flight_cl {st : MallocngState} {gid idx : Nat} {fl : List (BitVec 64)} :
    FlightOk (clS st gid idx) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_cl]; exact Iff.rfl

theorem mstart_cl {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid idx : Nat} :
    MStart env L (clS st gid idx) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its claimed state with the same memory facts, apart from `MRep`. -/
theorem mbody_cl {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid idx : Nat} :
    MBody env L (clS st gid idx) rs fl s ↔
      MRep s (clS st gid idx) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_cl, mabs_cl, mstart_cl, manon_cl, flight_cl, len_cl]
  exact Iff.rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplR
/-!
# q812 `__libc_malloc_impl` (Brief N): the slotted path's post

From the claimed state (`MBody` of `claimSlot st gPos idx`, after the inline claim or
`alloc_slot`), the commit `cmS` of the slot as `req` bytes at offset `off`, with `enframe`'s
writes: `MInvZ_v3` for `L ++ [(p, req)]` with the request's costs taken from the credits, and
`FreshBlock` for `p`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

theorem stride16 (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

/-- The first header byte of a free slot is zero. -/
theorem free_z {m : Memory} {g : GroupDesc} (hg : GroupRep m g) {idx : Nat}
    (hidx : idx < g.slots.length) {h : Option (BitVec 8 × BitVec 16)} (hs : g.slots[idx] = .free h) :
    m.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
  have hr := hg.2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hr
  have e : g.slotAddr idx - 4#64 = tA g.groupAddr g.stride idx 0 := by
    rw [slot_tA rfl rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      tA_subN _ _ _ _ _ (by omega)]
  cases h with
  | none =>
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this
  | some p =>
    obtain ⟨b3, o16⟩ := p
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplO
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot to the stop

`finishM`: at `0x100c8f8`, with a slot `idx` of group `g` claimed in the pure state `st'` (the
`ClaimOk` facts, `MBody` of `claimSlot st' gPos idx`, `MGrow` from the entry), the frame intact,
the two runs agreeing outside the output secrets, and the footprint facts from the entry: the tail
runs to the return and `QM` holds there.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

section
variable {gid idx : Nat} {x : GroupDesc}
theorem clG_li : (clG gid idx x).lastIdx = x.lastIdx := by unfold clG; split <;> rfl
theorem clG_fr : (clG gid idx x).freeable = x.freeable := by unfold clG; split <;> rfl
theorem clG_sc : (clG gid idx x).sc = x.sc := by unfold clG; split <;> rfl
end

theorem rd16_congr {m m' : Memory} {a : BitVec 64} (h0 : m'.read8 a = m.read8 a)
    (h1 : m'.read8 (a + 1#64) = m.read8 (a + 1#64)) : m'.read16 a = m.read16 a := by
  unfold Mem.read16; simp only [BitVec.add_zero, h0, h1]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplK
/-!
# q812 `__libc_malloc_impl` (Brief N): the call to `alloc_slot`

`slotPath`: at `0x100ca50` (`w19 = sc`, the frame written), `x1 = req`, `w0 = sc`, `bl alloc_slot`
under `ml2_allocSlotOk` (its budgets from `ml2_physRoom`/`ml2_vaRoom` at the entry), then
`postSlot` and `finishM` to the stop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

/-! ## State congruences -/

theorem ahm_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {sc : Nat} (hh : (st.activeRings.getD sc []).head? = some g.groupId) :
    activeHeadMeta st sc = g.metaAddr := by
  unfold activeHeadMeta; rw [hh]; dsimp only
  cases hf : st.groups.find? (fun x => x.groupId == g.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf g hg; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have : x = g := nodup_map_inj (si_ids hsi) hx hg (by simpa using he)
    rw [this]

end Q812CI
end

section
-- module Solutions.Q851L.Q851.AllocSlot_A
/-!
# q812 `alloc_slot` (Brief T): the call's context and its stop

* `SPre`, `SPost`: the contract's pre- and postcondition (`ml2_allocSlotOk_v2`);
* `SC`: what both runs have at the entry;
* `QS`: the stop condition `ctCallOut_of_treach` asks;
* `CS k env d`: the contract restricted to `slotDepth sc ≤ d` (the induction's statement);
* `finalS`: `QS` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sec (c : SC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.2.2.1
theorem SC.s0 (c : SC env p s) : ¬ p.sec.regs 0 := (c.pre false).2.2.2.2.2.2.1
theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_B
/-!
# q812 `alloc_slot` (Brief T): the prologue and the first dispatch, `0x100be24`–`0x100be5c`

`stp x29, x30, [sp, #-0x60]!; mov x29, sp; stp x23, x24, [sp, #0x30]; sxtw x23, w0;
stp x21, x22, [sp, #0x20]; adrp x22, ctx; add x3, x22, #0x218; stp x25, x26, [sp, #0x40];
mov x25, x1; add x1, x23, #0xa; mov x21, x23; ldr x2, [x3, x1, lsl #3]; cbz x2; ldr w0, [x2, #0x18];
cbnz w0` and, for an empty ring, `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`.

* `aM`, `aM2`: the frame after the prologue (and after the lazy saves of `x19`, `x20`, `x27`, `x28`);
* `aR`: the registers after the prologue;
* `mxA`: the context words and the head group's masks at any memory that only wrote the frame;
* `proRun`: the run from the entry to the three continuations (`0x100c02c` fast claim,
  `0x100be60` empty avail mask, `0x100c0a4` `alloc_group` with an empty ring).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sp96 (c : SC env p s) : 0x60 ≤ (s false).sp.toNat := by
  have := (c.stk false).1; unfold allocSlotStack at this; omega

theorem SC.aBn (c : SC env p s) : (aB (s false).sp).toNat = (s false).sp.toNat - 0x60 :=
  toNat_subc _ 0x60 c.sp96 (by decide) (by decide)

/-- The frame lies in the stack below the entry `sp`. -/
theorem SC.faStk (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    stackBelow p.stackLo (s b).sp a := by
  obtain ⟨c', hc', rfl⟩ := h
  have h1 := (c.stk false).1; unfold allocSlotStack at h1
  have h2 := c.aBn
  unfold stackBelow; rw [c.sp b, toNat_add_ofNat _ _ (by omega)]; omega

theorem SC.faRw (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    IsRw (s b).mem a := ((c.stk b).2.2 a (c.faStk b h)).1

theorem SC.faOth (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    env.others a ∧ ¬ InImage a :=
  ⟨(c.sec b).2.2 a (c.faStk b h), ((c.stk b).2.2 a (c.faStk b h)).2⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA7
/-!
# q812 `alloc_slot` (Brief T): the group's slot count, medium classes `0x100c118`–`0x100c154`

`cnt = med_cnt_tab[sc & 3]` (`and w1, w21, #3; adr x0, med_cnt_tab; ldrb w20, [x0, w1, sxtw]`),
halved while even and `usage < 4 * cnt` (`loopU`, `0x100c12c`–`0x100c13c`), then while
`size * cnt > 0xfffff` (`loopS`, `0x100c148`–`0x100c154`).

`grpD_of hK : GrpD k env NI`; with `grpS_of`, `grpM_of`: `grpM_of_K hK : GrpM k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem mT_b : ∀ i, i < 4 → 0 < (scriptElfAt (0x558 + i)).toNat ∧ (scriptElfAt (0x558 + i)).toNat ≤ 32 := by
  decide

theorem hvU_le (u : Nat) : ∀ n c, hvU u n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem hvS_le (size : Nat) : ∀ n c, hvS size n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if 0xfffff < size * c then hvS size n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

theorem sT_le : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sT sc i ≤ 32 := by decide

theorem cntOf_le (sc u : Nat) (hsc : sc < 48) : cntOf sc u ≤ 32 := by
  unfold cntOf
  split
  · unfold cS
    have := sT_le sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have h1 := hvS_le (sizeClassUnits sc * 16) 6 (hvU u 6 (mT sc))
    have h2 := hvU_le u 6 (mT sc)
    have h3 : mT sc ≤ 32 := (mT_b (sc % 4) (by omega)).2
    omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA10
/-!
# q812 `alloc_slot` (Brief T): the arithmetic of the nested call

When the nested group is taken (`size * c2 + 16 ≤ 2048`, `GrpNst`/`GrpNC`), the count is at least 2,
and the inner call's class `j = sizeToClassFromQ (units * c2)` and request `size * c2 + 12` satisfy
the inner precondition's arithmetic: `sc < j < 48`, `sc < 24`, `req' + 4 ≤ sizeClassStride j`,
`slotDepth j < slotDepth sc` and `allocSlotStack j + 96 ≤ allocSlotStack sc`
(`nest_arith`, brute force over `sc < 48`, `c ≤ 32`).

The `bl alloc_slot` at `0x100c50c`: `GrpIn` (at the inner entry `0x100be24`, `x30 = 0x100c510`),
`grpNC_of hI : GrpNC`, `grpPre_of_MI hk hP hI : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem hvU_pos (u : Nat) : ∀ n c, 1 ≤ c → 1 ≤ hvU u n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c)
    split
    · next h => exact ih _ (by omega)
    · exact hc

theorem hvS_pos (size : Nat) (hs : size ≤ 0xfffff) : ∀ n c, 1 ≤ c → 1 ≤ hvS size n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if 0xfffff < size * c then hvS size n (c / 2) else c)
    split
    · next h =>
      apply ih
      rcases Nat.lt_or_ge c 2 with h2 | h2
      · have e : c = 1 := by omega
        subst e; omega
      · omega
    · exact hc

theorem sT_pos : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → 1 ≤ sT sc i := by decide

theorem cntOf_pos (sc u : Nat) (hsc : sc < 48) : 1 ≤ cntOf sc u := by
  unfold cntOf
  split
  · unfold cS
    have := sT_pos sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have hu := Q812C.units_le sc hsc
    apply hvS_pos _ (by omega)
    apply hvU_pos
    exact (mT_b (sc % 4) (by omega)).1

/-- On the nested path the count is between 2 and 32. -/
theorem c2_nest (sc u : Nat) (hsc : sc < 48) (h : sizeClassUnits sc * 16 * c2 sc u + 16 ≤ 2048) :
    2 ≤ c2 sc u ∧ c2 sc u ≤ 32 := by
  have h1 := cntOf_pos sc u hsc
  have h2 := cntOf_le sc u hsc
  have hu := Q812C.units_le sc hsc
  unfold c2 at h ⊢
  by_cases hc : cntOf sc u = 1 ∧ sizeClassUnits sc * 16 + 16 ≤ 2048
  · rw [if_pos hc]; omega
  · rw [if_neg hc] at h ⊢
    refine ⟨?_, h2⟩
    rcases Nat.lt_or_ge (cntOf sc u) 2 with h3 | h3
    · have e : cntOf sc u = 1 := by omega
      rw [e] at h
      exact absurd ⟨e, by omega⟩ hc
    · exact h3

theorem nest_all : (List.range 48).all (fun sc => (List.range 33).all (fun c => nestOk sc c)) = true := by
  decide +kernel

theorem nest_tab (sc c : Nat) (hsc : sc < 48) (hc : c ≤ 32) (h2 : 2 ≤ c)
    (h : sizeClassUnits sc * 16 * c + 16 ≤ 2048) :
    sc < sizeToClassFromQ (sizeClassUnits sc * c) ∧ sizeToClassFromQ (sizeClassUnits sc * c) < 48 ∧
      sc < 24 ∧
      16 * (sizeClassUnits sc * c) + 12 + 4 ≤ sizeClassStride (sizeToClassFromQ (sizeClassUnits sc * c)) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 nest_all sc (List.mem_range.2 hsc)) c
    (List.mem_range.2 (by omega))
  simp only [nestOk, decide_eq_true_eq] at this
  exact this h2 h

/-- The inner call's arithmetic on the nested path (`j` the inner class, `size * c2 + 12` the
inner request). -/
theorem nest_arith (sc u : Nat) (hsc : sc < 48) (h : sizeClassUnits sc * 16 * c2 sc u + 16 ≤ 2048) :
    sc < sizeToClassFromQ (sizeClassUnits sc * c2 sc u) ∧
      sizeToClassFromQ (sizeClassUnits sc * c2 sc u) < 48 ∧ sc < 24 ∧
      16 * (sizeClassUnits sc * c2 sc u) + 12 + 4 ≤
        sizeClassStride (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) ∧
      slotDepth (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) < slotDepth sc ∧
      allocSlotStack (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) + 96 ≤ allocSlotStack sc := by
  obtain ⟨a, b⟩ := c2_nest sc u hsc h
  obtain ⟨t1, t2, t3, t4⟩ := nest_tab sc (c2 sc u) hsc b a h
  refine ⟨t1, t2, t3, t4, ?_, ?_⟩
  · unfold slotDepth; omega
  · unfold allocSlotStack slotDepth; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP26
/-!
# q812 `alloc_slot` (Brief T): from the recursive call's return to the nested path's data

`NestPostX`'s hypotheses unpacked:
- `nestEntry`: the state at `0x100c510` as an `SV` (pc = the outer `bl`'s return, sp = the outer
  frame base `aB (s false).sp`), `x0 = idx` (the inner result), and the callee-saved registers
  carried from the outer state before the call (`KR4`: `x19` = alloc_meta's `meta`, `x20 = x28 =`
  the slot count, `x25` = the inner class, `x21..x29` otherwise those of alloc_meta's return).
- `claim_facts`: the inner call's `ClaimOk` as the parent-group data of `NL`.
- `inner_flight`: the inner call's `MBody` (on the claimed state) gives `FlightOk w.st fl`;
  `cm_facts`: the in-flight `meta` (alloc_meta's result, last of `p'.fl`) meets `NL`'s `cm` fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The inner call's claim, unpacked. -/
theorem claim_facts {sc req : Nat} {st : MallocngState} {gPos idx : Nat} {s : State}
    (h : ClaimOk sc req st gPos idx s) :
    ∃ g, st.groups[gPos]? = some g ∧ g ∈ st.groups ∧ g.sc = sc ∧ idx < g.slots.length ∧
      (∃ h, g.slots[idx]? = some (.free h)) ∧ g.availMask.getLsbD idx = true ∧
      req + 4 ≤ g.stride ∧ MExtraExcept st g.groupId ∧
      (st.activeRings.getD sc []).head? = some g.groupId := by
  obtain ⟨g, hg, hsc, hhd, ⟨hh, hs⟩, hb, hr, hx, -⟩ := h
  have hl : idx < g.slots.length := by
    rcases Nat.lt_or_ge idx g.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hs; cases hs
  exact ⟨g, hg, List.mem_of_getElem? hg, hsc, hl, ⟨hh, hs⟩, hb, hr, hx, hhd⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP37
/-!
# q812 `alloc_slot` (Brief T): the nested path's ring and `meta_area` facts across the inner call

From the outer data `V4.K.NIvK` (with `GSK`), the inner call `NestCall` and its `Ext`:
- `ring_sc_empty`: ring `p.sc` of the inner output is empty (`GS.emp`, alloc_meta keeps the rings,
  the inner call keeps the rings below its class `p'.sc > p.sc`): `NL.hring`;
- `rings_below`: the rings below `p.sc` at the inner entry are `p.st`'s (`GSK.keep`, alloc_meta);
- `groups_grow`: `p.st.groups.length ≤ p'.st.groups.length`;
- `meta_kept`: no `meta_area` page carved in the chain when `slotDepth p.sc` metas were ready
  (alloc_meta takes a ready one, so `slotDepth p'.sc` remain for the inner call): the `hma` of
  `ext_ni`.
Together with `ext_ni` (NP25) these give the outer call's `Ext`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} {w : MOut}

/-- The facts of `NIvK` used here. -/
theorem nivk_facts (hni : V4.K.NIvK env p s p' T) :
    ∃ (X : MallocngState) (w0 : MOut),
      X.metaAreas = p.st.metaAreas ∧ X.freeMetaRing = p.st.freeMetaRing ∧
      X.availMetaCount = p.st.availMetaCount ∧ X.groups.length = p.st.groups.length ∧
      X.activeRings.getD p.sc [] = [] ∧
      (∀ c, c ≠ p.sc → X.activeRings.getD c [] = p.st.activeRings.getD c []) ∧
      101 * X.metaAreas.length = X.groups.length + X.freeMetaRing.length + X.availMetaCount + p.fl.length ∧
      w0.st.groups = X.groups ∧ w0.st.activeRings = X.activeRings ∧
      101 * w0.st.metaAreas.length =
        X.groups.length + w0.st.freeMetaRing.length + w0.st.availMetaCount + (p.fl.length + 1) ∧
      X.metaAreas.length ≤ w0.st.metaAreas.length ∧
      (X.metaAreas.length < w0.st.metaAreas.length →
        101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1)) ∧
      p'.st = w0.st := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have A := (P.post false).2.2
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have hgm : X.metaAreas = p.st.metaAreas ∧ X.freeMetaRing = p.st.freeMetaRing ∧
      X.availMetaCount = p.st.availMetaCount ∧ X.groups.length = p.st.groups.length := by
    subst hX; exact ⟨rfl, rfl, rfl, by simp [Q812NF.stM]⟩
  have hg := A.2.2.2.2.2.2.1
  have mg := A.2.2.2.2.1
  refine ⟨X, w0, hgm.1, hgm.2.1, hgm.2.2.1, hgm.2.2.2, G.emp, G.keep, ?_, hg.1, hg.2.1, ?_, mg.2.2.2.1, ?_, e4⟩
  · exact (G.body false).2.2.2.2.2.2.2.2.2.1
  · have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this
  · intro h; have := mg.2.2.2.2.2.1 h
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this

theorem ring_sc_empty (hni : V4.K.NIvK env p s p' T) (hlt : p.sc < p'.sc) (hx : Ext p' w) :
    w.st.activeRings.getD p.sc [] = [] := by
  obtain ⟨X, w0, -, -, -, -, he0, -, -, -, hr, -, -, -, he⟩ := nivk_facts hni
  rw [hx.1 p.sc hlt, he, hr, he0]

theorem sc_lt_inner (c : SC env p s) (hni : V4.K.NIvK env p s p' T) : p.sc < p'.sc := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  rw [e1]; exact (nest_arith p.sc _ c.sc48 h').1

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP39
/-!
# q812 `alloc_slot` (Brief T): the parent group's `meta` and `ctx` reads for `NestMem`

`parentFacts`: for a group `g` of a represented pure state (`CtxRep`, `meta->mem` and the flags
word of `GroupRep`, `RoData`),
at the head of ring `j = g.sc < 48`: `ctx.active[j] = g.metaAddr` (`NestMem.hA`),
`ctx.mmap_counter` (`hC`), the flags word, byte and half-word at `meta + 0x20` (`hF`, `hr8`, `hr16`,
values `Q812C.zF`, `zF8`, `zF16`), the `size_classes` read (`ht`, value `zU`), `meta->mem`
(`hG`), and the inlined `get_stride` value: `strN (zF g) (zF8 g) (zU g) = g.stride` (`eZ`).
These are the `nestPre` fields of `NestMem` on the recursive call's return memory, with
`g` the group of the inner call's claim (`ClaimOk`: head of ring `p'.sc`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem parentFacts {m : Memory} {st : MallocngState} {g : GroupDesc} (hsi : StateInv st)
    (hctx : CtxRep m st) (gMem : U64At m (g.metaAddr + 16#64) g.groupAddr)
    (gFl : U64At m (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
    (hro : Q812C.RoData m) (hg : g ∈ st.groups) {j : Nat}
    (hj : j < 48) (hgsc : g.sc = j) (hhd : (st.activeRings.getD j []).head? = some g.groupId)
    (hmp : g.mapPages ≤ 264) :
    U64At m (aAd j) g.metaAddr ∧
    U32At m (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 st.mmapCounter) ∧
    U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) ∧
    (m.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧ m.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
    (m.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧ m.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
    (m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) = Q812C.zU g ∧
      m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
    U64At m (g.metaAddr + 0x10#64) g.groupAddr ∧
    Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, hli32, _, hfre, _⟩ := hwf
  have hFl : U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) := gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := Q812C.u64_low hFl
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := by
    unfold Q812C.zF; rw [hfre]; exact Q812C.toNat_pack _ _ _ (by omega)
  have hsc48 : g.sc < 48 := by omega
  have hF16 : (Q812C.zF16 g).toNat = (Q812C.zF g).toNat % 65536 := Q812C.f16_toNat _
  have hsc : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := by
    unfold Q812C.zF8; simp [BitVec.extractLsb'_toNat]
  have hmp' : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; have := (Q812C.units_le _ hsc48).2; omega
  refine ⟨?_, hctx.2.2.1, hFl, ⟨rF8, cF8⟩, ⟨rF16, cF16⟩, ?_, gMem, ?_⟩
  · have := hctx.2.2.2.2.2.2.2.2.2.2.2.1 j hj
    rw [Q812CI.ahm_eq hsi hg hhd] at this
    exact this
  · rw [hsc]; exact Q812C.table_read hro hsc48
  · unfold Q812Re.strN; rw [hmp', hli8, hU]
    unfold GroupDesc.stride groupStride
    rw [if_pos hsc48]
    by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
    · rw [if_pos hc, if_pos (by simp; omega)]
    · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP40
/-!
# q812 `alloc_slot` (Brief T): the parent slot's facts for `nestEnframe`

`slotFacts`: for the slot `idx` the inner call claimed in group `g` (`Q812CI.GF`, the claimed
state `clS st g.groupId idx` represented): its first header byte is zero (`NestMem.hz`), its bytes
are read-write (`hrw`), the stride is a multiple of 16 and at most 264 pages (`hZ16`, `hZ`, `hrem`),
the slot lies inside the address space (`hGb`) and away from `meta->mem` (`hMT`). As in
`Q812CI.finishM` (malloc's claim) for the same `enframe`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in free_z top_cl cl_mem clG clG_slots clG_addr clG_stride clS stride16)

theorem slotFacts {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) (hsc : g.sc < 48) (hmp : g.mapPages ≤ 264) :
    s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8 ∧
    (∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c)) ∧
    g.stride % 16 = 0 ∧ g.stride ≤ 264 * 4096 ∧
    g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 ∧
    (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
      tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hrl := X.reg_lt
  have hbd := F.bound
  have hreg : ∀ c', c' < g.stride → Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c') :=
    fun c' hc => regA_in ⟨c', hc, rfl⟩
  obtain ⟨h, hs'⟩ := X.hfree
  refine ⟨?_, fun c' hc => Q812Rq.rw_top hrep (top_cl.2 (X.top (hreg c' hc))), stride16 g, ?_, by omega,
    fun c' hc y hy e => X.noMeta (hreg c' hc) ?_⟩
  · have hgr : GroupRep s.mem (clG g.groupId idx g) := hrep.2.2.2.1 _ (cl_mem X.hg)
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact X.hidx
    have := free_z hgr hidx' (h := h) (by simp only [clG_slots]; exact hs')
    rwa [clG_addr, clG_stride] at this
  · have := F.top
    unfold GroupDesc.stride groupStride at *
    rw [if_pos hsc] at *
    split
    · omega
    · have : ∀ c', c' < 48 → sizeClassStride c' ≤ 264 * 4096 := by decide
      exact this _ hsc
  · rw [← e, BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 y = BitVec.ofNat 64 (16 + y) by
      apply BitVec.eq_of_toNat_eq; simp]
    exact Q812Rq.metaIn X.hsi X.hg (by omega)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP41
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `nestPre`/`nestEnframe` fields from the inner `SPost`

- `ctx_uncl`: `CtxRep` of the claimed state gives `CtxRep` of the state (`activeHead_cl`).
- `innerRep`: the inner call's `SPost` unpacked: its group `g` (`ClaimOk`), `Q812CI.GF` for the
  claimed slot, `MRep` of the claimed state, `CtxRep`, `meta->mem` and the flags word, `FlightOk`.
- **`nestPreMem`**: on the return memory of the recursive call, every `NestMem` field read by
  `nestPre` and `nestEnframe` that depends on the pure state only (`hidx`, `hro`, `hC`, `hA`,
  `hr8`, `hr16`, `hF`, `ht`, `hG`, `hz`, `hrw`, `hZ16`, `hZ`, `hrem`, `hGb`, `hMT`, `eZ`), with
  `MT = g.metaAddr`, `F = zF g`, `F8 = zF8 g`, `F16 = zF16 g`, `U' = zU g`, `G = g.groupAddr`,
  `Z = g.stride`, `Cw = w.st.mmapCounter`. Left for `NestBridge`: `hb3`/`hh` (the slot's header
  bytes, equal in both runs), `hreq` (`16 * size_classes[j] ≤ g.stride`: `g` not trimmed, as `j < 27`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA clG clS cl_mem clG_meta clG_addr clG_li clG_fr clG_sc clG_mp)

theorem ctx_uncl {m : Memory} {st : MallocngState} {gid idx : Nat} (h : CtxRep m (clS st gid idx)) :
    CtxRep m st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, fun sc hsc => ?_, c13, c14, c15, c16, c17, c18,
    c19, c20⟩
  have := c12 sc hsc
  rwa [show clS st gid idx = { st with groups := st.groups.map (clG gid idx) } from rfl,
    Q812CI.activeHead_cl] at this

/-- The inner call's postcondition, unpacked. -/
theorem innerRep {env : HeapEnv} {p' : MArgs} {w : MOut} {s₀ s : State} (h : SPost env p' w s₀ s) :
    ∃ g, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧
      (w.st.activeRings.getD p'.sc []).head? = some g.groupId ∧
      p'.req + 4 ≤ g.stride ∧ MExtraExcept w.st g.groupId ∧ g.availMask.getLsbD w.idx = true ∧
      GF env w.st w.rs p'.L g w.idx ∧ MRep s (clS w.st g.groupId w.idx) ∧ CtxRep s.mem w.st ∧
      U64At s.mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At s.mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∧
      FlightOk w.st p'.fl := by
  obtain ⟨-, -, hsi, -, hB, -, hc⟩ := h
  obtain ⟨g, hgp, hg, hsc, hidx, ⟨hh, hs⟩, hbit, hreq, hx, hhd⟩ := claim_facts hc
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  obtain ⟨hrep, hsep, habs, -, -, -, -, -, -, -, hfl, -⟩ := Q812CI.mbody_cl.1 hB
  have hs' : g.slots[w.idx] = .free hh := by
    rw [List.getElem?_eq_getElem hidx] at hs; exact Option.some.inj hs
  have X : GF env w.st w.rs p'.L g w.idx := ⟨hsi, hsep, habs, hg, hidx, ⟨hh, hs'⟩⟩
  have hgr : GroupRep s.mem (clG g.groupId w.idx g) := hrep.2.2.2.1 _ (cl_mem hg)
  refine ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep, ctx_uncl hrep.1, ?_, ?_, hfl⟩
  · have := hgr.2.2.1; rwa [clG_meta, clG_addr] at this
  · have := hgr.2.2.2.2.2.1; rwa [clG_meta, clG_li, clG_fr, clG_sc, clG_mp] at this

/-- The pure-state fields of `NestMem` read by `nestPre` and `nestEnframe`, on the return memory. -/
theorem nestPreMem {env : HeapEnv} {p' : MArgs} {w : MOut} {T U : Bool → State}
    (h4 : ∀ b, SPost env p' w (T b) (U b)) (hld : ∀ b, ImageLoaded (U b)) (hj : p'.sc < 48) :
    ∃ g : GroupDesc, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧ MExtraExcept w.st g.groupId ∧
      GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧ p'.req + 4 ≤ g.stride ∧
      w.idx < 32 ∧
      (∀ b, Q812C.RoData (U b).mem) ∧
      (∀ b, U32At (U b).mem (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 w.st.mmapCounter)) ∧
      (∀ b, U64At (U b).mem (aAd p'.sc) g.metaAddr) ∧
      (∀ b, (U b).mem.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
      (∀ b, (U b).mem.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x20#64) (Q812C.zF g)) ∧
      (∀ b, (U b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) =
          Q812C.zU g ∧
        (U b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x10#64) g.groupAddr) ∧
      (∀ b, (U b).mem.read8 (tA g.groupAddr g.stride w.idx 0) = 0#8) ∧
      (∀ b c, c < g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c)) ∧
      g.stride % 16 = 0 ∧ g.stride < 2 ^ 60 ∧ (∀ n, g.stride - 4 - n < 2 ^ 31) ∧
      g.groupAddr.toNat + 12 + w.idx * g.stride + g.stride < 2 ^ 64 ∧
      (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
        tA g.groupAddr g.stride w.idx c) ∧
      g.stride = Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) := by
  obtain ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep0, hctx0, gM0, gF0, hfl⟩ := innerRep (h4 false)
  have hg := X.hg
  have hsc48 : g.sc < 48 := by omega
  have hmp : g.mapPages ≤ 264 := hx.2.2.1 g hg hsc48
  -- the same group in both runs (the pure state is shared)
  have R : ∀ b, MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st ∧
      U64At (U b).mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At (U b).mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) := by
    intro b
    obtain ⟨g', hgp', -, -, -, -, -, -, hrep, hctx, gM, gF, -⟩ := innerRep (h4 b)
    rw [hgp] at hgp'
    cases hgp'
    exact ⟨hrep, hctx, gM, gF⟩
  have P := fun b => parentFacts X.hsi (R b).2.1 (R b).2.2.1 (R b).2.2.2
    (Q812C.roData_of_loaded (hld b)) hg hj hsc hhd hmp
  have S := fun b => slotFacts X (R b).1 hsc48 hmp
  refine ⟨g, hgp, hsc, hx, X, hfl, hreq, X.idx32, fun b => Q812C.roData_of_loaded (hld b),
    fun b => (P b).2.1, fun b => (P b).1, fun b => (P b).2.2.2.1, fun b => (P b).2.2.2.2.1,
    fun b => (P b).2.2.1, fun b => (P b).2.2.2.2.2.1, fun b => (P b).2.2.2.2.2.2.1, fun b => (S b).1,
    fun b => (S b).2.1, (S false).2.2.1, by have := (S false).2.2.2.1; omega,
    fun n => by have := (S false).2.2.2.1; omega, (S false).2.2.2.2.1, (S false).2.2.2.2.2,
    ((P false).2.2.2.2.2.2.2).symm⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP42
/-!
# q812 `alloc_slot` (Brief T): the parent slot is a whole class-size slot (`NestMem.hreq`)

`stc_small`: a nested group's class (`size * cnt + 16 ≤ 2048`, so `q < 128`) is below 27;
`stride_class`: a group of a class below 27 is not trimmed (`StateInv`'s last conjunct), so its
stride is the class size `16 * size_classes[sc]`; `inner_lt27`: the inner class of the nested path
is below 27. Hence `enframe`'s `n = 16 * size_classes[j] - 4` fits the parent slot: `hreq_nest`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem stc_small : ∀ q, q < 128 → sizeToClassFromQ q < 27 := by
  decide +kernel

theorem stride_class {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (hsc : g.sc < 27) : g.stride = 16 * sizeClassUnits g.sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c28⟩ := hsi
  have h3 := c28.2.2.1 g hg (by omega)
  unfold GroupDesc.stride groupStride
  rw [if_pos (show g.sc < 48 by omega)]
  split
  · rename_i hc
    exfalso
    simp at hc
    have := h3 hc.1 hc.2
    omega
  · unfold sizeClassStride UNIT; omega

theorem inner_lt27 {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} (c : SC env p s)
    (hni : V4.K.NIvK env p s p' T) : p'.sc < 27 := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  rw [e1]
  apply stc_small
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  have : sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat * 16 + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm]; exact h'
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP43
/-!
# q812 `alloc_slot` (Brief T): the parent slot's header bytes agree in both runs (`hb3`, `hh`)

`slot_pub`: no byte of the slot the inner call claimed is a secret of the inner call's output
(`mSecOut p'`): the inner secrets are the outer caller's (live blocks or `others`) and stack bytes
below the outer entry `sp` (`others` by `MSecPre`), and the slot is neither live nor `others`.
`nest_b3h`: the slot's header byte 1 and half-word 2 read the same in both runs (`LowEq` at the
recursive call's return), so `NestMem.hb3`/`hh` hold with the `false` run's values.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in tA_add)

section
variable {env : HeapEnv} {p p' : MArgs} {s T : Bool → State}

theorem slot_pub (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx : Nat}
    (X : GF env st rs p'.L g idx) {a : BitVec 64} (ha : Q812Rq.InReg g idx a) :
    ¬ (mSecOut p' (fun i => i = 0#5) (T false)).mem a := by
  obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have hnl : ¬ InLive p.L a := e6 ▸ X.live ha
  have hno : ¬ env.others a := (X.sep ha).1
  have hstk : ∀ sp : BitVec 64, sp.toNat ≤ (s false).sp.toNat → ¬ stackBelow p.stackLo sp a :=
    fun sp hsp h => hno ((c.sec false).2.2 a ⟨h.1, by have := h.2; omega⟩)
  obtain ⟨v0, hv0, -⟩ := hT0 false
  have h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat := by rw [hv0.sp, c.aBn]; omega
  have h1sp : (T false).sp.toNat ≤ (s false).sp.toNat := Nat.le_of_lt (N.spl false)
  intro hm
  unfold mSecOut Arm64Ct.Secrets.afterCall at hm
  simp only [e8, e3, V4.K.secN2, pA, mSecOut, Arm64Ct.Secrets.afterCall] at hm
  rcases hm with ((h | h) | h) | h
  · rcases (c.sec false).1 a h with h' | h'
    · exact hnl h'
    · exact hno h'
  · exact hstk _ (Nat.le_refl _) h
  · exact hstk _ h0sp h
  · exact hstk _ h1sp h

theorem nest_b3h (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    {U : Bool → State} (h3 : Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true))
    {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx : Nat}
    (X : GF env st rs p'.L g idx) (hs3 : 3 < g.stride) :
    ∀ b, (U b).mem.read8 (tA g.groupAddr g.stride idx 1) = (U false).mem.read8 (tA g.groupAddr g.stride idx 1) ∧
      (U b).mem.read16 (tA g.groupAddr g.stride idx 2) = (U false).mem.read16 (tA g.groupAddr g.stride idx 2) := by
  have hlo := h3.2.2.2.2.2.2.1
  have hp : ∀ i, i < g.stride → (U true).mem.read8 (tA g.groupAddr g.stride idx i) =
      (U false).mem.read8 (tA g.groupAddr g.stride idx i) := fun i hi =>
    (hlo _ (slot_pub c N hni X (regA_in ⟨i, hi, rfl⟩))).symm
  intro b
  cases b
  · exact ⟨rfl, rfl⟩
  · refine ⟨hp 1 (by omega), Q812CI.rd16_congr (hp 2 (by omega)) ?_⟩
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, tA_add]
    exact hp 3 hs3

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP44
/-!
# q812 `alloc_slot` (Brief T): alloc_meta's `meta` across the recursive call

The nested group's `meta` `mA` (alloc_meta's result, the last `meta` in flight `p'.fl`) is in no
call's footprint while in flight:
- `flight_frame`: a byte of a `meta` slot in flight keeps its permission, VM metadata and value
  across a call with `MCallPost` (it is in a `meta_area` page: not static, image, stack or `errno`);
- `bytes_keep`: `BytesAt` across such a frame;
- **`nestMeta`**: at the recursive call's return, in both runs, `x19 = mA`, `p'.fl = p.fl ++ [mA]`,
  `mA->prev = mA->next = 0` (alloc_meta's post), its 40 bytes read-write.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- A byte of a `meta` slot in flight lies in a `meta_area` page (copy of `Q812AS.flight_meta`). -/
theorem fl_meta {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {a : BitVec 64} (h : InFlight fl a) : InMetaArea st a := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 f hf
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  refine ⟨ma, hma, ?_⟩
  unfold InRange at hr ⊢
  rw [toNat_add_ofNat _ _ (by omega)] at hr
  omega

/-- A `meta_area` byte is read-write (copy of `Q812NF.meta_rw'`). -/
theorem ma_rw {m : Memory} {X : MallocngState} (h : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma)
    {a : BitVec 64} (ha : InMetaArea X a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

/-- `errno` lies in the image (copy of `Q812C.errno_image`). -/
theorem errno_img {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem flight_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    (hc : MCallPost env L st rs fl lo s₀ s) (hsi : StateInv st) (hsep : MSep env st rs)
    (hfl : FlightOk st fl) (hrep : ∀ ma ∈ st.metaAreas, MetaAreaRep s₀.mem st.secret ma)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a) {a : BitVec 64}
    (ha : InFlight fl a) :
    s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a ∧ s.mem.read8 a = s₀.mem.read8 a := by
  have hm := fl_meta hsi hfl ha
  have hs := hsep.1 a (Or.inr (Or.inl hm))
  apply hc.2.1 a
  rintro (⟨-, -, hf⟩ | h | ⟨hn, -⟩ | h | h)
  · exact hf ha
  · exact hs.2.2.2 (heapStatic_image h)
  · have := (ma_rw hrep hm).1; rw [this] at hn; cases hn
  · exact hs.2.2.1 (hstk a h)
  · exact hs.2.2.2 (errno_img h)

theorem bytes_keep {m₀ m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m₀ a bs)
    (hk : ∀ i, i < bs.length → m.perm (a + BitVec.ofNat 64 i) = m₀.perm (a + BitVec.ofNat 64 i) ∧
      m.vmMeta (a + BitVec.ofNat 64 i) = m₀.vmMeta (a + BitVec.ofNat 64 i) ∧
      m.read8 (a + BitVec.ofNat 64 i) = m₀.read8 (a + BitVec.ofNat 64 i)) : BytesAt m a bs := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hk i hi
  exact ⟨Q772.isRw_congr ⟨h1, h2⟩ (h i hi).1, h3.trans (h i hi).2⟩

/-- The bytes of a `meta` slot in flight are in flight. -/
theorem inFlight_of {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {m : BitVec 64} (hm : m ∈ fl) {i : Nat} (hi : i < 40) : InFlight fl (m + BitVec.ofNat 64 i) := by
  refine ⟨m, hm, ?_⟩
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 m hm
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  have h1 : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
    toNat_add_ofNat _ _ (by omega)
  have h2 : (ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 i).toNat =
      ma.base.toNat + (24 + 40 * k) + i := by
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
  unfold InRange
  rw [h2, h1]
  omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

/-- alloc_meta's `meta` at the recursive call's return. -/
theorem nestMeta (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) :
    ∃ mA : BitVec 64, p'.fl = p.fl ++ [mA] ∧ (∀ b, (U b).regs.read 19#5 = mA) ∧
      (∀ b, U64At (U b).mem mA 0#64 ∧ U64At (U b).mem (mA + 8#64) 0#64) ∧
      (∀ b i, i < 40 → IsRw (U b).mem (mA + BitVec.ofNat 64 i)) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have hns : ¬ (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T0 false)).regs 0#5 := by
    intro h
    simp [mSecOut, Arm64Ct.Secrets.afterCall, pA] at h
    exact c.s0 h
  have hUa : ∀ b, (Ua b).regs.read 0#5 = (Ua false).regs.read 0#5 := fun b => by
    cases b
    · rfl
    · exact (P.low.1 0#5 hns).symm
  have hmem : (Ua false).regs.read 0#5 ∈ p'.fl := by
    rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- the frame of the inner call, at `T b` (memory of alloc_meta's return)
  have K : ∀ b i, i < 40 →
      (U b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) := by
    intro b i hi
    obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hTm : (T b).mem = (Ua b).mem := hv.mem
    rw [← hTm]
    exact flight_frame (h4 b).2.2.1 (N.pre b).1 hB.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hB.1.2.1
      (N.pre b).2.2.2.2.2.1.2.2 (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi)
  refine ⟨(Ua false).regs.read 0#5, e7, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩
  · obtain ⟨v, hv, hk, h30, -⟩ := hV b
    obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 b).2.2.1.1
    rw [a4 19#5 (by decide) (by decide), hv.regs 19#5, hk.1, ← hUa b]; rfl
  · have A := (P.post b).2.2
    have z0 : U64At (Ua b).mem ((Ua b).regs.read 0#5) 0#64 := A.2.2.2.2.2.2.2.1
    have z8 : U64At (Ua b).mem ((Ua b).regs.read 0#5 + 8#64) 0#64 := A.2.2.2.2.2.2.2.2.1
    rw [hUa b] at z0 z8
    refine ⟨bytes_keep z0 (fun i hi => K b i (by simp [leBytes64] at hi; omega)),
      bytes_keep z8 (fun i hi => ?_)⟩
    have e : (Ua false).regs.read 0#5 + 8#64 + BitVec.ofNat 64 i =
        (Ua false).regs.read 0#5 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact K b (8 + i) (by simp [leBytes64] at hi; omega)
  · obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hrw := ma_rw hB.1.2.1 (fl_meta (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1
      (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi))
    obtain ⟨k1, k2, -⟩ := K b i hi
    rw [← hv.mem] at k1 k2
    exact Q772.isRw_congr ⟨k1, k2⟩ hrw

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP45
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s separation fields (`hAm`, `hBs`, `dMB`, `dMC`, `dBC`, `hdj`)

The child group's `meta` `mA` is a `meta` slot in flight (its 40 bytes lie in a `meta_area` page),
the child group's header `P` is 16 bytes inside the parent's claimed slot (a group mapping), and
`ctx` (`[mallocCtxAddr, +0x398)`) is in the image. `MSep` keeps `meta_area` pages, group mappings
and the image apart, and every allocator byte below `2^48`:
- `meta_byte`, `slot_byte`: the facts for one byte;
- **`nestDisj`**: the six fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in tA_add)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live} {g : GroupDesc}
  {idx : Nat}

theorem meta_byte (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {i : Nat} (hi : i < 40) :
    InMetaArea st (mA + BitVec.ofNat 64 i) ∧ (mA + BitVec.ofNat 64 i).toNat < 2 ^ 48 ∧
      ¬ InImage (mA + BitVec.ofNat 64 i) := by
  have hma := fl_meta X.hsi hfl (inFlight_of X.hsi hfl hm hi)
  have := X.hsep.1 _ (Or.inr (Or.inl hma))
  exact ⟨hma, this.2.1, this.2.2.2⟩

theorem meta_lt (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) : mA.toNat < 2 ^ 48 := by
  have := (meta_byte X hfl hm (i := 0) (by omega)).2.1
  simpa using this

theorem meta_toNat (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) (i : Nat) (hi : i < 2 ^ 16) :
    (mA + BitVec.ofNat 64 i).toNat = mA.toNat + i :=
  toNat_add_ofNat _ _ (by have := meta_lt X hfl hm; omega)

theorem slot_byte (X : GF env st rs L g idx) {c : Nat} (hc : c < g.stride) :
    ¬ InMetaArea st (tA g.groupAddr g.stride idx c) ∧ (tA g.groupAddr g.stride idx c).toNat < 2 ^ 48 ∧
      ¬ InImage (tA g.groupAddr g.stride idx c) ∧
      (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) := by
  have ha : Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c) := regA_in ⟨c, hc, rfl⟩
  have := X.hsep.1 _ (Or.inl (X.top ha))
  refine ⟨X.noMeta ha, this.2.1, this.2.2.2, X.toNat ?_⟩
  have := X.reg_lt; omega

theorem img_lo {a : BitVec 64} (h : ¬ InImage a) : a.toNat < 0x1000000 ∨ 0x1012000 ≤ a.toNat := by
  unfold InImage InRange at h
  have e : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e] at h; omega

theorem ctx_toNat : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl

theorem tA_m3 (G : BitVec 64) (S idx o : Nat) (ho : 3 ≤ o) :
    tA G S idx o + 0xfffffffffffffffd#64 = tA G S idx (o - 3) := by
  have e := tA_add G S idx (o - 3) 3
  rw [Nat.sub_add_cancel ho] at e
  rw [← e, BitVec.add_assoc]
  have : BitVec.ofNat 64 3 + 0xfffffffffffffffd#64 = 0#64 := by decide
  rw [this, BitVec.add_zero]

theorem nestDisj (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {o : Nat} (ho : o + 16 ≤ g.stride) (ho3 : 3 ≤ o) :
    mA.toNat + 64 < 2 ^ 64 ∧ (tA g.groupAddr g.stride idx o).toNat + 16 < 2 ^ 64 ∧
    (mA.toNat + 40 ≤ (tA g.groupAddr g.stride idx o).toNat ∨
      (tA g.groupAddr g.stride idx o).toNat + 16 ≤ mA.toNat) ∧
    (mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat) ∧
    ((tA g.groupAddr g.stride idx o).toNat + 16 ≤ mallocCtxAddr.toNat ∨
      mallocCtxAddr.toNat + 0x398 ≤ (tA g.groupAddr g.stride idx o).toNat) ∧
    (∀ j, j < 8 → tA g.groupAddr g.stride idx o + 0xfffffffffffffffd#64 ≠
      mA + 0x20#64 + BitVec.ofNat 64 j) := by
  have hA := meta_lt X hfl hm
  have S0 := slot_byte X (c := o) (by omega)
  have S15 := slot_byte X (c := o + 15) (by omega)
  have M39 := meta_byte X hfl hm (i := 39) (by omega)
  have M0 := meta_byte X hfl hm (i := 0) (by omega)
  rw [meta_toNat X hfl hm 39 (by omega)] at M39
  have i0 := img_lo M0.2.2
  rw [meta_toNat X hfl hm 0 (by omega)] at i0
  have i39 := img_lo M39.2.2
  have j0 := img_lo S0.2.2.1
  have j15 := img_lo S15.2.2.1
  rw [S0.2.2.2] at j0 ⊢; rw [S15.2.2.2] at j15
  rw [ctx_toNat]
  refine ⟨by omega, by have := S0.2.1; rw [S0.2.2.2] at this; omega, ?_, by omega, by omega, ?_⟩
  · -- a common byte would be a `meta_area` byte of the slot
    by_cases k1 : mA.toNat + 40 ≤ g.groupAddr.toNat + (12 + idx * g.stride + o)
    · exact Or.inl k1
    by_cases k2 : g.groupAddr.toNat + (12 + idx * g.stride + o) + 16 ≤ mA.toNat
    · exact Or.inr k2
    exfalso
    by_cases h1 : g.groupAddr.toNat + (12 + idx * g.stride + o) ≤ mA.toNat
    · -- `mA` is a byte of `P`'s 16
      have d : mA.toNat - (g.groupAddr.toNat + (12 + idx * g.stride + o)) < 16 := by omega
      have S := slot_byte X (c := o + (mA.toNat - (g.groupAddr.toNat + (12 + idx * g.stride + o))))
        (by omega)
      apply S.1
      have e : tA g.groupAddr g.stride idx (o + (mA.toNat - (g.groupAddr.toNat + (12 + idx * g.stride + o)))) =
          mA + BitVec.ofNat 64 0 := by
        apply BitVec.eq_of_toNat_eq; rw [S.2.2.2, meta_toNat X hfl hm 0 (by omega)]; omega
      rw [e]; exact M0.1
    · have d : g.groupAddr.toNat + (12 + idx * g.stride + o) - mA.toNat < 40 := by omega
      have M := meta_byte X hfl hm (i := g.groupAddr.toNat + (12 + idx * g.stride + o) - mA.toNat) d
      apply S0.1
      have e : tA g.groupAddr g.stride idx o =
          mA + BitVec.ofNat 64 (g.groupAddr.toNat + (12 + idx * g.stride + o) - mA.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [S0.2.2.2, meta_toNat X hfl hm _ (by omega)]; omega
      rw [e]; exact M.1
  · intro j hj he
    rw [tA_m3 _ _ _ _ ho3] at he
    have S := slot_byte X (c := o - 3) (by omega)
    apply S.1
    rw [he, BitVec.add_assoc, show (0x20#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (32 + j) by
      rw [BitVec.ofNat_add]]
    exact (meta_byte X hfl hm (i := 32 + j) (by omega)).1

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP46
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s read-write fields through `nestRun`'s writes

Every write of `enframe` (`enM`), the tag (`mN1`), the child slot headers (`mLp`) and `segB`
(`mB`) keeps every byte's read-write state (`rw_wS`). So the fields `hrb`, `hrA`, `hrB`, `hnx'`
follow from the parent slot's bytes and `mA`'s 40 bytes being read-write on the return memory
(`nestPreMem`'s `hrw`, `nestMeta`); `hr` and `hfr` from the same on their bytes (`rw_nest`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (tA tA_add rw_wS rw_enM enM)

theorem rw_mLp {M : Memory} {a st c : BitVec 64} (h : IsRw M c) : ∀ i, IsRw (mLp M a st i) c
  | 0 => h
  | i + 1 => rw_wS _ _ _ (rw_mLp h i)

theorem rw_mN1 {m : Memory} {c : BitVec 64} (mA FM P : BitVec 64) (hb : BitVec 8) (h : IsRw m c) :
    IsRw (mN1 m mA FM P hb) c := by
  unfold mN1; exact rw_wS _ _ _ (rw_wS _ _ _ h)

/-- Copy of `Q812AS.rw_mB` (`AllocSlot_GM4`, not imported here). -/
theorem rw_mB' {m : Memory} {a : BitVec 64} (mA x : BitVec 64) (sc : Nat) (u x28 a1 c2 : BitVec 64)
    (hb : BitVec 8) (H : BitVec 16) (h : IsRw m a) : IsRw (mB m mA x sc u x28 a1 c2 hb H) a := by
  unfold mB mB6
  repeat (first | exact h | apply rw_wS)

/-- A read-write byte stays read-write through `nestRun`'s writes up to `mLp`. -/
theorem rw_nestL {m : Memory} {c : BitVec 64} (G : BitVec 64) (Z idx n off : Nat) (mA FM P st : BitVec 64)
    (hb : BitVec 8) (k : Nat) (h : IsRw m c) :
    IsRw (mLp (mN1 (enM G Z idx n off m) mA FM P hb) (P + 0xc#64) st k) c :=
  rw_mLp (rw_mN1 _ _ _ _ (rw_enM _ _ _ _ _ h)) k

/-- ... and through `segB`. -/
theorem rw_nest {m : Memory} {c : BitVec 64} (G : BitVec 64) (Z idx n off : Nat) (mA FM P st : BitVec 64)
    (hb : BitVec 8) (k sc : Nat) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8) (H : BitVec 16)
    (h : IsRw m c) :
    IsRw (mB (mLp (mN1 (enM G Z idx n off m) mA FM P hb) (P + 0xc#64) st k) mA P sc u x28 a1 c2 hb2 H) c :=
  rw_mB' _ _ _ _ _ _ _ _ _ (rw_nestL G Z idx n off mA FM P st hb k h)

theorem nestRw {m : Memory} {G mA : BitVec 64} {Z idx o : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hS : ∀ c, c < Z → IsRw m (tA G Z idx c)) (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i))
    (ho3 : 3 ≤ o) (ho : o + 16 ≤ Z) (n off : Nat) (FM st : BitVec 64) (hb : BitVec 8) (k sc : Nat)
    (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8) (H : BitVec 16) :
    Q772.RwN (enM G Z idx n off m) (tA G Z idx o + 0xfffffffffffffffd#64) 1 ∧
    (∀ i, i < 40 → IsRw (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
      (tA G Z idx o + 0xc#64) st k) (mA + BitVec.ofNat 64 i)) ∧
    (∀ i, i < 16 → IsRw (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
      (tA G Z idx o + 0xc#64) st k) (tA G Z idx o + BitVec.ofNat 64 i)) ∧
    Q772.RwN (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) (tA G Z idx o + 0xc#64) st k)
      mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) (mA + 8#64) 8 := by
  refine ⟨fun i hi => ?_, fun i hi => rw_nestL _ _ _ _ _ _ _ _ _ _ _ (hM i hi),
    fun i hi => ?_, fun i hi => ?_⟩
  · have : i = 0 := by omega
    subst this
    rw [tA_m3 _ _ _ _ ho3, BitVec.add_zero]
    exact rw_enM _ _ _ _ _ (hS _ (by omega))
  · rw [show tA G Z idx o + BitVec.ofNat 64 i = tA G Z idx (o + i) from tA_add _ _ _ _ _]
    exact rw_nestL _ _ _ _ _ _ _ _ _ _ _ (hS (o + i) (by omega))
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
      rw [BitVec.ofNat_add]]
    exact rw_nest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hM _ (by omega))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP47
/-!
# q812 `alloc_slot` (Brief T): the nested count (`NestMem.hc1`, `hcnt`)

`nestCnt`: a count `cnt ≤ 127` that `x20` holds at the recursive call's return (both runs) is the
nested path's count `c2 sc usage` (`x20 = c2` there, by `KR4`; `BitVec.ofNat 64` is injective
below `2^64`), so `2 ≤ cnt ≤ 32` (`c2_nest`), and the inner request and class are
`16 * (size * cnt) + 12` and `sizeToClassFromQ (size * cnt)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestCnt (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) :
    1 ≤ cnt ∧ cnt + 1 < 2 ^ 31 ∧ 2 ≤ cnt ∧ cnt ≤ 32 ∧
      p'.req = 16 * (sizeClassUnits p.sc * cnt) + 12 ∧
      p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * cnt) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, -⟩ := hni
  obtain ⟨v, hv, hk, h30, -⟩ := hV false
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 false).2.2.1.1
  obtain ⟨k19, k20, -⟩ := hk
  have hx : (U false).regs.read 20#5 = BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) := by
    rw [(a4 20#5 (by decide) (by decide)).trans (hv.regs 20#5), k20]
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨b1, b2⟩ := c2_nest p.sc _ c.sc48 h'
  have he : cnt = c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat := by
    have := congrArg BitVec.toNat ((h20 false).symm.trans hx)
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst he
  exact ⟨by omega, by omega, b1, b2, e2, e1⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP48
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `hhb` and `hFM` through `enframe`

- `off_fit`: `enframe`'s offset fits: `16 * off + 4 + n ≤ Z` and `off < 256`.
- `hhb_nest`: the byte `enframe` writes last (`P - 3`, header byte 1 at `16 * off + 1`) reads
  `(32 * ibHdrTag5 rem + idx)`'s low byte, the same value in both runs (`NestMem.hhb`).
- `bytes_wrote`: bytes outside a written region keep their `BytesAt`.
- `fm_nest`: a word at `mA + 0x20` (a `meta` in flight) is not touched by `enframe` (`NestMem.hFM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tOff tOff0 tOff_le tRem tA_add enM rd_enM RegA wrote_enM)

theorem off_fit (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) {Z n : Nat} (hreq : n + 4 ≤ Z) :
    16 * tO B3 H16 C Z n + 4 + n ≤ Z ∧ tO B3 H16 C Z n < 256 := by
  have h0 : tOff0 B3 H16 C < 256 := by unfold tOff0; split <;> omega
  have := tOff_le _ ((Z - n - 4) / 16) h0
  unfold tO; omega

theorem hhb_nest {m : Memory} {G : BitVec 64} {Z idx n off : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + n ≤ Z) :
    (enM G Z idx n off m).read8 (tA G Z idx (4 + 16 * off) + 0xfffffffffffffffd#64) =
      (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z n off) + idx)).extractLsb' 0 8 := by
  rw [tA_m3 _ _ _ _ (by omega), show 4 + 16 * off - 3 = 16 * off + 1 by omega,
    rd_enM hGb hfit (by omega), if_pos rfl]

theorem bytes_wrote {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') {a : BitVec 64}
    {bs : List (BitVec 8)} (h : BytesAt m a bs) (hn : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i)) :
    BytesAt m' a bs :=
  bytes_keep h fun i hi => ⟨W.perm _, W.vm _, W.rd _ (hn i hi)⟩

theorem fm_nest {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {m : Memory} {n off : Nat} (hfit : 16 * off + 4 + n ≤ g.stride)
    (hn : 1 ≤ n) (hrw : ∀ c, c < g.stride → IsRw m (tA g.groupAddr g.stride idx c)) {FM : BitVec 64}
    (h : U64At m (mA + 0x20#64) FM) : U64At (enM g.groupAddr g.stride idx n off m) (mA + 0x20#64) FM := by
  refine bytes_wrote (wrote_enM hfit hn hrw) h fun i hi => ?_
  simp [leBytes64] at hi
  rintro ⟨c, hc, he⟩
  apply (slot_byte X hc).1
  rw [← he, BitVec.add_assoc, show (0x20#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (32 + i) by
    rw [BitVec.ofNat_add]]
  exact (meta_byte X hfl hm (i := 32 + i) (by omega)).1

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP49
/-!
# q812 `alloc_slot` (Brief T): `meta` slots in flight read the same in both runs (`NestMem.hFM`)

- `meta_pub`: a `meta_area` byte of the inner output state is no secret of `alloc_meta`'s output
  (`mSecOut (pA ..)`): secrets are the outer caller's (live or `others`) and stack bytes below the
  entry `sp` (`others`), and a `meta_area` byte is neither live (`meta_noLive`) nor `others` (`MSep`).
- `fl_same`: the bytes of every `meta` slot in flight (`p'.fl`) agree in both runs at the recursive
  call's return: the call's frame keeps them (`flight_frame`), and `alloc_meta`'s `LowEq` covers them.
- **`nestFM`**: hence one word `FM` at `mA + 0x20` in both runs (`NestMem.hFM` with `fm_nest`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- Copy of `Q812AM3.or8`. -/
theorem or8' (x : Nat) (y : BitVec 8) : x <<< 8 ||| y.toNat = x * 256 + y.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Copy of `Q812AM3.u64_rd`. -/
theorem u64_rd' (m : Memory) (a : BitVec 64) (h : Q772.RwN m a 8) : U64At m a (m.read64 a) := by
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨h i hi8, ?_⟩
  have b0 := (m.read8 (a + 0#64)).isLt
  have b1 := (m.read8 (a + 1#64)).isLt
  have b2 := (m.read8 (a + 2#64)).isLt
  have b3 := (m.read8 (a + 3#64)).isLt
  have b4 := (m.read8 (a + 4#64)).isLt
  have b5 := (m.read8 (a + 5#64)).isLt
  have b6 := (m.read8 (a + 6#64)).isLt
  have b7 := (m.read8 (a + 7#64)).isLt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [leBytes64, Mem.read64, BitVec.extractLsb'_toNat, BitVec.toNat_append, or8',
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.shiftRight_eq_div_pow]
    omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem meta_pub (c : SC env p s) {X : MallocngState} {T0 : Bool → State}
    (h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat) {a : BitVec 64} (hnl : ¬ InLive p.L a)
    (hno : ¬ env.others a) :
    ¬ (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T0 false)).mem a := by
  have hstk : ∀ sp : BitVec 64, sp.toNat ≤ (s false).sp.toNat → ¬ stackBelow p.stackLo sp a :=
    fun sp hsp h => hno ((c.sec false).2.2 a ⟨h.1, by have := h.2; omega⟩)
  intro hm
  simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall] at hm
  rcases hm with (h | h) | h
  · rcases (c.sec false).1 a h with h' | h'
    · exact hnl h'
    · exact hno h'
  · exact hstk _ (Nat.le_refl _) h
  · exact hstk _ h0sp h

theorem fl_same (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    {mA : BitVec 64} (hm : mA ∈ p'.fl) {i : Nat} (hi : i < 40) (b : Bool) :
    (U b).mem.read8 (mA + BitVec.ofNat 64 i) = (U false).mem.read8 (mA + BitVec.ofNat 64 i) := by
  obtain ⟨g, -, -, -, -, -, -, X, -, -, -, -, hfl⟩ := innerRep (h4 false).2.2
  obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have hma : InMetaArea w.st (mA + BitVec.ofNat 64 i) := fl_meta X.hsi hfl (inFlight_of X.hsi hfl hm hi)
  have hno : ¬ env.others (mA + BitVec.ofNat 64 i) := (X.hsep.1 _ (Or.inr (Or.inl hma))).2.2.1
  have hnl : ¬ InLive p.L (mA + BitVec.ofNat 64 i) := e6 ▸ meta_noLive X.hsi X.hsep X.habs hma
  obtain ⟨v0, hv0, -⟩ := hT0 false
  have h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat := by rw [hv0.sp, c.aBn]; omega
  have hlow := P.low.2.2.2.2.2.2.1 _ (meta_pub c h0sp hnl hno)
  have K : ∀ b, (U b).mem.read8 (mA + BitVec.ofNat 64 i) = (Ua b).mem.read8 (mA + BitVec.ofNat 64 i) := by
    intro b
    obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hTm : (T b).mem = (Ua b).mem := hv.mem
    rw [← hTm]
    exact (flight_frame (h4 b).2.2.1 (N.pre b).1 hB.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hB.1.2.1
      (N.pre b).2.2.2.2.2.1.2.2 (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hm hi)).2.2
  cases b
  · rfl
  · rw [K true, K false, hlow]

theorem nestFM (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    {mA : BitVec 64} (hm : mA ∈ p'.fl) (hrw : ∀ b i, i < 40 → IsRw (U b).mem (mA + BitVec.ofNat 64 i)) :
    ∃ FM : BitVec 64, ∀ b, U64At (U b).mem (mA + 0x20#64) FM := by
  have e : ∀ j, mA + 0x20#64 + BitVec.ofNat 64 j = mA + BitVec.ofNat 64 (32 + j) := fun j => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hU := u64_rd' (U false).mem (mA + 0x20#64) (fun j hj => by rw [e]; exact hrw false _ (by omega))
  refine ⟨(U false).mem.read64 (mA + 0x20#64), fun b j hj => ?_⟩
  have hj8 : j < 8 := by simpa [leBytes64] using hj
  refine ⟨by rw [e]; exact hrw b _ (by omega), ?_⟩
  rw [← (hU j hj).2, e]
  exact fl_same c N hni h4 hm (by omega) b

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP50
/-!
# q812 `alloc_slot` (Brief T): the child's last slot header (`NestMem.hr`)

musl's `alloc_group` writes `p[UNIT + i*size - 4] = 0` for `i ≤ cnt`; for `i = cnt` this is the
child group's last 4 bytes, and when `size_classes[j] = size * cnt + 1` (and `off = 0`) it is the
byte just past the parent slot: `tA G Z idx Z`, the next slot's header (or the group's trailing
4 bytes). It is still in a group mapping:
- `ext_top`: every byte of a group's slots *with* the trailing 4 bytes,
  `[groupAddr, groupAddr + 16 + (lastIdx + 1) * stride)`, lies in a group mapping (`InTopGroup`):
  for a nested group this range lies in its parent's slot (`16 * off + nestedBytes + 4 ≤ stride`),
  for a mapped group `16 + (lastIdx + 1) * stride ≤ mapPages * 4096` (`GFacts.top`);
- `slotZ_rw`: the bytes `tA G Z idx c`, `c ≤ Z`, are read-write;
- **`hr_nest`**: `NestMem.hr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM rw_enM)

theorem ext_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n →
      InRange g.groupAddr (16 + (g.lastIdx + 1) * g.stride) a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    have F := gfacts (si_wf hsi g hg)
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      have hc := hp
      obtain ⟨hpm, -, hmp0, hdep, idx, hidx, off, hs, hb, haddr⟩ := hc
      have h1 := slotAddr_toNat hsi hpm hidx off (by omega)
      rw [← haddr] at h1
      have Fp := gfacts (si_wf hsi p hpm)
      have hm := mul_succ_le (S := p.stride) (show idx < p.lastIdx + 1 by have := Fp.len; omega)
      have hfp : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
      have := F.fp
      apply ih p hpm (by omega)
      unfold InRange at ha ⊢
      omega
    · have := F.top (by omega)
      have hfp : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [show 0 < g.mapPages by omega]
      exact ⟨g, hg, by omega, by unfold InRange at ha ⊢; omega⟩

theorem slotZ_rw {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) {c : Nat} (hc : c ≤ g.stride) :
    IsRw s.mem (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  apply Q812Rq.rw_top hrep
  apply top_cl.2
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem st_addr (G : BitVec 64) (Z idx o i S : Nat) :
    tA G Z idx o + 0xc#64 + BitVec.ofNat 64 i * BitVec.ofNat 64 S = tA G Z idx (o + 12 + i * S) := by
  rw [BitVec.ofNat_mul_ofNat, show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, tA_add, tA_add]

theorem hr_nest {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) {o cnt S : Nat} (hfit : o + 12 + cnt * S ≤ g.stride)
    (n off : Nat) :
    ∀ i, i ≤ cnt → Q772.RwN (enM g.groupAddr g.stride idx n off s.mem)
      (tA g.groupAddr g.stride idx o + 0xc#64 + BitVec.ofNat 64 i * BitVec.ofNat 64 S) 1 := by
  intro i hi j hj
  have : j = 0 := by omega
  subst this
  rw [BitVec.add_zero, st_addr]
  apply rw_enM
  apply slotZ_rw X hrep
  have := Nat.mul_le_mul_right S hi
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP51
/-!
# q812 `alloc_slot` (Brief T): the write footprint of `nestRun`'s stores

`nestRun` stores into (`Wrote`):
- `enM`, the tag byte `P - 3`, the child slot headers `mLp`, `segB`'s `P` and `P + 8`: bytes of the
  parent's slot or just past it, in a group mapping (`slot_top`);
- the child `meta` `mA`'s fields at `mA + 16 .. mA + 40` (`mN1`, `segB`);
- `ctx.usage[sc]` (`segB`, the set `WB`).
`WL` (through `mLp`) and `WB` (through `mB`) are these sets; `wrote_nestL`, **`wrote_nestB`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM rw_enM RegA wrote_enM rw_wS)

theorem addk (a : BitVec 64) (k i : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem wrote_gen {A : BitVec 64 → Prop} {m : Memory} (sz : MemWidth) {ea : BitVec 64} (x : BitVec 64)
    (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m ea sz.bytes) :
    Q772.Wrote A m (m.writeSized sz ea x) := by
  cases sz
  · have h0 := hin 0 (by decide)
    have r0 := hn 0 (by decide)
    rw [BitVec.add_zero] at h0 r0
    exact Q772.Wrote.w8 _ h0 r0
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact Q772.Wrote.w64 _ hin hn

/-- One more store, footprint and read-write state judged on the original memory. -/
theorem wrote_step {A : BitVec 64 → Prop} {m₀ m : Memory} (w : Q772.Wrote A m₀ m) (sz : MemWidth)
    {ea : BitVec 64} (x : BitVec 64) (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m₀ ea sz.bytes) :
    Q772.Wrote A m₀ (m.writeSized sz ea x) :=
  w.trans (wrote_gen sz x hin (w.rwN hn))

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem slot_top (X : GF env st rs L g idx) {c : Nat} (hc : c ≤ g.stride) :
    InTopGroup st (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem inset_slot (X : GF env st rs L g idx) (mA : BitVec 64) {c n : Nat} (hc : c + n ≤ g.stride + 1) :
    Q772.InSet (WL st mA) (tA g.groupAddr g.stride idx c) n := fun i hi => by
  rw [tA_add]; exact Or.inl (slot_top X (by omega))

theorem rwn_slot {m : Memory} {G : BitVec 64} {Z idx : Nat} (h : ∀ c, c ≤ Z → IsRw m (tA G Z idx c))
    {c n : Nat} (hc : c + n ≤ Z + 1) : Q772.RwN m (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact h _ (by omega)

theorem inset_meta (mA : BitVec 64) {k n : Nat} (hk : 16 ≤ k) (hkn : k + n ≤ 40) :
    Q772.InSet (WL st mA) (mA + BitVec.ofNat 64 k) n := fun i hi =>
  Or.inr ⟨k + i, by omega, by omega, addk mA k i⟩

theorem rwn_meta {m : Memory} {mA : BitVec 64} (h : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i))
    {k n : Nat} (hkn : k + n ≤ 40) : Q772.RwN m (mA + BitVec.ofNat 64 k) n := fun i hi => by
  rw [addk]; exact h _ (by omega)

theorem wrote_nestL (X : GF env st rs L g idx) {m : Memory}
    (hrw : ∀ c, c ≤ g.stride → IsRw m (tA g.groupAddr g.stride idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ g.stride) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ g.stride)
    (FM : BitVec 64) (hb : BitVec 8) :
    ∀ k, k ≤ cnt + 1 → Q772.Wrote (WL st mA) m
      (mLp (mN1 (enM g.groupAddr g.stride idx n off m) mA FM (tA g.groupAddr g.stride idx o) hb)
        (tA g.groupAddr g.stride idx o + 0xc#64) (BitVec.ofNat 64 S) k) := by
  have W1 : Q772.Wrote (WL st mA) m (enM g.groupAddr g.stride idx n off m) :=
    (wrote_enM hfit hn fun c hc => hrw c (by omega)).mono fun a ⟨c, hc, he⟩ =>
      Or.inl (he ▸ slot_top X (by omega))
  have W2 : Q772.Wrote (WL st mA) m (mN1 (enM g.groupAddr g.stride idx n off m) mA FM
      (tA g.groupAddr g.stride idx o) hb) := by
    unfold mN1
    have w := wrote_step W1 .X64 (FM &&& 4095#64) (inset_meta mA (k := 32) (by omega) (by decide))
      (rwn_meta hM (k := 32) (by decide))
    rw [tA_m3 _ _ _ _ ho3]
    exact wrote_step w .B8 _ (inset_slot X mA (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))
  intro k
  induction k with
  | zero => intro _; exact W2
  | succ k ih =>
    intro hk
    have hk' := Nat.mul_le_mul_right S (show k ≤ cnt by omega)
    rw [mLp, st_addr]
    exact wrote_step (ih (by omega)) .B8 _ (inset_slot X mA (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))

theorem wrote_nestB (X : GF env st rs L g idx) {m : Memory}
    (hrw : ∀ c, c ≤ g.stride → IsRw m (tA g.groupAddr g.stride idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU : Q772.RwN m (uAd sc) 8) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ g.stride) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ g.stride)
    (ho16 : o + 16 ≤ g.stride) (FM : BitVec 64) (hb : BitVec 8) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8)
    (H : BitVec 16) :
    Q772.Wrote (WB st mA sc) m
      (mB (mLp (mN1 (enM g.groupAddr g.stride idx n off m) mA FM (tA g.groupAddr g.stride idx o) hb)
        (tA g.groupAddr g.stride idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA
        (tA g.groupAddr g.stride idx o) sc u x28 a1 c2 hb2 H) := by
  have WLm := (wrote_nestL X hrw hM hfit hn ho3 ho FM hb (cnt + 1) (Nat.le_refl _)).mono
    (B := WB st mA sc) fun a h => Or.inl h
  have iM : ∀ k n, 16 ≤ k → k + n ≤ 40 → Q772.InSet (WB st mA sc) (mA + BitVec.ofNat 64 k) n :=
    fun k n h1 h2 i hi => Or.inl (inset_meta mA h1 h2 i hi)
  have iS : ∀ c n, c + n ≤ g.stride + 1 → Q772.InSet (WB st mA sc) (tA g.groupAddr g.stride idx c) n :=
    fun c n h i hi => Or.inl (inset_slot X mA h i hi)
  have iU : Q772.InSet (WB st mA sc) (uAd sc) 8 := fun i hi => Or.inr ⟨i, hi, rfl⟩
  unfold mB mB6
  have e8 : tA g.groupAddr g.stride idx o + 8#64 = tA g.groupAddr g.stride idx (o + 8) := tA_add _ _ _ _ _
  rw [e8]
  refine wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
    (wrote_step WLm .X64 _ iU hU) .W32 _ (iM 24 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .X64 _ (iM 16 8 (by omega) (by omega)) (rwn_meta hM (n := 8) (by omega)))
    .W32 _ (iM 28 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .X64 _ (iS o 8 (by omega)) (rwn_slot hrw (n := 8) (by omega)))
    .B8 _ (iS (o + 8) 1 (by omega)) (rwn_slot hrw (n := 1) (by omega)))
    .W32 _ (iM 24 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .H16 _ (iM 32 2 (by omega) (by omega)) (rwn_meta hM (n := 2) (by omega))

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP52
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s values kept through `nestRun`'s stores

Outside the footprints `WL`/`WB` (`AllocSlot_NP51`) the bytes keep their values:
- `nWL_img`: an image byte (`ctx`) is in no group mapping and no `meta` slot;
- `nWL_lo`: `mA`'s `prev`/`next` (`mA + 0 .. mA + 16`) are not written;
- `nWB_aAd`, `nWB_lo`: `ctx.active[sc]` and `mA + 0 .. 16` are not `ctx.usage[sc]` either.
**`nestVals`**: `NestMem.hnx` (`mA->next = 0` after `mLp`), `hu` (`ctx.usage[sc]` after `mLp`),
`hpv` (`mA->prev = 0` after `segB`), `hac` (`ctx.active[sc]` after `segB`) from the same words on the
return memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem img_of {a : BitVec 64} (h1 : 0x1000000 ≤ a.toNat) (h2 : a.toNat < 0x1012000) : InImage a := by
  unfold InImage InRange
  have e : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e]; omega

theorem uAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (uAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x1d0 + 8 * sc) + j := by
  unfold uAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

theorem aAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (aAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x50 + 8 * sc) + j := by
  unfold aAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

theorem nWL_img (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {a : BitVec 64} (ha : InImage a) : ¬ WL st mA a := by
  rintro (ht | ⟨j, h1, h2, rfl⟩)
  · exact (X.hsep.1 a (Or.inl ht)).2.2.2 ha
  · exact (meta_byte X hfl hm h2).2.2 ha

theorem nWL_lo (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {j : Nat} (hj : j < 16) : ¬ WL st mA (mA + BitVec.ofNat 64 j) := by
  rintro (ht | ⟨j', h1, h2, he⟩)
  · have hma := (meta_byte X hfl hm (i := j) (by omega)).1
    rcases X.hsep.2.2.2.2.2.1 _ hma with h | h
    · exact (X.hsep.2.2.1 _ ht).1 h
    · exact (X.hsep.2.2.1 _ ht).2 h
  · have := congrArg BitVec.toNat he
    rw [meta_toNat X hfl hm _ (by omega), meta_toNat X hfl hm _ (by omega)] at this
    omega

theorem nWB_aAd (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {i : Nat} (hi : i < 8) :
    ¬ WB st mA sc (aAd sc + BitVec.ofNat 64 i) := by
  have ht := aAd_toNat sc i hsc hi
  rintro (h | ⟨j, hj, he⟩)
  · exact nWL_img X hfl hm (img_of (by omega) (by omega)) h
  · have := congrArg BitVec.toNat he
    rw [ht, uAd_toNat sc j hsc hj] at this
    omega

theorem nWB_lo (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {j : Nat} (hj : j < 16) :
    ¬ WB st mA sc (mA + BitVec.ofNat 64 j) := by
  rintro (h | ⟨k, hk, he⟩)
  · exact nWL_lo X hfl hm hj h
  · have hi := (meta_byte X hfl hm (i := j) (by omega)).2.2
    apply hi
    rw [he]
    have := uAd_toNat sc k hsc hk
    exact img_of (by omega) (by omega)

theorem nestVals (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {m mL mB' : Memory}
    (WL' : Q772.Wrote (WL st mA) m mL) (WB' : Q772.Wrote (WB st mA sc) m mB')
    (z0 : U64At m mA 0#64) (z8 : U64At m (mA + 8#64) 0#64) {uv : BitVec 64}
    (hu : U64At m (uAd sc) uv) (hac : U64At m (aAd sc) 0#64) :
    U64At mL (mA + 8#64) 0#64 ∧ U64At mL (uAd sc) uv ∧ U64At mB' mA 0#64 ∧ U64At mB' (aAd sc) 0#64 := by
  have l8 : ∀ i, i < (leBytes64 0#64).length → i < 8 := fun i hi => by simpa [leBytes64] using hi
  refine ⟨bytes_wrote WL' z8 fun i hi => ?_, bytes_wrote WL' hu fun i hi => ?_,
    bytes_wrote WB' z0 fun i hi => ?_, bytes_wrote WB' hac fun i hi => ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addk]
    exact nWL_lo X hfl hm (by have := l8 i hi; omega)
  · have hi8 : i < 8 := by simpa [leBytes64] using hi
    have := uAd_toNat sc i hsc hi8
    exact nWL_img X hfl hm (img_of (by omega) (by omega))
  · have := nWB_lo X hfl hm hsc (j := i) (by have := l8 i hi; omega)
    exact this
  · exact nWB_aAd X hfl hm hsc (by have := l8 i hi; omega)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP53
/-!
# q812 `alloc_slot` (Brief T): the frame, `ctx.active[sc]`, and a half-word read

- `u16_rd'`: a read-write half-word is `BytesAt` its `read16` (for `NestMem.hH`).
- **`frame_rw`**: the outer frame `[B, B + 0x60)` is read-write at the recursive call's return:
  read-write at entry (`SC.faRw`), kept by the frame stores (`GS.wr`), and its permissions are
  kept by both calls (`PermKept env.others`: frame bytes are `others`). (`NestMem.hfr`.)
- `head0`: the outer class's ring is empty in the inner output state (`ring_sc_empty`), so
  `ctx.active[sc]` reads 0 there (`CtxRep`; `NestMem.hac`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem u16_rd' (m : Memory) (a : BitVec 64) (h : Q772.RwN m a 2) : BytesAt m a (leBytes16 (m.read16 a)) := by
  intro i hi
  have hi2 : i < 2 := by simpa [leBytes16] using hi
  refine ⟨h i hi2, ?_⟩
  have b0 := (m.read8 (a + 0#64)).isLt
  have b1 := (m.read8 (a + 1#64)).isLt
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [leBytes16, Mem.read16, BitVec.extractLsb'_toNat, BitVec.toNat_append, or8',
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.shiftRight_eq_div_pow]
    omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem frame_rw (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (b : Bool) {o : Nat} (ho : o < 0x60) : IsRw (U b).mem (aB (s false).sp + BitVec.ofNat 64 o) := by
  obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, -⟩ := hni
  have hFA : FA (aB (s false).sp) (aB (s false).sp + BitVec.ofNat 64 o) := ⟨o, ho, rfl⟩
  have ho' := (c.faOth b hFA).1
  have r1 : IsRw (M b) _ := (G.toGS.wr b).isRw (c.faRw b hFA)
  obtain ⟨v0, hv0, -⟩ := hT0 b
  rw [← hv0.mem] at r1
  have r2 : IsRw (Ua b).mem _ := Q772.isRw_congr ((P.post b).2.2.1.2.2.1 _ ho') r1
  obtain ⟨v, hv, -⟩ := hV b
  rw [← hv.mem] at r2
  exact Q772.isRw_congr ((h4 b).2.2.1.2.2.1 _ ho') r2

theorem head0 (hni : V4.K.NIvK env p s p' T) (hlt : p.sc < p'.sc) (hx : Ext p' w) :
    activeHeadMeta w.st p.sc = 0#64 := by
  unfold activeHeadMeta
  rw [ring_sc_empty hni hlt hx]
  rfl

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP54
/-!
# q812 `alloc_slot` (Brief T): `NestMem` at the recursive call's return (**`nestMem_ok`**)

Every field of `NestMem` (the memory and value hypotheses of `nestRun`), with the parameters:
the parent group `g` of the inner claim (`w.st.groups[w.gPos]`), `MT = g.metaAddr`,
`G = g.groupAddr`, `Z = g.stride`, the flags `zF`/`zF8`/`zF16`/`zU g`, `Cw` the `mmap_counter`,
`B3`/`H16` the slot's header byte 1 / half-word 2 (`false` run), `n = 16 * size_classes[j] - 4`,
`off = tO ..`, `P = tA G Z idx (4 + 16 off)`, `hb` the tag byte `enframe` writes, `mA` the new
`meta` (`p'.fl = p.fl ++ [mA]`), `FM` its word at `+0x20`, `u = usage[sc]`, `hb2`/`H` the bytes
read after `mLp`. Assembled from `nestPreMem`, `nest_b3h`, `hreq_nest`, `nestCnt`, `nestMeta`,
`nestDisj`, `nestRw`, `hr_nest`, `hhb_nest`, `fm_nest`, `wrote_nestL`/`B`, `nestVals`, `frame_rw`, `head0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tRem enM clS tA_add)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
theorem nestMem_ok (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h3 : Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hx : Ext p' w) (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    {FM : BitVec 64} (hFM : ∀ b, U64At (U b).mem (mA + 0x20#64) FM) :
    (∀ b, (U b).regs.read 19#5 = mA) ∧
    NestMem (fun b => (U b).mem) (aB (s false).sp) g.metaAddr (Q812C.zF g) g.groupAddr FM
      (BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) (BitVec.ofNat 64 cnt) mA (nP U g w p'.sc)
      (Q812C.zF8 g) (nB3 U g w.idx) (nHb U g w p'.sc) (Q812C.zF16 g) (Q812C.zU g) (nH16 U g w.idx) (nCw w)
      w.idx p'.sc cnt p.sc g.stride (nN p'.sc) (nOff U g w p'.sc)
      (fun _ => w.st.usageByClass.getD p.sc 0#64)
      (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
      (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA + 0x20#64)) := by
  have hsc48 := c.sc48
  have hlt := sc_lt_inner c hni
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, hidx, hro, hC, hA, hr8, hr16, hF, ht, hG, hz, hrw, hZ16, hZlt,
    hrem, hGb, hMT, eZ⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have hm : mA' ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- the represented state in both runs
  have R : ∀ b, MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    intro b
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  -- arithmetic
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ b c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun b c' hc' => slotZ_rw X (R b).1 hc'
  have hrwS : ∀ b c', c' < g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun b c' hc' => hrw' b c' (by omega)
  have hus : ∀ b, U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    fun b => (R b).2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hac0 : ∀ b, U64At (U b).mem (aAd p.sc) 0#64 := fun b => by
    have := (R b).2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
    rwa [head0 hni hlt hx] at this
  have hUrw : ∀ b, Q772.RwN (U b).mem (uAd p.sc) 8 := fun b i hi => (hus b i (by simp [leBytes64]; omega)).1
  obtain ⟨dAm, dBs, dMB, dMC, dBC, dj⟩ := nestDisj X hfl hm (o := 4 + 16 * nOff U g w p'.sc) ho16 (by omega)
  have B3H := nest_b3h c N hni h3 X (by omega)
  have WLb := fun b => wrote_nestL X (hrw' b) (hMrw b) hfit' (by omega) (by omega) hcf FM
    (nHb U g w p'.sc) (cnt + 1) (Nat.le_refl _)
  have WBb := fun b => wrote_nestB X (hrw' b) (hMrw b) (hUrw b) hfit' (by omega) (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
  have V := fun b => nestVals X hfl hm hsc48 (WLb b) (WBb b (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b
    |>.read8 (nP U g w p'.sc + 8#64)) (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b
    |>.read16 (mA' + 0x20#64))) (hz08 b).1 (hz08 b).2 (hus b) (hac0 b)
  have NR := fun b => nestRw (hGb) (hrwS b) (hMrw b) (o := 4 + 16 * nOff U g w p'.sc) (by omega) ho16
    (nN p'.sc) (nOff U g w p'.sc) FM (BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) (nHb U g w p'.sc) (cnt + 1)
    p.sc (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
  refine ⟨h19, ?_⟩
  exact {
    hidx := hidx
    hj := by omega
    hsc := hsc48
    hc1 := k1
    hcnt := k2
    eZ := eZ
    en := rfl
    eoff := rfl
    eP := rfl
    hro := hro
    hC := hC
    hA := hA
    hr8 := hr8
    hr16 := hr16
    hF := hF
    ht := fun _ => ht
    hG := hG
    hz := hz
    hb3 := fun b => (B3H b).1
    hh := fun _ b => (B3H b).2
    hrw := hrwS
    hZ16 := hZ16
    hreq := hreqn
    hZ := hZlt
    hrem := hrem _
    hGb := hGb
    hMT := hMT
    hFM := fun b => fm_nest X hfl hm hfit' (by omega) (hrwS b) (hFM b)
    hhb := fun b => hhb_nest hGb hfit'
    hrb := fun b => (NR b 0#8 0#16).1
    hdj := dj
    hr := fun b => hr_nest X (R b).1 hcf (nN p'.sc) (nOff U g w p'.sc)
    hAm := dAm
    hBs := dBs
    dMB := dMB
    dMC := dMC
    dBC := dBC
    hrA := fun b => (NR b 0#8 0#16).2.1
    hrB := fun b => (NR b 0#8 0#16).2.2.1
    hu := fun b => (V b).2.1
    hnx := fun b => (V b).1
    hhb2 := fun b => rfl
    hH := fun b => u16_rd' _ _ fun i hi => by
      rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addk]
      exact rw_nestL _ _ _ _ _ _ _ _ _ _ _ (hMrw b _ (by omega))
    hpv := fun b => (V b).2.2.1
    hnx' := fun b => (NR b _ _).2.2.2
    hac := fun b => (V b).2.2.2
    hfr := fun b o ho i hi => by
      rw [addk]
      exact rw_nest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (frame_rw c hni h4 b (by omega)) }

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP55
/-!
# q812 `alloc_slot` (Brief T): `NestBridge` reduced to `nestRun`'s continuation (`NestBridgeK`)

With `nestMem_ok` every memory hypothesis of `nestRun` is discharged. What is left of the nested
path is **`NestBridgeK`**: `nestRun`'s continuation `NestK` into `QSX env p s` for the concrete
parameters (`nP`, `nHb`, `nN`, `nOff`, `nML`; the parent group `g = w.st.groups[w.gPos]`, the new
`meta` `mA`, `FM` its word at `+0x20`). `nestBridge_of : NestBridgeK → NestBridge`;
**`allocSlot_dev2`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and
`NestBridgeK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem nestBridge_of_q851l_oai {k : State → State} {env : HeapEnv} (hK : NestBridgeK k env) : NestBridge k env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20
  have hj27 := inner_lt27 c hni
  obtain ⟨g, hgp, -⟩ := nestPreMem (fun b => (h4 b).2.2) h2 (by omega)
  obtain ⟨mA, e7, h19, -, hMrw⟩ := nestMeta c N hni h4
  have hm : mA ∈ p'.fl := by rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨FM, hFM⟩ := nestFM c N hni h4 hm hMrw
  obtain ⟨-, M⟩ := nestMem_ok c N hni h2 h3 h4 hx cnt hc h20 hgp e7 hFM
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, M,
    hK p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM⟩

end Q812AS
end

theorem solution : type_of% @Q812AS.nestBridge_of_q851l_oai := @Q812AS.nestBridge_of_q851l_oai
