-- Prove2me | solution 1 for DynStrings.Supplement.fusion_delete_heap_node
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T08:18:17.275784+00:00
-- url     : https://prove2.me/submissions/4e8b4318-261e-4d85-a531-e75b34303d6a

import Definitions.hex_cb.hex_23.Def_DynStrings_Supplement_FusionHeapDelete

open DynStrings.Supplement.FusionFields (dispatchFragments liveColumns)

namespace DynStrings.Supplement.FusionFields

theorem pack_bound (width : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ (width * xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hb : 0 < 2 ^ width := by positivity
    have hx := h x (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [pack, List.length_cons, Nat.mul_succ, pow_add]
    have hp : 2 ^ width * (pack width xs + 1) ≤ 2 ^ width * 2 ^ (width * xs.length) :=
      Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, mul_one] at hp
    rw [Nat.mul_comm (2 ^ (width * xs.length))]
    omega

private theorem pack_replicate (width rows x : ℕ) :
    pack width (List.replicate rows x) = x * ones width rows := by
  induction rows with
  | zero => simp [ones, pack]
  | succ r ih =>
    simp only [List.replicate_succ, pack, ih]
    change 2 ^ width * (x * ones width r) + x = x * (2 ^ width * ones width r + 1)
    ring

theorem pack_testBit (width : ℕ) (xs : List ℕ)
    (hbounded : ∀ x ∈ xs, x < 2 ^ width) (i j : ℕ) (hj : j < width) :
    (pack width xs).testBit (width * i + j) = (xs[i]?.getD 0).testBit j := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := hbounded x (by simp)
    cases i with
    | zero =>
      simp only [pack, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some,
        Nat.testBit_two_pow_mul_add _ hx, if_pos hj]
    | succ i =>
      have hpos : ¬ width * (i + 1) + j < width := by rw [Nat.mul_succ]; omega
      have hsub : width * (i + 1) + j - width = width * i + j := by rw [Nat.mul_succ]; omega
      simp only [pack, List.getElem?_cons_succ, Nat.testBit_two_pow_mul_add _ hx, if_neg hpos, hsub]
      exact ih (fun a ha => hbounded a (List.mem_cons_of_mem _ ha)) i

private theorem pack_congr₂ (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (op : ℕ → ℕ → ℕ) (bitop : Bool → Bool → Bool)
    (hzero : bitop false false = false)
    (hbit : ∀ a b i, (op a b).testBit i = bitop (a.testBit i) (b.testBit i))
    (hx : ∀ x ∈ xs, x < 2 ^ width) (hy : ∀ y ∈ ys, y < 2 ^ width)
    (hxy : ∀ x ∈ xs.zipWith op ys, x < 2 ^ width) :
    op (pack width xs) (pack width ys) = pack width (xs.zipWith op ys) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hj : j < width := Nat.mod_lt _ hw
  have hk : k = width * i + j := by
    dsimp [i, j]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hk, hbit, pack_testBit _ _ hx i j hj, pack_testBit _ _ hy i j hj,
    pack_testBit _ _ hxy i j hj]
  by_cases hi : i < xs.length
  · have hi' : i < ys.length := hl ▸ hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map₂_some_some, Option.getD_some, hbit]
  · have hi' : ys.length ≤ i := hl ▸ Nat.le_of_not_gt hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none hi', Option.map₂_none_left, Option.getD_none, Nat.zero_testBit, hzero]

private theorem mem_zip_values {α β γ : Type*} {op : α → β → γ}
    {xs : List α} {ys : List β} {v : γ} (h : v ∈ xs.zipWith op ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, v = op x y := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | hm
      · exact ⟨x, by simp, y, by simp, he⟩
      · obtain ⟨u, hu, t, ht, he⟩ := ih hm
        exact ⟨u, List.mem_cons_of_mem _ hu, t, List.mem_cons_of_mem _ ht, he⟩

theorem pack_and (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs &&& pack width ys = pack width (xs.zipWith (· &&& ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· &&& ·) (· && ·) rfl Nat.testBit_and hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.and_lt_two_pow x (hy y hy')

theorem pack_xor (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs ^^^ pack width ys = pack width (xs.zipWith (· ^^^ ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· ^^^ ·) Bool.xor rfl Nat.testBit_xor hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.xor_lt_two_pow (hx x hx') (hy y hy')

private theorem pack_add_same (width x y : ℕ) (xs ys : List ℕ) :
    pack width (x :: xs) + pack width (y :: ys) =
    2 ^ width * (pack width xs + pack width ys) + (x + y) := by
  simp only [pack]
  ring

theorem pack_add (width : ℕ) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    pack width xs + pack width ys = pack width (xs.zipWith (· + ·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      rw [pack_add_same, h]
      rfl

private theorem pack_sub_add (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width (xs.zipWith (· - ·) ys) + pack width ys = pack width xs := by
  induction h with
  | nil => simp [pack]
  | cons hxy hrest ih =>
    rw [List.zipWith_cons_cons, pack_add_same, ih, Nat.sub_add_cancel hxy]
    rfl

theorem pack_sub (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width xs - pack width ys = pack width (xs.zipWith (· - ·) ys) := by
  have hh := pack_sub_add width h
  omega

private theorem zip_const_left {α β γ : Type*} (x : α) (ys : List β) (op : α → β → γ) :
    (List.replicate ys.length x).zipWith op ys = ys.map (op x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zip_const_right {α β γ : Type*} (xs : List α) (y : β) (op : α → β → γ) :
    xs.zipWith op (List.replicate xs.length y) = xs.map (fun x => op x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem pack_add_const (r : ℕ) (xs : List ℕ) (u : ℕ) :
    pack r xs + pack r (List.replicate xs.length u) = pack r (xs.map (· + u)) := by
  rw [pack_add _ _ _ (by simp), zip_const_right]

private theorem pack_sub_const (r : ℕ) (xs : List ℕ) (u : ℕ) (h : ∀ x ∈ xs, u ≤ x) :
    pack r xs - pack r (List.replicate xs.length u) = pack r (xs.map (· - u)) := by
  have hp : List.Forall₂ (· ≥ ·) xs (List.replicate xs.length u) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  rw [pack_sub _ hp, zip_const_right]

private theorem highBit_lt (width : ℕ) (hw : 0 < width) : 2 ^ (width - 1) < 2 ^ width :=
  Nat.pow_lt_pow_right (by decide) (by omega)

private theorem width_double (width : ℕ) (hw : 0 < width) :
    2 ^ width = 2 * 2 ^ (width - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hw]

private theorem isolate_guard (s a : ℕ) :
    (a ^^^ 2 ^ s) &&& 2 ^ s = if a.testBit s then 0 else 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : s = i
  · subst i
    cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_self]
  · cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_of_ne hi]

private theorem packed_isolate_guard (width : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hx : ∀ a ∈ xs, a < 2 ^ width) :
    ((pack width xs ^^^ guards width xs.length) &&& guards width xs.length) =
      pack width (xs.map fun x => if x.testBit (width - 1) then 0 else 2 ^ (width - 1)) := by
  let H := 2 ^ (width - 1)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hr : ∀ y ∈ List.replicate xs.length H, y < 2 ^ width := by
    simpa using fun _ => hH
  have hxor : ∀ z ∈ xs.map (fun x => x ^^^ H), z < 2 ^ width := by
    intro a ha
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp ha
    exact Nat.xor_lt_two_pow (hx x h) hH
  change (pack width xs ^^^ pack width (List.replicate xs.length H)) &&&
      pack width (List.replicate xs.length H) = _
  rw [pack_xor width hw _ _ (by simp) hx hr, zip_const_right]
  rw [pack_and width hw _ _ (by simp) hxor hr]
  rw [show xs.length = (xs.map (· ^^^ H)).length by simp, zip_const_right, List.map_map]
  apply congrArg (pack width)
  apply List.map_congr_left
  intro x _
  exact isolate_guard _ _

private theorem bound_diff (s query branch care : ℕ) (hc : care < 2 ^ s) :
    (query ^^^ branch) &&& care < 2 ^ s := Nat.and_lt_two_pow _ hc

/-- The arithmetic produces one guard bit for precisely the rows whose
cared-for bits match. The subtraction is fieldwise because the guards
prevent a borrow across a field boundary. -/
theorem match_mask (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g =
      pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1) else 0) cs) := by
  let H := 2 ^ (width - 1)
  let f := fun b c => (query ^^^ b) &&& c
  let diffs := bs.zipWith f cs
  have hdiff : ∀ u ∈ diffs, u < H := by
    intro u hu
    obtain ⟨b, _, c, hh, rfl⟩ := mem_zip_values hu
    exact bound_diff _ _ _ _ (hc c hh)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hlen : diffs.length = bs.length := by simp [diffs, hl]
  have hdbl : 2 ^ width = 2 * H := width_double width hw
  have hfull : (query * ones width bs.length ^^^ pack width bs) &&& pack width cs = pack width diffs := by
    rw [← pack_replicate, pack_xor width hw _ _ (by simp)]
    · rw [zip_const_left, pack_and width hw _ _ (by simpa using hl)]
      · rw [List.zipWith_map_left]
      · intro z hz
        obtain ⟨b, hh, rfl⟩ := List.mem_map.mp hz
        exact (Nat.xor_lt_two_pow hq (hb b hh)).trans hH
      · exact fun z hz => (hc z hz).trans hH
    · simp only [List.mem_replicate]
      intro z hz
      exact hz.2 ▸ hq.trans hH
    · exact fun z hz => (hb z hz).trans hH
  have hguard : pack width diffs + guards width bs.length =
      pack width (diffs.map (· + H)) := by
    rw [← hlen]
    exact pack_add_const width diffs H
  have hsub : pack width (diffs.map (· + H)) - ones width bs.length =
      pack width (diffs.map (fun u => u + H - 1)) := by
    rw [← hlen]
    have hlength : (diffs.map (· + H)).length = diffs.length := by simp
    unfold ones
    rw [← hlength, pack_sub_const]
    · simp only [List.map_map, Function.comp_def]
    · intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      have hpos : 0 < H := by dsimp [H]; positivity
      omega
  have hbound : ∀ u ∈ diffs.map (fun u => u + H - 1), u < 2 ^ width := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    have hx' := hdiff x hx
    rw [hdbl]
    omega
  have hflag (u : ℕ) (hu : u < H) :
      (if (u + H - 1).testBit (width - 1) then 0 else H) = if u = 0 then H else 0 := by
    by_cases hz : u = 0
    · subst u
      simp [H]
    · have eq : u + H - 1 = 2 ^ (width - 1) + (u - 1) := by omega
      rw [eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show u - 1 < H by omega)]
      simp [hz]
  dsimp only
  rw [hfull, hguard, hsub]
  have hlen' : (diffs.map (fun u => u + H - 1)).length = bs.length := by simp [hlen]
  rw [← hlen', packed_isolate_guard width hw _ hbound, List.map_map]
  simp only [Function.comp_def]
  have hmap : List.map (fun x => if (x + H - 1).testBit (width - 1) then 0 else H) diffs =
      List.map (fun x => if x = 0 then H else 0) diffs :=
    List.map_congr_left fun u hu => hflag u (hdiff u hu)
  rw [hmap]
  simp [diffs, f, H, rowMatches, List.map_zipWith] <;> rfl

private def flagWord (width : ℕ) (flags : List Bool) : ℕ :=
  pack width (flags.map fun b => if b then 2 ^ (width - 1) else 0)

private theorem flagWord_bound (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    flagWord width flags < 2 ^ (width * flags.length) := by
  unfold flagWord
  have h : ∀ x ∈ flags.map (fun b => if b then 2 ^ (width - 1) else 0), x < 2 ^ width := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  simpa only [List.length_map] using pack_bound width _ h

private theorem flagWord_bit (width : ℕ) (hw : 0 < width) (flags : List Bool) (i j : ℕ)
    (hj : j < width) :
    (flagWord width flags).testBit (width * i + j) =
      ((flags[i]?.getD false) && (decide (j = width - 1))) := by
  unfold flagWord
  rw [pack_testBit]
  · cases hi : flags[i]? with
    | none => simp [List.getElem?_map, hi]
    | some b =>
      cases b <;> simp [List.getElem?_map, hi, Nat.testBit_two_pow, eq_comm]
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  · exact hj

/-- Interpret a word containing only field guards. Zero means that
all flags are clear. A positive answer identifies the last set flag. -/
theorem selectedRow_correct (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    let k := selectedRow width (flagWord width flags)
    k ≤ flags.length ∧ (∀ i, flags[i]? = some true → i < k) ∧
      (0 < k → flags[k - 1]? = some true) := by
  let bits := flagWord width flags
  change selectedRow width bits ≤ flags.length ∧ (∀ i, flags[i]? = some true →
    i < selectedRow width bits) ∧ (0 < selectedRow width bits →
      flags[selectedRow width bits - 1]? = some true)
  by_cases hbits : bits = 0
  · have hk : selectedRow width bits = 0 := if_pos hbits
    rw [hk]
    refine ⟨Nat.zero_le _, ?_, by omega⟩
    intro i hi
    have hh := flagWord_bit width hw flags i (width - 1) (by omega)
    change bits.testBit (width * i + (width - 1)) = _ at hh
    simp [hbits, hi] at hh
  · let i := bits.log2 / width
    let j := bits.log2 % width
    have hj : j < width := Nat.mod_lt _ hw
    have hjoin : width * i + j = bits.log2 := by
      dsimp [i, j]
      rw [Nat.add_comm, Nat.mod_add_div]
    have hmsb := Nat.testBit_log2 hbits
    have hbit := flagWord_bit width hw flags i j hj
    rw [hjoin] at hbit
    change bits.testBit bits.log2 = _ at hbit
    rw [hmsb] at hbit
    have htrue : flags[i]? = some true := by
      cases h : flags[i]? with
      | none => simp [h] at hbit
      | some b =>
        cases b
        · simp [h] at hbit
        · rfl
    have hi : i < flags.length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at htrue
      contradiction
    have hk : selectedRow width bits = i + 1 := by simp [selectedRow, hbits, i]
    rw [hk]
    refine ⟨hi, ?_, fun _ => by simpa using htrue⟩
    intro l hl
    by_contra! hli
    have hh := flagWord_bit width hw flags l (width - 1) (by omega)
    have hlt : bits.log2 < width * l + (width - 1) := by
      have hmul := Nat.mul_le_mul_left width hli
      rw [Nat.mul_succ] at hmul
      omega
    have habs : bits.testBit (width * l + (width - 1)) = false :=
      Nat.testBit_lt_two_pow (by
        have := (Nat.log2_lt hbits).mp hlt
        exact this)
    change bits.testBit _ = _ at hh
    simp [habs, hl] at hh

private theorem run_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

set_option maxHeartbeats 850000 in
private theorem finishRows_trace {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program) (base : ℕ) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask))
    (hpc : ∀ n, P[base + n]? = (finishRows base widthReg maskReg)[n]?) :
    let f := run junk P ω ⟨base, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have h₀ : P[base]? = some (.bnz maskReg (base + 3)) := by
    have h := hpc 0
    rw [Nat.add_zero] at h
    exact h
  have h₁ : P[base + 1]? = some (.const 0 0) := hpc 1
  have h₂ : P[base + 2]? = some .halt := hpc 2
  have h₃ : P[base + 3]? = some (.msb 0 maskReg) := hpc 3
  have h₄ : P[base + 4]? = some (.bin .udiv 0 0 widthReg) := hpc 4
  have h₅ : P[base + 5]? = some (.const 7 1) := hpc 5
  have h₆ : P[base + 6]? = some (.bin .add 0 0 7) := hpc 6
  have h₇ : P[base + 7]? = some .halt := hpc 7
  by_cases h : mask = 0
  · simp [run, Function.iterate_succ_apply', step, h₀, h₁, h₂, h, hmMask, Mem.setReg,
      Function.update, selectedRow, Nat.add_assoc]
  · have hw0 : w ≠ 0 := hwords.ne'
    have hzero : (BitVec.ofNat w mask) ≠ 0 := by
      intro he
      have hz := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hmask] at hz
      exact h hz
    have hzero' : BitVec.ofNat w mask ≠ BitVec.ofNat w 0 := hzero
    have hnmod : mask % 2 ^ w ≠ 0 := by rwa [Nat.mod_eq_of_lt hmask]
    have hmsb := (Nat.log2_lt h).mpr hmask
    have hfit : mask.log2 < 2 ^ w := hmsb.trans Nat.lt_two_pow_self
    have hdiv : mask.log2 / width < 2 ^ w := (Nat.div_le_self _ _).trans_lt hfit
    have hquot : BitVec.ofNat w mask.log2 / BitVec.ofNat w width =
        BitVec.ofNat w (mask.log2 / width) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
        Nat.mod_eq_of_lt hwidth, Nat.mod_eq_of_lt hdiv]
    have hsum : BitVec.ofNat w (mask.log2 / width) + 1 =
        BitVec.ofNat w (mask.log2 / width + 1) := by
      rw [BitVec.ofNat_add]
      rfl
    simp [run, Function.iterate_succ_apply', step, h₀, h₃, h₄, h₅, h₆, h₇, hmWidth, hmMask,
      hreg0, hzero, hzero', hnmod, hw0, Mem.setReg, Function.update, Nat.add_assoc, BinOp.eval, selectedRow, hquot,
      hsum, h, Nat.mod_eq_of_lt hmask]
    exact hsum

private theorem finishRows_correct {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (pre : Program) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask)) :
    let f := run junk (pre ++ finishRows pre.length widthReg maskReg) ω ⟨pre.length, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  apply finishRows_trace hwords junk ω _ pre.length m widthReg maskReg width mask
    hreg0 hwidth hmask hmWidth hmMask
  intro n
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def matchFlags (query : ℕ) (bs cs : List ℕ) : List Bool :=
  bs.zipWith (fun b c => decide (rowMatches query b c)) cs

private def rankFlags (query : ℕ) (xs : List ℕ) : List Bool :=
  xs.map fun x => decide (x < query)

private theorem match_mask_flags (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g = flagWord width (matchFlags query bs cs) := by
  simpa [flagWord, matchFlags, List.map_zipWith] using match_mask width query bs cs hw hl hq hb hc

private theorem pack_full_word_bound (w width : ℕ) (xs : List ℕ)
    (hn : width * xs.length ≤ w) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ w :=
  (pack_bound width xs hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)

theorem guard_ones (width count : ℕ) (hw : 0 < width) :
    ones width count ≤ guards width count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    change 2 ^ width * ones width n + 1 ≤ 2 ^ width * guards width n + 2 ^ (width - 1)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.two_pow_pos _)

private theorem lift_match_mask {w : ℕ} (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hfit : width * bs.length ≤ w)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width bs.length)
    let rep := word (ones width bs.length)
    let e := ((word query * rep) ^^^ word (pack width bs)) &&& word (pack width cs)
    (((e + g) - rep) ^^^ g) &&& g = word (flagWord width (matchFlags query bs cs)) := by
  have hg := guard_ones width bs.length hw
  have hrep : ones width bs.length < 2 ^ w := by
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      have ha' : a = 1 := (List.mem_replicate.mp ha).2
      rw [ha']
      exact Nat.one_lt_two_pow (by omega)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep
      (hg.trans (Nat.le_add_left _ _))]
  exact congrArg (BitVec.ofNat w) (match_mask_flags width query bs cs hw hl hq hb hc)

private theorem matchFlag_iff (query : ℕ) (bs cs : List ℕ) (i : ℕ) :
    (matchFlags query bs cs)[i]? = some true ↔ rowMatchesAt query bs cs i := by
  unfold matchFlags rowMatchesAt
  rw [List.getElem?_zipWith_eq_some]
  constructor
  · rintro ⟨b, c, hb, hc, he⟩
    exact ⟨b, c, hb, hc, of_decide_eq_true he⟩
  · rintro ⟨b, c, hb, hc, h⟩
    exact ⟨b, c, hb, hc, decide_eq_true h⟩

set_option maxHeartbeats 1100000 in
/-- Match all stored rows in one word. If the row masks encode the
paths of a compressed binary trie, this supplies its matching query.
The program also handles tables with zero or several matching rows. -/
theorem matchRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (branches cares : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * branches.length ≤ w)
    (hl : branches.length = cares.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ branches, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cares, c < 2 ^ (width - 1)) :
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width branches)))).setReg 2
      (.word (BitVec.ofNat w (pack width cares)))).setReg 3
      (.word (BitVec.ofNat w (ones width branches.length)))).setReg 4
      (.word (BitVec.ofNat w (guards width branches.length)))).setReg 5
      (.word (BitVec.ofNat w width))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ branches.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt query branches cares i → i < k) ∧
        (0 < k → rowMatchesAt query branches cares (k - 1)) := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width branches.length)
  let rep := word (ones width branches.length)
  let bpack := word (pack width branches)
  let cpack := word (pack width cares)
  let flags := matchFlags query branches cares
  let mask := flagWord width flags
  let ready := start.setReg 6 (.word (word mask))
  have hconv : (((((word query * rep ^^^ bpack) &&& cpack) + g) - rep) ^^^ g) &&& g = word mask :=
    lift_match_mask width query branches cares hw hfit hl hq hb hc
  have hbefore : run junk matchRows ω ⟨0, start, .running⟩ 7 = ⟨7, ready, .running⟩ := by
    dsimp only [word, g, rep, bpack, cpack] at hconv
    simp [run, Function.iterate_succ_apply', step, matchRows, matchRowsBody, ready, start, word, g, rep, bpack, cpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hflen : flags.length = branches.length := by simp [flags, matchFlags, hl]
  have hmask : mask < 2 ^ w := by
    have hm := flagWord_bound width hw flags
    rw [hflen] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 5 = .word (word width) := by
    simp [ready, start, word, g, rep, bpack, cpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω matchRowsBody ready 5 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  obtain ⟨hsize, hmax, hchosen⟩ := selectedRow_correct width hw flags
  have hf : f = run junk (matchRowsBody ++ finishRows matchRowsBody.length 5 6) ω
      ⟨matchRowsBody.length, ready, .running⟩ 8 := by
    change run junk matchRows ω ⟨0, start, .running⟩ 15 = _
    rw [show 15 = 7 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  refine ⟨hfinish.1, hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2,
    selectedRow width mask, hflen ▸ hsize, hfinish.2.1, ?_, ?_⟩
  · intro i h
    exact hmax i ((matchFlag_iff query branches cares i).mpr h)
  · intro h
    exact (matchFlag_iff query branches cares (selectedRow width mask - 1)).mp (hchosen h)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_append (r : ℕ) (a b : List ℕ) :
    pack r (a ++ b) = 2 ^ (r * a.length) * pack r b + pack r a := by
  induction a with
  | nil => simp [pack]
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.mul_succ, pow_add]
    ring

theorem pack_split (r : ℕ) (a b : List ℕ) (ha : ∀ x ∈ a, x < 2 ^ r) :
    (pack r (a ++ b) &&& (2 ^ (r * a.length) - 1)) = pack r a ∧
    pack r (a ++ b) >>> (r * a.length) = pack r b := by
  have hsmall := pack_bound r a ha
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, pack_append, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hsmall]
  · rw [Nat.shiftRight_eq_div_pow, pack_append, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hsmall, Nat.add_zero]

/-- Erase one digit by rejoining the same lower fields with the shifted suffix. -/
theorem pack_erase (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ x :: b)
    ((word >>> (p + r)) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a (x :: b) ha
  have hh : pack r (x :: b) >>> r = pack r b := by
    rw [pack, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hx, Nat.add_zero]
  dsimp only
  rw [hlo, Nat.shiftRight_add, hhi, hh, pack_append]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Skip one field at the split and rejoin the suffix with the prefix.
Input registers hold the packed word, split bit, and width. -/
def erasePackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

theorem word_shl (w x k : ℕ) (hk : k < 2 ^ w) :
    BitVec.ofNat w x <<< (BitVec.ofNat w k).toNat = BitVec.ofNat w (x <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem word_shr (w x k : ℕ) (hx : x < 2 ^ w) (hk : k < 2 ^ w) :
    BitVec.ofNat w x >>> (BitVec.ofNat w k).toNat = BitVec.ofNat w (x >>> k) := by
  have hshr : x >>> k < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hshr]

theorem word_mask (w p : ℕ) (hw : 0 < w) (hp : p < 2 ^ w) :
    (BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat) - BitVec.ofNat w 1 =
      BitVec.ofNat w (2 ^ p - 1) := by
  rw [word_shl w 1 p hp, Nat.shiftLeft_eq, Nat.one_mul,
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.two_pow_pos p)]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem pack_range (r n : ℕ) (f : ℕ → ℕ) :
    pack r ((List.range n).map f) = ∑ i ∈ Finset.range n, 2 ^ (r * i) * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.range_succ, List.map_append, pack_append, Finset.sum_range_succ, ih]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, pack,
      Nat.mul_zero, Nat.zero_add]
    exact Nat.add_comm _ _

/-- The coefficient on the diagonal indexed by t in the product of two
radix expansions. -/
def blockCoeff (a b : ℕ) (f g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ ij ∈ (Finset.range a ×ˢ Finset.range b).filter (fun ij => ij.1 + ij.2 = t),
    f ij.1 * g ij.2

/-- Equal-parity blocks are spaced by two blocks, so long products can
be grouped according to their convolution diagonals. -/
theorem pack_block_product (r a b : ℕ) (f g : ℕ → ℕ) :
    pack r ((List.range a).map f) * pack r ((List.range b).map g) =
      pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
  let s := Finset.range a ×ˢ Finset.range b
  have hmaps : ∀ ij ∈ s, ij.1 + ij.2 ∈ Finset.range (a + b) := by
    intro ij hij
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hij
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  let terms := fun ij : ℕ × ℕ => 2 ^ (r * (ij.1 + ij.2)) * (f ij.1 * g ij.2)
  calc
    pack r ((List.range a).map f) * pack r ((List.range b).map g) = ∑ ij ∈ s, terms ij := by
      rw [pack_range, pack_range]
      dsimp only [s]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [terms]
      rw [Nat.mul_add, pow_add]
      ring
    _ = ∑ t ∈ Finset.range (a + b), ∑ ij ∈ s with ij.1 + ij.2 = t, terms ij :=
      (Finset.sum_fiberwise_of_maps_to hmaps terms).symm
    _ = pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
      rw [pack_range]
      apply Finset.sum_congr rfl
      intro t ht
      unfold blockCoeff
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      have hd := (Finset.mem_filter.mp hij).2
      simp only [terms, hd]

/-- A diagonal contains at most a terms, because the first input field
uniquely determines its partner on that diagonal. -/
theorem blockCoeff_bound (a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G) :
    blockCoeff a b f g t ≤ a * (F * G) := by
  let s := (Finset.range a ×ˢ Finset.range b).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 = t)
  have hs (ij : ℕ × ℕ) (hi : ij ∈ s) : ij.1 < a ∧ ij.2 < b := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  have hcard : s.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun ij h => Finset.mem_range.mpr (hs ij h).1
    · intro p hp q hq hfirst
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hsnd : p.2 = q.2 := by omega
      exact Prod.ext hfirst hsnd
  calc
    blockCoeff a b f g t = ∑ ij ∈ s, f ij.1 * g ij.2 := rfl
    _ ≤ ∑ _ij ∈ s, F * G := Finset.sum_le_sum fun ij hi =>
      Nat.mul_le_mul (hf _ (hs ij hi).1) (hg _ (hs ij hi).2)
    _ = s.card * (F * G) := by simp
    _ ≤ a * (F * G) := Nat.mul_le_mul_right _ hcard

/-- Read field t when all fields fit within the radix. -/
theorem pack_range_field (r n : ℕ) (f : ℕ → ℕ) (t : ℕ)
    (ht : t < n) (hf : ∀ i < n, f i < 2 ^ r) :
    (pack r ((List.range n).map f) >>> (r * t)) &&& (2 ^ r - 1) = f t := by
  let cs := (List.range n).map f
  have hcs : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hf i (List.mem_range.mp hi)
  change (pack r cs >>> (r * t)) &&& (2 ^ r - 1) = f t
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < r
  · rw [show decide (i < r) = true from decide_eq_true hi, Bool.and_true,
      pack_testBit r cs hcs t i hi]
    have hh : t < (List.range n).length := List.length_range.symm ▸ ht
    simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hh, List.getElem_range,
      Option.map_some, Option.getD_some]
  · have hb := hf _ ht
    have hzero : (f t).testBit i = false := by
      by_contra h
      have hp : 2 ^ i ≤ f t :=
        Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (Bool.eq_true_of_not_eq_false h))
      have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      exact (Nat.not_lt_of_ge (hle.trans hp)) hb
    simp [hi, hzero]

/-- Reversing the second sequence gathers the pairwise products into
the central field. -/
theorem central_block_coeff (n : ℕ) (f g : ℕ → ℕ) :
    blockCoeff n n f (fun i => g (n - 1 - i)) (n - 1) = ∑ i ∈ Finset.range n, f i * g i := by
  rw [blockCoeff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  have hj : n - 1 - i < n := by omega
  rw [Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr hj)]
  · have hs : i + (n - 1 - i) = n - 1 := Nat.add_sub_cancel' (by omega)
    have hback : n - 1 - (n - 1 - i) = i := by omega
    simp [hs, hback]
  · intro j hj' hne
    exact if_neg (fun he => hne (by omega))

private theorem zip_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).zipWith (· + ·) (xs.map g) = xs.map (fun i => f i + g i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg ((f i + g i) :: ·) ih

/-- The two parity products can be added before extracting the central
field when the combined coefficient bound prevents any carry. -/
theorem combined_central_field (r n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ)
    (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hfit : n * (F * G + P * Q) < 2 ^ r) :
    let first := pack r ((List.range n).map f) *
      pack r ((List.range n).map (fun j => g (n - 1 - j)))
    let second := pack r ((List.range n).map p) *
      pack r ((List.range n).map (fun j => q (n - 1 - j)))
    (((first + second) >>> (r * (n - 1))) &&& (2 ^ r - 1)) =
      (∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i := by
  intro first second
  dsimp only [first, second]
  rw [pack_block_product, pack_block_product, pack_add _ _ _ (by simp), zip_map_add]
  rw [pack_range_field r (n + n) _ (n - 1) (by omega)]
  · rw [central_block_coeff, central_block_coeff]
  · intro i hi
    have hfg := blockCoeff_bound n n f (fun j => g (n - 1 - j)) i F G hf
      (fun j hj => hg _ (by omega))
    have hpq := blockCoeff_bound n n p (fun j => q (n - 1 - j)) i P Q hp
      (fun j hj => hq _ (by omega))
    exact (Nat.add_le_add hfg hpq).trans_lt (by simpa only [Nat.mul_add] using hfit)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Read the same subfield of every packed field with one shift and a
repeated mask. The mask rejects all positions where a shift could move
a bit across a field boundary. -/
theorem extract_field_band (r offset band : ℕ) (xs : List ℕ)
    (hr : 0 < r) (hfit : offset + band ≤ r) (hxs : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> offset) &&& pack r (List.replicate xs.length (2 ^ band - 1)) =
      pack r (xs.map fun x => (x >>> offset) &&& (2 ^ band - 1)) := by
  have hlimit : 2 ^ band ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left ..) hfit)
  have hsmall : 2 ^ band - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le hlimit
  have hm : ∀ x ∈ List.replicate xs.length (2 ^ band - 1), x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hsmall
  have hb : ∀ x ∈ xs.map (fun x => (x >>> offset) &&& (2 ^ band - 1)), x < 2 ^ r := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact Nat.and_lt_two_pow _ hsmall
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / r
  let t := i % r
  have ht : t < r := Nat.mod_lt _ hr
  have hi : i = r * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hi, Nat.testBit_and, pack_testBit _ _ hm j t ht, pack_testBit _ _ hb j t ht,
    List.getElem?_replicate, List.getElem?_map]
  by_cases hj : j < xs.length
  · simp only [if_pos hj, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Nat.testBit_two_pow_sub_one, Nat.testBit_and]
    by_cases ht' : t < band
    · have ht0 : offset + t < r := by omega
      have hindex : offset + (r * j + t) = r * j + (offset + t) := by omega
      rw [show decide (t < band) = true from decide_eq_true ht', Bool.and_true, Bool.and_true,
        Nat.testBit_shiftRight, hindex, pack_testBit _ _ hxs j _ ht0,
        List.getElem?_eq_getElem hj, Option.getD_some, Nat.testBit_shiftRight]
    · simp [ht']
  · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]

private theorem pairedBlocks_bounds {b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b) :
    ∀ x ∈ (List.range count).map (fun i => 2 ^ b * odd i + even i), x < 2 ^ (2 * b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have he := heven i (List.mem_range.mp hi)
  have ho := hodd i (List.mem_range.mp hi)
  have hp : 2 ^ b * (odd i + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ho
  rw [Nat.mul_add, mul_one] at hp
  rw [two_mul, pow_add]
  omega

theorem pairedBlocks_fit {w b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b)
    (hfit : 2 * b * count ≤ w) : pairedBlocks b count even odd < 2 ^ w := by
  apply (pack_bound _ _ (pairedBlocks_bounds heven hodd)).trans_le
  exact Nat.pow_le_pow_right (by decide) (by simpa only [List.length_map, List.length_range] using hfit)

/-- Take either parity of a word using the same repeated block mask. -/
theorem pairedBlocks_extract (b count : ℕ) (even odd : ℕ → ℕ)
    (hb : 0 < b) (heven : ∀ i < count, even i < 2 ^ b)
    (hodd : ∀ i < count, odd i < 2 ^ b) :
    pairedBlocks b count even odd &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map even) ∧
    (pairedBlocks b count even odd >>> b) &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map odd) := by
  let xs := (List.range count).map (fun i => 2 ^ b * odd i + even i)
  have hxs : ∀ x ∈ xs, x < 2 ^ (2 * b) := pairedBlocks_bounds heven hodd
  constructor
  · have h := extract_field_band (2 * b) 0 b xs (by omega) (by omega) hxs
    simp only [Nat.shiftRight_zero, xs, List.length_map, List.length_range,
      List.map_map, Function.comp_def] at h
    change (pack (2 * b) xs &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (heven _ (List.mem_range.mp hi))]
  · have h := extract_field_band (2 * b) b b xs (by omega) (by omega) hxs
    simp only [xs, List.length_map, List.length_range, List.map_map, Function.comp_def] at h
    change ((pack (2 * b) xs >>> b) &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (heven _ (List.mem_range.mp hi)), Nat.add_zero,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hodd _ (List.mem_range.mp hi))]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

private theorem sum_pow_bit (s : Finset ℕ) (i : ℕ) :
    (∑ p ∈ s, 2 ^ p).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

/-- A set bit is represented by a one at the corresponding field's
least significant position. -/
def spreadBits (width : ℕ) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, 2 ^ (width * i)

/-- Collect the bits after scattering them into separately spaced fields. -/
def collectBits (width count x : ℕ) : ℕ :=
  ((x * collector width count) >>> (width * (count - 1))) &&& (2 ^ count - 1)

private theorem mixed_digit_eq {r a b i j : ℕ} (hr : 0 < r) (hi : i < r) (hj : j < r)
    (he : r * a + i = r * b + j) : a = b ∧ i = j := by
  have hd : i = j := by
    have hm := congrArg (· % r) he
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel he), rfl⟩

/-- The product has no carries. A term from input field i and multiplier
field j has remainder j modulo the field width. Its quotient equals
count - 1 exactly when i = j. -/
theorem collectBits_correct (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) :
    collectBits width count (spreadBits width indices) = ∑ i ∈ indices, 2 ^ i := by
  let pairs := indices ×ˢ Finset.range count
  let exp : ℕ × ℕ → ℕ := fun p => width * (p.1 + (count - 1 - p.2)) + p.2
  have hinj : Set.InjOn exp ↑pairs := by
    intro a ha b hb he
    have hau := (Finset.mem_product.mp ha).2
    have hbu := (Finset.mem_product.mp hb).2
    have ha' := (Finset.mem_range.mp hau).trans_le hc
    have hb' := (Finset.mem_range.mp hbu).trans_le hc
    obtain ⟨hl, hr⟩ := mixed_digit_eq hw ha' hb' he
    have hf : a.1 = b.1 := by omega
    exact Prod.ext hf hr
  have hmul : spreadBits width indices * collector width count = ∑ p ∈ pairs.image exp, 2 ^ p := by
    rw [Finset.sum_image hinj]
    dsimp only [pairs]
    rw [Finset.sum_product]
    unfold spreadBits collector
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i him
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjm
    dsimp only [exp]
    rw [← pow_add, Nat.mul_add, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [collectBits, hmul, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, sum_pow_bit, sum_pow_bit]
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨⟨i, p⟩, hp, hp'⟩ := Finset.mem_image.mp he
    obtain ⟨him, hpm⟩ := Finset.mem_product.mp hp
    have hpl := Finset.mem_range.mp hpm
    obtain ⟨hpair, hpos⟩ := mixed_digit_eq hw (hpl.trans_le hc) (hj.trans_le hc) hp'
    have hij : i = j := by omega
    exact hij ▸ him
  · intro hj
    have hjlt := hi j hj
    refine ⟨Finset.mem_image.mpr ⟨(j, j), Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr hjlt⟩, ?_⟩, hjlt⟩
    change width * (j + (count - 1 - j)) + j = width * (count - 1) + j
    rw [Nat.add_sub_cancel' (by omega : j ≤ count - 1)]

theorem word_low_after_shift (w x offset count : ℕ) (hfit : offset + count ≤ w) :
    (BitVec.ofNat w x >>> (BitVec.ofNat w offset).toNat) &&& BitVec.ofNat w (2 ^ count - 1) =
      BitVec.ofNat w ((x >>> offset) &&& (2 ^ count - 1)) := by
  have hoff : offset < 2 ^ w := (show offset ≤ w by omega).trans_lt Nat.lt_two_pow_self
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h : i < count
  · have he : offset + i < w := by omega
    simp [h, he]
  · simp [h]

/-- Collect the spaced bits using registers for the input, multiplier,
target field offset, and the final low-bit mask. -/
def collectPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem collectPackedBits_eval (w width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    ((W (spreadBits width indices) * W (collector width count)) >>>
      (W (width * (count - 1))).toNat) &&& W (2 ^ count - 1) =
      W (∑ i ∈ indices, 2 ^ i) := by
  intro W
  dsimp only [W]
  rw [BitVec.ofNat_mul_ofNat, word_low_after_shift _ _ _ _ hfit]
  exact congrArg (BitVec.ofNat w) (collectBits_correct width count indices hw hc hi)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

@[simp] theorem Mem.putWords_heap {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).heap = m.heap := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_next {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).next = m.next := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_coin {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).coin = m.coin := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.setReg_self_value {w : ℕ} (m : Mem w) (r : ℕ) :
    m.setReg r (m.regs r) = m := by
  cases m
  simp [Mem.setReg, Function.update_eq_self]

theorem Mem.putWords_outside {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) (i : ℕ)
    (hi : i < start ∨ start + xs.length ≤ i) : (m.putWords start xs).regs i = m.regs i := by
  induction xs generalizing m start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    have he : i ≠ start := by omega
    have ht : i < start + 1 ∨ start + 1 + xs.length ≤ i := by omega
    rw [Mem.putWords, ih _ _ ht]
    simp [Mem.setReg, Function.update_of_ne he]

theorem Mem.putWords_at {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (i : ℕ) (hi : i < xs.length) : (m.putWords start xs).regs (start + i) =
      .word (BitVec.ofNat w xs[i]) := by
  induction xs generalizing m start i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero, Mem.putWords, Mem.putWords_outside _ _ _ _ (Or.inl (by omega))]
      simp [Mem.setReg]
    | succ i =>
      rw [Mem.putWords, show start + i.succ = (start + 1) + i by omega]
      exact ih _ _ i (by simpa using hi)

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

set_option maxHeartbeats 850000 in
theorem packMaskedBlocks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (b n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hF : F < 2 ^ b) (hG : G < 2 ^ b) (hP : P < 2 ^ b) (hQ : Q < 2 ^ b)
    (hcarry : n * (F * G + P * Q) < 2 ^ (2 * b))
    (hwidth : 2 * b * n ≤ w) :
    let W := BitVec.ofNat w
    let input := pairedBlocks b n f p
    let multipliers := pairedBlocks b n (fun i => g (n - 1 - i)) (fun i => q (n - 1 - i))
    let start := m.putWords 0 [input, multipliers, evenBlockMask b n, b,
      2 * b * (n - 1), 2 ^ (2 * b) - 1]
    let out := run junk packMaskedBlocks ω ⟨0, start, .running⟩ 12
    out.status = .halted ∧ out.mem.regs 0 =
      .word (W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W input multipliers start out
  let grev := fun i => g (n - 1 - i)
  let qrev := fun i => q (n - 1 - i)
  let mask := evenBlockMask b n
  let radix := 2 * b
  let off := radix * (n - 1)
  have hsmallF : ∀ i < n, f i < 2 ^ b := fun i h => (hf i h).trans_lt hF
  have hsmallP : ∀ i < n, p i < 2 ^ b := fun i h => (hp i h).trans_lt hP
  have hsmallG : ∀ i < n, grev i < 2 ^ b := fun i h => (hg _ (by omega)).trans_lt hG
  have hsmallQ : ∀ i < n, qrev i < 2 ^ b := fun i h => (hq _ (by omega)).trans_lt hQ
  have hinput : input < 2 ^ w := pairedBlocks_fit hsmallF hsmallP hwidth
  have hmult : multipliers < 2 ^ w := pairedBlocks_fit hsmallG hsmallQ hwidth
  have hsum : off + radix ≤ w := by
    change 2 * b * (n - 1) + 2 * b ≤ w
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hwidth
  have hbb : b < 2 ^ w := (show b ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hshift (x : ℕ) (hx : x < 2 ^ w) : W x >>> (W b).toNat = W (x >>> b) := by
    apply BitVec.eq_of_toNat_eq
    have hx' : x >>> b < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
    simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hbb, Nat.mod_eq_of_lt hx']
  obtain ⟨hinEven, hinOdd⟩ := pairedBlocks_extract b n f p hb hsmallF hsmallP
  obtain ⟨hmulEven, hmulOdd⟩ := pairedBlocks_extract b n grev qrev hb hsmallG hsmallQ
  have hiEven : W input &&& W mask = W (pack radix ((List.range n).map f)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hinEven
  have hiOdd : (W input >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map p)) := by
    rw [hshift _ hinput, ← BitVec.ofNat_and]
    exact congrArg W hinOdd
  have hsEven : W multipliers &&& W mask = W (pack radix ((List.range n).map grev)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hmulEven
  have hsOdd : (W multipliers >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map qrev)) := by
    rw [hshift _ hmult, ← BitVec.ofNat_and]
    exact congrArg W hmulOdd
  have hend :
      ((W (pack radix ((List.range n).map f)) * W (pack radix ((List.range n).map grev)) +
        W (pack radix ((List.range n).map p)) * W (pack radix ((List.range n).map qrev))) >>>
          (W off).toNat) &&& W (2 ^ radix - 1) =
        W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i) := by
    simp only [W, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, word_low_after_shift _ _ _ _ hsum]
    exact congrArg W (combined_central_field radix n f g p q F G P Q hn hf hg hp hq hcarry)
  dsimp only [W, input, multipliers, radix, off, mask, grev, qrev] at hiEven hiOdd hsEven hsOdd hend
  simp [out, start, W, input, multipliers, run, Function.iterate_succ_apply', step,
    packMaskedBlocks, Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
    hiEven, hiOdd, hsEven, hsOdd, hend]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

@[simp] theorem mem_bitSupport {x i : ℕ} : i ∈ bitSupport x ↔ x.testBit i = true := by
  simp [bitSupport]

theorem bitSupport_shiftLeft (x s : ℕ) :
    bitSupport (x <<< s) = (bitSupport x).image (· + s) := by
  ext i
  simp only [Finset.mem_image, mem_bitSupport, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨i - s, hm, Nat.sub_add_cancel hi⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hj⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

theorem agreeAbove.symm {a b p : ℕ} (h : agreeAbove a b p) : agreeAbove b a p :=
  fun i hi => (h i hi).symm

theorem agreeAbove.trans {a b c p : ℕ} (ha : agreeAbove a b p) (hb : agreeAbove b c p) :
    agreeAbove a c p := fun i hi => (ha i hi).trans (hb i hi)

private theorem xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit := congrArg (fun v : ℕ => v.testBit i) he
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_symm (a b : ℕ) : branchBit a b = branchBit b a := by
  unfold branchBit
  rw [Nat.xor_comm]

theorem differ_at_branch {a b : ℕ} (h : a ≠ b) :
    a.testBit (branchBit a b) ≠ b.testBit (branchBit a b) := by
  have hbit := Nat.testBit_log2 (xor_ne_zero h)
  change (a ^^^ b).testBit (branchBit a b) = true at hbit
  intro he
  rw [Nat.testBit_xor, he] at hbit
  simp at hbit

theorem agree_above_branch (a b : ℕ) : agreeAbove a b (branchBit a b) := by
  intro i hi
  have hn : a ^^^ b < 2 ^ i :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hbit := Nat.testBit_lt_two_pow hn
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_eq {a b j : ℕ} (ha : agreeAbove a b j) (hd : a.testBit j ≠ b.testBit j) :
    branchBit a b = j := by
  have hne : a ≠ b := fun he => hd (he ▸ rfl)
  have hb := differ_at_branch hne
  apply le_antisymm
  · by_contra! htop
    exact hb (ha _ htop)
  · by_contra! hlow
    exact hd (agree_above_branch _ _ _ hlow)

/-- There is at most one row for a query. Two distinct keys take
opposite directions at their shared branch. -/
theorem matches_unique {keys : Finset ℕ} {query a b : ℕ}
    (ha : Matches keys query a) (hb : Matches keys query b) : a = b := by
  by_contra hn
  have h₁ := ha.2 b hb.1 (fun he => hn he.symm)
  have h₂ := hb.2 a ha.1 hn
  rw [branchBit_symm b a] at h₂
  exact differ_at_branch hn (h₁.symm.trans h₂)

/-- The key of least XOR distance from the query follows all of the
query's branches. This proves existence without any machine assumption. -/
theorem exists_match (keys : Finset ℕ) (hkeys : keys.Nonempty) (query : ℕ) :
    ∃ key, Matches keys query key := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image keys (fun key => query ^^^ key) hkeys
  refine ⟨y, hy, ?_⟩
  intro z hz hzy
  let j := branchBit y z
  have hdiff : y.testBit j ≠ z.testBit j := differ_at_branch hzy.symm
  have ha : agreeAbove y z j := agree_above_branch _ _
  by_contra hno
  change query.testBit j ≠ y.testBit j at hno
  have hqz : query.testBit j = z.testBit j := by
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> cases hz' : z.testBit j <;> simp_all
  have hsmall : (query ^^^ z).testBit j = false := by simp [Nat.testBit_xor, hqz]
  have hlarge : (query ^^^ y).testBit j = true := by
    rw [Nat.testBit_xor]
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> simp_all
  have hbetter : query ^^^ z < query ^^^ y := by
    apply Nat.lt_of_testBit j hsmall hlarge
    intro i hi
    simp only [Nat.testBit_xor, ha i hi]
  exact (Nat.not_lt_of_ge (hmin z hz)) hbetter

/-- At the first discrepancy between a query and its matched key, all
keys with the same higher prefix take the matched key's direction. -/
theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

/-- Restricting a row's branch tests to positions above the pivot
recognizes exactly the keys in the selected prefix block. -/
theorem agreesAbove_iff_cared_bits {keys : Finset ℕ} {first key pivot : ℕ}
    (hf : first ∈ keys) (hk : key ∈ keys) :
    agreeAbove first key pivot ↔
      ∀ bit, pivot < bit → Cares keys key bit → first.testBit bit = key.testBit bit := by
  constructor
  · exact fun h bit hbit _ => h bit hbit
  · intro h bit hbit
    by_cases hb : branchBit first key < bit
    · exact agree_above_branch first key bit hb
    · by_cases he : first = key
      · rw [he]
      · have hbranch : pivot < branchBit first key :=
          hbit.trans_le (Nat.le_of_not_gt hb)
        have hcare : Cares keys key (branchBit first key) :=
          ⟨first, hf, he, branchBit_symm key first⟩
        exact (differ_at_branch he (h _ hbranch hcare)).elim

open Classical in
private theorem changed_branch {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let j := branchBit query first
    if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first := by
  classical
  let j := branchBit query first
  have hqf : query ≠ first := fun e => hq (e.symm ▸ hfirst.1)
  have hqk : query ≠ key := fun e => hq (e.symm ▸ hk)
  have hPrefix : agreeAbove query first j := agree_above_branch _ _
  change (if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first)
  by_cases hsame : agreeAbove first key j
  · rw [if_pos hsame]
    have hbit := block_direction hfirst hk hqf hsame
    apply branchBit_eq (hsame.symm.trans hPrefix.symm)
    intro he
    exact differ_at_branch hqf (he.symm.trans hbit.symm)
  · rw [if_neg hsame]
    have hj : j < branchBit key first := by
      by_contra! hle
      exact hsame (fun b hb => (agree_above_branch _ _ b (hle.trans_lt hb)).symm)
    refine ⟨hj, ?_⟩
    apply branchBit_eq
    · exact fun i hi => (agree_above_branch _ _ i hi).trans (hPrefix i (hj.trans hi)).symm
    · intro he
      have hne : key ≠ first := by
        intro hkf
        exact hsame fun _ _ => by rw [hkf]
      exact differ_at_branch hne (he.trans (hPrefix _ hj))

open Classical in
/-- Inserting a fresh key changes old rows only in the discrepancy
column and only in the corresponding prefix block. -/
theorem cares_insert_existing {keys : Finset ℕ} {query first key bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)) := by
  classical
  let j := branchBit query first
  have hne : query ≠ key := fun e => hq (e.symm ▸ hk)
  constructor
  · rintro ⟨z, hz, hzk, hr⟩
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      have h := changed_branch hfirst hq hk
      by_cases habove : agreeAbove first key j
      · have he : branchBit key query = j := by simpa only [j, if_pos habove] using h
        exact Or.inr ⟨hr.symm.trans he, habove⟩
      · have he : j < branchBit key first ∧ branchBit key query = branchBit key first := by
          simpa only [j, if_neg habove] using h
        have hne' : first ≠ key := by
          intro ht
          exact habove (fun _ _ => by rw [ht])
        exact Or.inl ⟨first, hfirst.1, hne', he.2.symm.trans hr⟩
    · exact Or.inl ⟨z, hz, hzk, hr⟩
  · rintro (⟨z, hz, hzk, hr⟩ | ⟨rfl, ha⟩)
    · exact ⟨z, Finset.mem_insert_of_mem hz, hzk, hr⟩
    · have he : branchBit key query = j := by
        simpa only [j, if_pos ha] using changed_branch hfirst hq hk
      exact ⟨query, Finset.mem_insert_self _ _, hne, he⟩

open Classical in
/-- The new row takes the new branch, inherits the old match's tested
positions above it, and has no tests below it. -/
theorem cares_insert_new {keys : Finset ℕ} {query first bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit) := by
  classical
  let j := branchBit query first
  have hne : first ≠ query := fun e => hq (e ▸ hfirst.1)
  constructor
  · rintro ⟨z, hz, hzq, hr⟩
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzq
    have h := changed_branch hfirst hq hz'
    rw [branchBit_symm query z] at hr
    by_cases habove : agreeAbove first z j
    · have he : branchBit z query = j := by simpa only [j, if_pos habove] using h
      exact Or.inl (hr.symm.trans he)
    · have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg habove] using h
      have hzfirst : z ≠ first := by
        intro ht
        exact habove (fun _ _ => by rw [ht])
      have hzbit : branchBit first z = bit :=
        (branchBit_symm first z).trans (he.2.symm.trans hr)
      exact Or.inr ⟨he.1.trans_eq ((branchBit_symm z first).trans hzbit), z, hz', hzfirst, hzbit⟩
  · rintro (rfl | ⟨hj, z, hz, hzf, hzbit⟩)
    · exact ⟨first, Finset.mem_insert_of_mem hfirst.1, hne, rfl⟩
    · have hd : ¬ agreeAbove first z j := by
        intro ha
        exact differ_at_branch (fun e => hzf e.symm) (ha _ (hzbit.symm ▸ hj))
      have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg hd] using changed_branch hfirst hq hz
      exact ⟨z, Finset.mem_insert_of_mem hz, fun e => hq (e ▸ hz),
        (branchBit_symm query z).trans (he.2.trans ((branchBit_symm z first).trans hzbit))⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_bit (positions : List ℕ) (bit : ℕ → Bool) (j : ℕ) :
    (project positions bit).testBit j = (positions[j]?.map bit).getD false := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  have h := pack_testBit 1 (positions.map fun i => if bit i then 1 else 0) hbound j 0 (by decide)
  simp only [Nat.one_mul, Nat.add_zero] at h
  unfold project
  rw [h, List.getElem?_map]
  cases hp : positions[j]? with
  | none => simp
  | some i =>
    cases hi : bit i <;> simp [hi]

theorem project_bound (positions : List ℕ) (bit : ℕ → Bool) :
    project positions bit < 2 ^ positions.length := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  simpa only [project, one_mul, List.length_map] using pack_bound 1 _ hbound

theorem rowMatches_iff (query branch care : ℕ) :
    rowMatches query branch care ↔
      ∀ i, care.testBit i = true → query.testBit i = branch.testBit i := by
  constructor
  · intro hm i hi
    have h := congrArg (fun u : ℕ => u.testBit i) hm
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.and_true] at h
    cases hq : query.testBit i <;> cases hb : branch.testBit i <;> simp_all
  · intro hm
    unfold rowMatches
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hc : care.testBit i
    · simp
    · rw [hm _ hc]
      cases branch.testBit i <;> rfl

open Classical in
/-- Only columns that can be tested by some row need to survive
compression. Extra columns and reordered columns are also valid. -/
theorem project_rowMatches {keys : Finset ℕ} {query key : ℕ} {positions : List ℕ}
    (hcols : ∀ i, Cares keys key i → i ∈ positions) :
    rowMatches (project positions query.testBit) (project positions key.testBit)
      (project positions fun i => decide (Cares keys key i)) ↔
      ∀ i, Cares keys key i → query.testBit i = key.testBit i := by
  rw [rowMatches_iff]
  constructor
  · intro h i hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hcols i hi)
    have hj' : positions[j]? = some i := (List.getElem?_eq_getElem hj).trans (congrArg some he)
    have hr := h j (by simpa [project_bit, hj'] using hi)
    simpa [project_bit, hj'] using hr
  · intro h j hj
    simp only [project_bit] at hj ⊢
    cases he : positions[j]? with
    | none => simp [he] at hj
    | some i =>
      simp [he] at hj ⊢
      exact h i hj

open Classical in
theorem projected_key_match {keys : Finset ℕ} {query key : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hk : key ∈ keys) :
    rowMatches (project columns query.testBit) (project columns key.testBit)
      (project columns fun j => decide (Cares keys key j)) ↔ Matches keys query key := by
  rw [project_rowMatches (hc key hk)]
  constructor
  · intro h
    exact ⟨hk, fun z hz hne => h _ ⟨z, hz, hne, rfl⟩⟩
  · intro h i hi
    obtain ⟨z, hz, hne, rfl⟩ := hi
    exact h.2 z hz hne

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_mul_map (width factor : ℕ) (xs : List ℕ) :
    factor * pack width xs = pack width (xs.map (factor * ·)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack, List.map_cons, ← ih]
    ring

private theorem scatter_product_bound (width offset x : ℕ) (hfit : 2 * offset ≤ width)
    (hx : x < 2 ^ offset) (p : ℕ) : x * 2 ^ (offset - p) < 2 ^ width := by
  calc
    x * 2 ^ (offset - p) < 2 ^ offset * 2 ^ (offset - p) :=
      Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ (offset + (offset - p)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first multiplication of the final reordering step. Every selected
input bit is moved into the low position of its own wide guard field. -/
def scatterBits (width offset x : ℕ) (positions : List ℕ) : ℕ :=
  ((x * pack width (positions.map fun p => 2 ^ (offset - p))) >>> offset) &&&
    ones width positions.length

/-- The scattered word is a fieldwise representation of the selected bits,
in exactly the order given by the positions list. -/
theorem scatterBits_correct (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    scatterBits width offset x positions =
      pack width (positions.map fun p => if x.testBit p then 1 else 0) := by
  let multipliers := positions.map (fun p => 2 ^ (offset - p))
  let products := positions.map (fun p => x * 2 ^ (offset - p))
  let bits := positions.map (fun p => if x.testBit p then 1 else 0)
  have hmul : x * pack width multipliers = pack width products := by
    simp only [pack_mul_map, multipliers, products, List.map_map, Function.comp_def]
  have hproducts : ∀ a ∈ products, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact scatter_product_bound width offset x hfit hx p
  have hbits : ∀ a ∈ bits, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h : 1 < 2 ^ width := Nat.one_lt_two_pow (by omega)
    split <;> omega
  have hones : ∀ a ∈ List.replicate positions.length 1, a < 2 ^ width := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.one_lt_two_pow (by omega)
  change ((x * pack width multipliers) >>> offset) &&& ones width positions.length =
    pack width bits
  rw [hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ (by omega)
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  have maskBit : (ones width positions.length).testBit (width * j + t) =
      ((List.replicate positions.length 1)[j]?.getD 0).testBit t :=
    pack_testBit width _ hones j t ht
  rw [hi, Nat.testBit_and, maskBit, pack_testBit _ _ hbits j t ht,
    List.getElem?_replicate]
  by_cases hj : j < positions.length
  · simp only [if_pos hj, Option.getD_some, bits, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some]
    by_cases ht0 : t = 0
    · rw [ht0, Nat.add_zero, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight]
      rw [Nat.add_comm offset, pack_testBit width products hproducts j offset hoffset]
      simp only [products, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have hp := hpositions _ (List.getElem_mem hj)
      have hsub : offset - (offset - positions[j]) = positions[j] := by omega
      have hle : offset - positions[j] ≤ offset := Nat.sub_le _ _
      simp only [hle, decide_true, Bool.true_and, hsub]
      cases x.testBit positions[j] <;> rfl
    · have h0 : Nat.testBit 1 t = false := by
        exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht0)
      rw [h0, Bool.and_false]
      cases x.testBit positions[j] <;> simp [h0]
  · simp [hj, bits]

/-- The registers contain the packed input, the packed multiplier, the
target bit offset, and the repeated low-bit mask. -/
def scatterPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem scatterPackedBits_eval (w width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let factor := pack width (positions.map fun p => 2 ^ (offset - p))
    ((W x * W factor) >>> (W offset).toNat) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
  intro W factor
  have hfactor : factor = pack width (positions.map fun p => 2 ^ (offset - p)) := rfl
  have hprod : x * factor < 2 ^ w := by
    rw [hfactor]
    rw [pack_mul_map, List.map_map]
    have hbound : ∀ a ∈ positions.map (fun p => x * 2 ^ (offset - p)), a < 2 ^ width := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact scatter_product_bound width offset x hfit hx p
    have hl := pack_bound width _ hbound
    simp only [List.length_map] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) hword)
  have ho : offset < 2 ^ w := (hoffset.le.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hshift : (W x * W factor) >>> (W offset).toNat = W ((x * factor) >>> offset) := by
    apply BitVec.eq_of_toNat_eq
    have ht : (x * factor) >>> offset < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hprod
    simp only [W, BitVec.ofNat_mul_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ht]
  have hres : W ((x * factor) >>> offset) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg (BitVec.ofNat w) (scatterBits_correct width offset x positions hoffset hfit hx hpositions)
  rw [hshift, hres]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The indices of the one bits, in the order used by the packed rows. -/
def selectedIndices (flags : List Bool) : Finset ℕ :=
  (Finset.range flags.length).filter (fun i => (flags[i]?.getD false) = true)

theorem mem_selectedIndices {flags : List Bool} {i : ℕ} :
    i ∈ selectedIndices flags ↔ i < flags.length ∧ flags[i]?.getD false = true := by
  simp [selectedIndices]

theorem spreadBits_spec (width : ℕ) (hwidth : 0 < width) (s : Finset ℕ) (i : ℕ) :
    (spreadBits width s).testBit i = true ↔ ∃ j ∈ s, width * j = i := by
  let f := fun j => width * j
  have hinj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hwidth e
  have he : spreadBits width s = ∑ j ∈ s.image f, 2 ^ j := by
    rw [Finset.sum_image hinj.injOn]
    rfl
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    Finset.mem_image]

theorem pack_flag_value (width : ℕ) (hwidth : 0 < width) (flags : List Bool) :
    pack width (flags.map (fun b => if b then 1 else 0)) = spreadBits width (selectedIndices flags) := by
  let xs := flags.map (fun b => if b then 1 else 0)
  have hwidth' : width ≠ 0 := hwidth.ne'
  have hbound : ∀ a ∈ xs, a < 2 ^ width := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    cases b
    · simpa only [Bool.false_eq_true, if_false] using Nat.two_pow_pos width
    · simpa only [if_true] using Nat.one_lt_two_pow hwidth'
  change pack width xs = spreadBits width (selectedIndices flags)
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ hwidth
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  apply Bool.eq_iff_iff.mpr
  rw [hi, pack_testBit _ _ hbound j t ht, spreadBits_spec _ hwidth]
  have htst : (xs[j]?.getD 0).testBit t = true ↔
      j ∈ selectedIndices flags ∧ t = 0 := by
    simp only [xs, List.getElem?_map, mem_selectedIndices]
    by_cases hj : j < flags.length
    · rw [List.getElem?_eq_getElem hj]
      cases flags[j] <;> simp [hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      simp [hj]
  rw [htst]
  constructor
  · rintro ⟨hmem, ht0⟩
    exact ⟨j, hmem, by rw [ht0, Nat.add_zero]⟩
  · rintro ⟨k, hk, he⟩
    have ht0 : t = 0 := by
      have hd := congrArg (· % width) he
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, eq_comm] using hd
    rw [ht0, Nat.add_zero] at he
    have hjk := Nat.eq_of_mul_eq_mul_left hwidth he
    exact ⟨hjk ▸ hk, ht0⟩

set_option maxHeartbeats 900000 in
theorem reorderPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ) (hoffset : offset < width)
    (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hcount : positions.length ≤ width)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let n := positions.length
    let W := BitVec.ofNat w
    let start := m.putWords 0 [x, pack width (positions.map fun p => 2 ^ (offset - p)),
      offset, ones width n, collector width n, width * (n - 1), 2 ^ n - 1]
    let f := run junk reorderPackedBits ω ⟨0, start, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (W (FusionTrie.project positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro n W start f
  let flags := positions.map x.testBit
  let indices := selectedIndices flags
  let scattered := W (spreadBits width indices)
  have hpos : 0 < width := (Nat.zero_le offset).trans_lt hoffset
  have hlen : flags.length = n := List.length_map _
  have hi : ∀ i ∈ indices, i < n := fun i h => hlen ▸ (mem_selectedIndices.mp h).1
  have hp : n - 1 + 1 = n ∨ n = 0 := by omega
  have hfinal : width * (n - 1) + n ≤ w := by
    rcases hp with he | he
    · have hh : width * (n - 1) + width ≤ w := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
        exact hword
      exact (Nat.add_le_add_left hcount _).trans hh
    · simp [he]
  have hscat : W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) =
      scattered := by
    apply congrArg W
    simpa only [indices, flags, List.map_map, Function.comp_def] using pack_flag_value width hpos flags
  have hprojNat : (∑ i ∈ indices, 2 ^ i) = FusionTrie.project positions x.testBit := by
    have he := pack_flag_value 1 Nat.one_pos flags
    simpa only [indices, flags, List.map_map, Function.comp_def, FusionTrie.project,
      spreadBits, Nat.one_mul] using he.symm
  have hsc := (scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions).trans hscat
  have hcol := (collectPackedBits_eval w width n indices hpos hcount hi hfinal).trans
    (congrArg W hprojNat)
  dsimp only [n, W, scattered] at hsc hcol
  simp [f, start, n, W, run, Function.iterate_succ_apply', step, reorderPackedBits, Mem.setReg,
    Function.update, Mem.putWords, BinOp.eval, -BitVec.toNat_ofNat, hsc, hcol]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem bitSupport_sum_disjoint (s : Finset ℕ) (f : ℕ → ℕ)
    (h : (↑s : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i))) :
    bitSupport (∑ i ∈ s, f i) = s.biUnion (fun i => bitSupport (f i)) := by
  have he : (∑ j ∈ s.biUnion (fun i => bitSupport (f i)), 2 ^ j) = ∑ i ∈ s, f i := by
    rw [Finset.sum_biUnion h]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_toFinset_bitIndices_two_pow (f i)
  rw [← he, bitSupport, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_blockBits {b x i j : ℕ} :
    j ∈ bitSupport (blockBits b x i) ↔ j < b ∧ x.testBit (b * i + j) = true := by
  simp only [blockBits, mem_bitSupport, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff, decide_eq_true_eq, and_comm]

theorem mem_shifted_block {b x i s j : ℕ} :
    j ∈ bitSupport (blockBits b x i <<< s) ↔
      ∃ k < b, x.testBit (b * i + k) = true ∧ k + s = j := by
  rw [bitSupport_shiftLeft, Finset.mem_image]
  simp only [mem_blockBits, and_assoc]

/-- Disjoint shifted supports of the significance mask certify exact
movement of every selected input bit during the first packing stage. -/
theorem sparsePack_testBit (b n mask x p : ℕ) (shift : ℕ → ℕ) (hb : 0 < b)
    (hp : p / b < n) (hmask : mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (sparsePack b n mask x shift).testBit (p % b + shift (p / b)) = x.testBit p := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsubset (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro v hv
    obtain ⟨j, hj, ht, hpos⟩ := mem_shifted_block.mp hv
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at ht
    exact mem_shifted_block.mpr ⟨j, hj, ht.2, hpos⟩
  have hdf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hsubset i) (hsubset j)
  let i := p / b
  let t := p % b
  have ht : t < b := Nat.mod_lt _ hb
  have hpos : b * i + t = p := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have him : i ∈ Finset.range n := Finset.mem_range.mpr hp
  have hv : t + shift i ∈ bitSupport (g i) :=
    mem_shifted_block.mpr ⟨t, ht, hpos.symm ▸ hmask, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [← mem_bitSupport]
  change t + shift i ∈ bitSupport (∑ j ∈ Finset.range n, f j) ↔ _
  rw [bitSupport_sum_disjoint (Finset.range n) f hdf, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hm⟩
    have he : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis hj him hne)) (hsubset j hm) hv
    subst j
    obtain ⟨k, hk, hx, hki⟩ := mem_shifted_block.mp hm
    have heq : k = t := Nat.add_right_cancel hki
    rw [heq, hpos, Nat.testBit_and, hmask, Bool.and_true] at hx
    exact hx
  · intro hx
    refine ⟨i, him, mem_shifted_block.mpr ⟨t, ht, ?_, rfl⟩⟩
    rw [hpos, Nat.testBit_and, hx, hmask, Bool.and_self]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem blockBits_lt (b x i : ℕ) : blockBits b x i < 2 ^ b := by
  unfold blockBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_blockBits (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (b * n)) :
    pack b ((List.range n).map (blockBits b x)) = x := by
  let xs := (List.range n).map (blockBits b x)
  have hxs : ∀ z ∈ xs, z < 2 ^ b := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact blockBits_lt _ _ _
  change pack b xs = x
  apply Nat.eq_of_testBit_eq
  intro v
  let j := v / b
  let t := v % b
  have ht : t < b := Nat.mod_lt _ hb
  have hv : v = b * j + t := (Nat.mod_add_div v b).symm.trans (Nat.add_comm _ _)
  rw [hv, pack_testBit b xs hxs j t ht]
  by_cases hj : j < n
  · have hlen : j < (List.range n).length := by simpa using hj
    simp only [xs, List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_range,
      Option.map_some, Option.getD_some, blockBits, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.and_true]
  · have hlen : (List.range n).length ≤ j := by simpa using Nat.le_of_not_gt hj
    have hle : b * n ≤ b * j + t :=
      (Nat.mul_le_mul_left b (Nat.le_of_not_gt hj)).trans (Nat.le_add_right _ _)
    have hp : x < 2 ^ (b * j + t) := hx.trans_le (Nat.pow_le_pow_right (by decide) hle)
    simp only [xs, List.getElem?_map, List.getElem?_eq_none hlen, Option.map_none, Option.getD_none,
      Nat.zero_testBit, Nat.testBit_lt_two_pow hp]

/-- Combining adjacent blocks is exactly a raw word split at twice the
individual block width. -/
theorem pairedBlocks_of_word (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (2 * b * n)) :
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) = x := by
  calc
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) =
      pack (2 * b) ((List.range n).map (blockBits (2 * b) x)) := by
        unfold pairedBlocks
        apply congrArg (pack (2 * b))
        apply List.map_congr_left
        intro i hi
        have h₁ : b * (2 * i) = 2 * b * i := by ring
        have h₂ : b * (2 * i + 1) = 2 * b * i + b := by ring
        simp only [blockBits, h₁, h₂, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        let B := 2 ^ b
        let z := x / 2 ^ (2 * b * i)
        change B * (z / B % B) + z % B = z % 2 ^ (2 * b)
        rw [two_mul b, pow_add]
        change B * (z / B % B) + z % B = z % (B * B)
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd z (dvd_mul_right B B)]
        exact Nat.div_add_mod _ _
    _ = x := pack_blockBits _ _ _ (by omega) hx

theorem sum_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f (2 * i)) + (∑ i ∈ Finset.range n, f (2 * i + 1)) =
      ∑ i ∈ Finset.range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ac_rfl

/-- The two convolution sums are the even and odd terms of the same
sparse packing. Neither parity requires a traversal at query time. -/
theorem parity_sums_sparsePack (b n mask x : ℕ) (shift : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i) * 2 ^ shift (2 * i)) +
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i + 1) * 2 ^ shift (2 * i + 1)) =
    sparsePack b (2 * n) mask x shift := by
  simpa only [sparsePack, Nat.shiftLeft_eq] using
    sum_pairs n (fun i => blockBits b (x &&& mask) i * 2 ^ shift i)

theorem sparsePack_bound {b n mask x offset : ℕ} (shift : ℕ → ℕ)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hshift : ∀ i < n, b + shift i ≤ offset) :
    sparsePack b n mask x shift < 2 ^ offset := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsub (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro j hj
    obtain ⟨p, hp, hb, he⟩ := mem_shifted_block.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hb
    exact mem_shifted_block.mpr ⟨p, hp, hb.2, he⟩
  have hf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) :=
    fun i hi j hj hne => (hdis hi hj hne).mono (hsub i) (hsub j)
  have hsup : ∀ v ∈ bitSupport (sparsePack b n mask x shift), v < offset := by
    intro v hv
    change v ∈ bitSupport (∑ i ∈ Finset.range n, f i) at hv
    rw [bitSupport_sum_disjoint _ _ hf, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hm⟩ := hv
    obtain ⟨t, ht, _, rfl⟩ := mem_shifted_block.mp hm
    have hs := hshift i (Finset.mem_range.mp hi)
    omega
  have he : sparsePack b n mask x shift % 2 ^ offset = sparsePack b n mask x shift := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases hi : (sparsePack b n mask x shift).testBit i with
    | false => simp
    | true => simp [hsup i (mem_bitSupport.mpr hi)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

def offsetConfig {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  { c with pc := base + c.pc }

private theorem lookup_relocated (pre code post : Program) (pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.relocated pre.length) ++ post)[pre.length + pc]? =
      code[pc]?.map (Instr.relocated pre.length) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hm : pc < (code.map (Instr.relocated pre.length)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hm, List.getElem?_map]

/-- A relocated instruction has exactly the same register and heap
effect with or without surrounding code. -/
theorem step_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (hpc : c.status = .running → c.pc < code.length) :
    step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  rcases c with ⟨pc, mem, status⟩
  by_cases hc : status = .running
  · subst status
    have hp : pc < code.length := hpc rfl
    have hf := lookup_relocated pre code post pc hp
    have lookup : code[pc]? = some code[pc] := List.getElem?_eq_getElem hp
    rw [lookup, Option.map_some] at hf
    simp only [step, offsetConfig, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, hf, lookup]
    cases code[pc] <;> simp only [Instr.relocated, Nat.add_assoc]
    all_goals repeat first | rfl | (split <;> (try simp_all [Nat.add_assoc]))
  · simp [step, hc, offsetConfig]

/-- Run a verified fragment inside a larger program, as long as its
running states remain in the fragment. -/
theorem run_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hpc : ∀ k < n, (run junk code ω c k).status = .running →
      (run junk code ω c k).pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
      (run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω (offsetConfig pre.length c) n) =
      offsetConfig pre.length (step junk code ω (run junk code ω c n))
    rw [ih (fun k hk => hpc k (hk.trans (Nat.lt_succ_self _)))]
    exact step_relocated junk ω pre code post (run junk code ω c n) (hpc n (Nat.lt_succ_self _))


private theorem lookup_linked (pre code post : Program) (r dst pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.linked pre.length r dst) ++ post)[pre.length + pc]? =
      some (Instr.linked pre.length r dst code[pc]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hmap : pc < (code.map (Instr.linked pre.length r dst)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hmap, List.getElem?_map,
    List.getElem?_eq_getElem hpc]
  rfl

theorem step_linked_before_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hbefore : (step junk code ω c).status ≠ .halted) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  by_cases hr : c.status = .running
  · have old := List.getElem?_eq_getElem hp
    have hnot : code[c.pc] ≠ .halt := by
      intro hh
      exact hbefore (by simp [step, hr, old, hh])
    have hlink : Instr.linked pre.length r dst code[c.pc] = Instr.relocated pre.length code[c.pc] := by
      cases he : code[c.pc] with
      | halt => exact False.elim (hnot he)
      | _ => rfl
    have new := lookup_linked pre code post r dst c.pc hp
    have relocated := lookup_relocated pre code post c.pc hp
    rw [old, Option.map_some] at relocated
    have same : step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) =
        step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
          (offsetConfig pre.length c) := by
      simp only [step, offsetConfig, new, hlink, relocated]
    exact same.trans (step_relocated junk ω pre code post c (fun _ => hp))
  · simp [step, offsetConfig, hr]

theorem step_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hrun : c.status = .running) (hretn : (step junk code ω c).status = .halted)
    (hreg : c.mem.regs r ≠ .word 0) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) = ⟨dst, (step junk code ω c).mem, .running⟩ := by
  have old := List.getElem?_eq_getElem hp
  obtain ⟨ins, hins⟩ : ∃ ins, code[c.pc]? = some ins := ⟨code[c.pc], old⟩
  have hh : ins = .halt := by
    cases ins <;> simp [step, hrun, hins] at hretn ⊢
    all_goals repeat first | (solve | simp_all) | split at hretn
  subst ins
  have hi : code[c.pc] = .halt := Option.some.inj (old.symm.trans hins)
  have new := lookup_linked pre code post r dst c.pc hp
  rw [hi] at new
  simp only [step, offsetConfig, hrun, ne_eq, eq_self, not_true_eq_false, ↓reduceIte,
    hins, new, Instr.linked, if_neg hreg]

/-- Execute an independently verified fragment up to its first halt.
The linked version returns to the caller at that step with the same
memory, register values, and coin position. -/
theorem run_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (n : ℕ)
    (hpc : ∀ k ≤ n, (run junk code ω c k).pc < code.length)
    (hrun : ∀ k ≤ n, (run junk code ω c k).status = .running)
    (hhalt : (run junk code ω c (n + 1)).status = .halted)
    (hreg : (run junk code ω c n).mem.regs r ≠ .word 0) :
    run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) (n + 1) =
      ⟨dst, (run junk code ω c (n + 1)).mem, .running⟩ := by
  have heq (k : ℕ) (hk : k ≤ n) :
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) k =
        offsetConfig pre.length (run junk code ω c k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
            (offsetConfig pre.length c) k) =
          offsetConfig pre.length (step junk code ω (run junk code ω c k))
      rw [ih (Nat.le_of_succ_le hk)]
      exact step_linked_before_return junk ω pre code post r dst _ (hpc k (Nat.le_of_succ_le hk))
        (by
          have hh := hrun (k + 1) hk
          simp only [run, Function.iterate_succ_apply'] at hh
          rw [show (step junk code ω (run junk code ω c k)).status = .running from hh]
          decide)
  simp only [run, Function.iterate_succ_apply']
  change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
    (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
      (offsetConfig pre.length c) n) =
      ⟨dst, (step junk code ω (run junk code ω c n)).mem, .running⟩
  rw [heq n le_rfl]
  refine step_linked_return junk ω pre code post r dst _ (hpc n le_rfl) (hrun n le_rfl) ?_ hreg
  simpa only [run, Function.iterate_succ_apply'] using hhalt

/-- The ordinary fall-through and every branch destination stay inside
the fragment until it executes an explicit halt. -/
def Instr.inside (len pc : ℕ) : Instr → Prop
  | .halt => True
  | .bnz _ dst => pc + 1 < len ∧ dst < len
  | _ => pc + 1 < len

def ClosedFragment (code : Program) : Prop :=
  ∀ (pc : ℕ) (h : pc < code.length), code[pc].inside code.length pc

/-- Registers changed by an instruction. Heap writes do not change any
register except the destination of allocation. -/
def Instr.destination : Instr → Option ℕ
  | .const d _ | .mov d _ | .bin _ d _ _ | .msb d _ | .eq d _ _ | .load d _ _ |
    .alloc d _ | .unif d _ => some d
  | _ => none

def PrivateRegister (code : Program) (r : ℕ) : Prop :=
  ∀ ins ∈ code, ins.destination ≠ some r

private theorem step_inside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} (hsafe : ClosedFragment code) (c : Config w) (h : c.pc < code.length) :
    (step junk code ω c).pc < code.length := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    change pc < code.length at h
    obtain ⟨ins, old⟩ : ∃ ins, code[pc]? = some ins := ⟨code[pc], List.getElem?_eq_getElem h⟩
    have hi : code[pc] = ins := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans old)
    have hc := hsafe pc h
    rw [hi] at hc
    cases ins <;> simp [step, old, Instr.inside] at hc ⊢
    all_goals repeat first | exact h | exact hc | exact hc.1 | exact hc.2 | split
  · simpa [step, hr] using h

theorem run_closed_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hsafe : ClosedFragment code) (hc : c.pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  apply run_relocated
  have hpos (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  exact fun k _ _ => hpos k

private theorem step_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) :
    (step junk code ω c).mem.regs r = c.mem.regs r := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    cases h : code[pc]? with
    | none => simp [step, h]
    | some ins =>
      have hd := hreg ins (List.mem_of_getElem? h)
      cases ins <;> simp [step, h, Instr.destination] at hd ⊢
      all_goals repeat first | rfl | (solve | simp [Mem.setReg, Ne.symm hd, Function.update]) | split
  · simp [step, hr]

theorem run_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) (k : ℕ) :
    (run junk code ω c k).mem.regs r = c.mem.regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply']
    exact (step_private_register junk ω hreg _).trans ih

private theorem run_stops_permanently {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (code : Program) (c : Config w) (hc : c.status ≠ .running) (n : ℕ) :
    run junk code ω c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk code ω (run junk code ω c n) = c
    rw [ih]
    simp [step, hc]

/-- A closed fragment that halts can be linked from its proven standalone
contract. No instruction in the fragment may write the reserved register. -/
theorem link_halting_fragment {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst T : ℕ) (c : Config w)
    (hpc : c.pc < code.length) (hc : c.status = .running)
    (hsafe : ClosedFragment code) (hpriv : PrivateRegister code r)
    (hnonzero : c.mem.regs r ≠ .word 0) (hhalt : (run junk code ω c T).status = .halted) :
    ∃ t ≤ T,
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) t =
        ⟨dst, (run junk code ω c T).mem, .running⟩ := by
  let H : Halts junk code ω c := ⟨T, hhalt⟩
  let t := Nat.find H
  have htime : t ≤ T := Nat.find_min' H hhalt
  have hfix : (run junk code ω c t).status = .halted := Nat.find_spec H
  have hrun (k : ℕ) (hk : k < t) : (run junk code ω c k).status = .running := by
    let ck := run junk code ω c k
    by_contra hn
    have hsplit : run junk code ω c t = run junk code ω ck (t - k) := by
      have hsum : k + (t - k) = t := by omega
      conv_lhs => rw [← hsum]
      simp only [ck, run, Function.iterate_add_apply, Nat.add_comm k (t - k)]
    rw [hsplit, run_stops_permanently junk ω code ck hn] at hfix
    exact Nat.not_le_of_lt hk (Nat.find_min' H hfix)
  have hpc' (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hpc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  have hfinal : (run junk code ω c t).mem = (run junk code ω c T).mem := by
    have hsum : t + (T - t) = T := by omega
    conv_rhs => rw [← hsum]
    have hstep : run junk code ω c (t + (T - t)) =
        run junk code ω (run junk code ω c t) (T - t) := by
      simp only [run, Function.iterate_add_apply, Nat.add_comm t (T - t)]
    have hstop : (run junk code ω c t).status ≠ .running := by rw [hfix]; decide
    rw [hstep, run_stops_permanently junk ω code (run junk code ω c t) hstop]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by
    intro hzero
    rw [hzero] at hfix
    have hzero' : c.status = .halted := hfix
    rw [hc] at hzero'
    contradiction)
  refine ⟨t, htime, ?_⟩
  rw [← hfinal]
  have hh : (run junk code ω c (k + 1)).status = .halted := by simpa only [hk] using hfix
  simpa only [hk, Nat.succ_eq_add_one] using run_linked_return junk ω pre code post r dst c k
    (fun j _ => hpc' j) (fun j hj => hrun j (by omega)) hh
    (fun Hzero => hnonzero ((run_private_register junk ω hpriv c k).symm.trans Hzero))

end DynStrings.Supplement


namespace DynStrings.Supplement

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

/-- Finite check of branch destinations and the reserved return register. -/
def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  ((List.range code.length).all fun pc =>
    match code[pc]? with
    | some ins => decide (ins.inside code.length pc)
    | none => false) &&
  (code.all fun ins => decide (ins.destination ≠ some ret))

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  unfold checkLinkedFragment at h
  obtain ⟨hpc, hreg⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro pc hk
    have he := List.all_eq_true.mp hpc pc (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk] at he
    exact of_decide_eq_true he
  · intro ins hi
    exact of_decide_eq_true (List.all_eq_true.mp hreg ins hi)

/-- The compositional time and state certificate of a linked sequence.
Every individual run is the corresponding verified standalone fragment. -/
inductive FragmentSequenceTrace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ) :
    List Program → ℕ → Mem w → Mem w → Prop where
  | nil (m : Mem w) : FragmentSequenceTrace junk ω ret [] 0 m m
  | cons {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
      (hpc : 0 < code.length) (closed : ClosedFragment code)
      (priv : PrivateRegister code ret) (hreg : m.regs ret ≠ .word 0)
      (halting : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
      (tail : FragmentSequenceTrace junk ω ret rest T
        (run junk code ω ⟨0, m, .running⟩ t).mem out) :
      FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out

theorem FragmentSequenceTrace.consChecked {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragment_sound h
  exact .cons hne hpc hreg hret hs tail

/-- A trace can be linked through any nonzero register that its
fragments never write. The standalone runs themselves are unchanged. -/
theorem FragmentSequenceTrace.retarget {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret nextRet : ℕ} {codes : List Program} {T : ℕ} {m out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m out)
    (hframe : ∀ code ∈ codes, PrivateRegister code nextRet)
    (hret : m.regs nextRet ≠ .word 0) :
    FragmentSequenceTrace junk ω nextRet codes T m out := by
  induction tr with
  | nil m => exact .nil m
  | @cons code rest m out t T hp hc _ _ hh tail ih =>
    have hcode := hframe code (by simp)
    have hafter : (run junk code ω ⟨0, m, .running⟩ t).mem.regs nextRet ≠ .word 0 := by
      rw [run_private_register junk ω hcode]
      exact hret
    have htail : ∀ p ∈ rest, PrivateRegister p nextRet :=
      fun p hp => hframe p (List.mem_cons_of_mem _ hp)
    exact .cons hp hc hcode hret hh (ih htail hafter)

theorem run_add_steps {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem FragmentSequenceTrace.link {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out)
    (pre post : Program) :
    let fragment := linkSequence ret pre.length codes
    ∃ s ≤ T, run junk (pre ++ fragment ++ post) ω ⟨pre.length, m, .running⟩ s =
      ⟨pre.length + fragment.length, out, .running⟩ := by
  induction trace generalizing pre with
  | nil m =>
    exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons code rest m out t T hp hs hr hreg hhalt tail ih =>
    let head := code.map (Instr.linked pre.length ret (pre.length + code.length))
    let pr := pre ++ head
    let suffix := linkSequence ret pr.length rest
    have hprefix : pr.length = pre.length + code.length := by simp [pr, head]
    obtain ⟨a, ha, hrun⟩ := link_halting_fragment junk ω pre code (suffix ++ post)
      ret (pre.length + code.length) t ⟨0, m, .running⟩ hp rfl hs hr hreg hhalt
    have hrun' : run junk ((pr ++ suffix) ++ post) ω ⟨pre.length, m, .running⟩ a =
        ⟨pr.length, (run junk code ω ⟨0, m, .running⟩ t).mem, .running⟩ := by
      simpa only [List.append_assoc, offsetConfig, Nat.add_zero, pr, head, hprefix] using hrun
    obtain ⟨b, hb, htail⟩ := ih pr
    have hbody : linkSequence ret pre.length (code :: rest) = head ++ suffix := by
      dsimp only [linkSequence, suffix]
      rw [hprefix]
    have hfinal : pr.length + suffix.length =
        pre.length + (linkSequence ret pre.length (code :: rest)).length := by
      rw [hbody]
      simp only [pr, List.length_append, Nat.add_assoc]
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    have hjoin : pre ++ linkSequence ret pre.length (code :: rest) ++ post =
        pr ++ suffix ++ post := by
      rw [hbody]
      simp only [pr, List.append_assoc]
    rw [hjoin, run_add_steps, hrun', ← hfinal]
    exact htail

/-- Check that every register written by a fragment is below the boundary. -/
def writesBelow (code : Program) (bound : ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun i => decide (i < bound))).getD true

theorem writesBelow_private {code : Program} {bound r : ℕ}
    (h : writesBelow code bound = true) (hr : bound ≤ r) :
    PrivateRegister code r := by
  intro ins hi he
  have ht := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at ht
  exact Nat.not_lt_of_ge hr ht

theorem run_preserves_high {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {bound : ℕ} (h : writesBelow code bound = true)
    (c : Config w) (t : ℕ) (r : ℕ) (hr : bound ≤ r) :
    (run junk code ω c t).mem.regs r = c.mem.regs r :=
  run_private_register junk ω (writesBelow_private h hr) c t

/-- A finite write-set check supplies frame conditions even for routines
with occasional writes to high registers. -/
def writesAmong (code : Program) (registers : List ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun j => decide (j ∈ registers))).getD true

theorem run_preserves_outside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {registers : List ℕ} (h : writesAmong code registers = true)
    (start : Config w) (t j : ℕ) (hj : j ∉ registers) :
    (run junk code ω start t).mem.regs j = start.mem.regs j := by
  apply run_private_register junk ω _ start t
  intro ins hi he
  have hc := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at hc
  exact hj hc

theorem run_stable {w : ℕ} (junk : ℕ → ℕ → BitVec w) (code : Program) (ω : Coins)
    (c : Config w) (h : c.status ≠ .running) (t : ℕ) :
    run junk code ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add_steps, ih]
    simpa only [run, Function.iterate_one] using (show step junk code ω c = c by simp [step, h])


theorem FragmentSequenceTrace.append {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins} {ret : ℕ}
    {codes next : List Program} {T U : ℕ} {m mid out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m mid)
    (tail : FragmentSequenceTrace junk ω ret next U mid out) :
    FragmentSequenceTrace junk ω ret (codes ++ next) (T + U) m out := by
  induction tr with
  | nil m => simpa using tail
  | cons hp hs hpriv hreg hhalt tail₁ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons hp hs hpriv hreg hhalt (ih tail)

/-- Add a final halt and pad the time bound of an independently
verified sequence at any program address. -/
theorem FragmentSequenceTrace.haltAt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (pre : Program) :
    let body := linkSequence ret pre.length codes
    run junk (pre ++ body ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
      ⟨pre.length + body.length, out, .halted⟩ := by
  intro body
  let code := pre ++ body
  obtain ⟨s, hs, he⟩ := trace.link junk ω ret pre [.halt]
  have hstep : step junk (code ++ [.halt]) ω ⟨code.length, out, .running⟩ =
      ⟨code.length, out, .halted⟩ := by
    have hi : (code ++ [.halt])[code.length]? = some .halt := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp [step, hi]
  have he' : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ s =
      ⟨code.length, out, .running⟩ := by
    simpa only [code, List.length_append, body] using he
  have hrun : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (s + 1) =
      ⟨code.length, out, .halted⟩ := by
    rw [run_add_steps, he']
    exact hstep
  change run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
    ⟨pre.length + body.length, out, .halted⟩
  rw [show T + 1 = (s + 1) + ((T + 1) - (s + 1)) by omega, run_add_steps, hrun,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
  simp only [code, List.length_append]

theorem FragmentSequenceTrace.halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) :
    let code := linkSequence ret 0 codes
    run junk (code ++ [.halt]) ω ⟨0, m, .running⟩ (T + 1) =
      ⟨code.length, out, .halted⟩ := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using trace.haltAt junk ω ret []

end DynStrings.Supplement


namespace DynStrings.Supplement

namespace FusionFields

attribute [local irreducible] run

open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.first_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 ((x &&& L.mask) :: L.firstWords)
    let f := run junk packMaskedBlocks ω ⟨0, s, .running⟩ 12
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let u := x &&& L.mask
  let b := L.blockWidth
  let n := L.pairs
  let f0 := fun i => blockBits b u (2 * i)
  let f1 := fun i => blockBits b u (2 * i + 1)
  let g0 := fun i => 2 ^ L.shift (2 * i)
  let g1 := fun i => 2 ^ L.shift (2 * i + 1)
  let B := 2 ^ b - 1
  let G := 2 ^ L.maxShift
  have hu : u < 2 ^ (2 * b * n) := Nat.and_lt_two_pow _ h.mask_fit
  have hpair := pairedBlocks_of_word b n u h.block_pos hu
  have hf0 (i : ℕ) : f0 i ≤ B := by
    have t : f0 i < 2 ^ b := by
      dsimp only [f0, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hf1 (i : ℕ) : f1 i ≤ B := by
    have t : f1 i < 2 ^ b := by
      dsimp only [f1, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hg0 (i : ℕ) (hi : i < n) : g0 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hg1 (i : ℕ) (hi : i < n) : g1 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hB : B < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hG : G < 2 ^ b := Nat.pow_lt_pow_right (by decide) h.maxShift_lt
  let input := pairedBlocks b n f0 f1
  let mult := pairedBlocks b n (fun i => g0 (n - 1 - i)) (fun i => g1 (n - 1 - i))
  let expected := m.putWords 0 [input, mult, evenBlockMask b n, b, 2 * b * (n - 1), 2 ^ (2 * b) - 1]
  let v := run junk packMaskedBlocks ω ⟨0, expected, .running⟩ 12
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w ((∑ i ∈ Finset.range n, f0 i * g0 i) +
        ∑ i ∈ Finset.range n, f1 i * g1 i)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    packMaskedBlocks_correct junk ω m b n f0 g0 f1 g1 B G B G h.block_pos h.pairs_pos
      (fun i _ => hf0 i) hg0 (fun i _ => hf1 i) hg1 hB hG hB hG h.carry_bound h.input_fit
  have hsum : (∑ i ∈ Finset.range n, f0 i * g0 i) + (∑ i ∈ Finset.range n, f1 i * g1 i) =
      L.packed x := parity_sums_sparsePack b n L.mask x L.shift
  have hpair' : input = u := hpair
  have hstart : expected = s := by
    dsimp only [expected, s, ProjectionLayout.firstWords]
    rw [hpair'] <;> rfl
  have hrun : v = f := congrArg
    (fun mem => run junk packMaskedBlocks ω ⟨0, mem, .running⟩ 12) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) hsum), hout.2.2⟩

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.second_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 (L.packed x :: L.secondWords)
    let f := run junk reorderPackedBits ω ⟨0, s, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let b := L.blockWidth
  have hm : L.moved.length = L.positions.length := List.length_map _
  have hshift : ∀ i < 2 * L.pairs, b + L.shift i ≤ L.bitOffset :=
    fun i hi => (Nat.add_le_add_left (h.shifts_fit i hi) _).trans h.packed_fit
  have hp : L.packed x < 2 ^ L.bitOffset := sparsePack_bound L.shift h.disjoint hshift
  have hmove (p : ℕ) (hp : p ∈ L.positions) :
      p % b + L.shift (p / b) ≤ L.bitOffset := by
    have hb : p % b < b := Nat.mod_lt p h.block_pos
    exact (Nat.add_le_add_right hb.le _).trans (hshift (p / b) (h.support p hp).1)
  have hpm : ∀ j ∈ L.moved, j ≤ L.bitOffset := by
    intro j hj
    obtain ⟨p, hi, rfl⟩ := List.mem_map.mp hj
    exact hmove p hi
  let vals := L.moved.length
  let expected := m.putWords 0 [L.packed x, pack L.flagsWidth (L.moved.map fun p => 2 ^ (L.bitOffset - p)),
    L.bitOffset, ones L.flagsWidth vals, collector L.flagsWidth vals,
    L.flagsWidth * (vals - 1), 2 ^ vals - 1]
  let v := run junk reorderPackedBits ω ⟨0, expected, .running⟩ 7
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w (FusionTrie.project L.moved (L.packed x).testBit)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    reorderPackedBits_correct junk ω m L.flagsWidth L.bitOffset (L.packed x) L.moved
      h.offset_lt h.scatter_fit hp h.flags_fit (by simpa only [hm] using h.width_fit)
      (by simpa only [hm] using h.count_fit) hpm
  have ht : FusionTrie.project L.moved (L.packed x).testBit =
      FusionTrie.project L.positions x.testBit := by
    simp only [FusionTrie.project, ProjectionLayout.moved, List.map_map, Function.comp_def]
    apply congrArg (pack 1)
    apply List.map_congr_left
    intro p hp
    have hx := h.support p hp
    rw [show (L.packed x).testBit (p % b + L.shift (p / b)) = x.testBit p from
      sparsePack_testBit b (2 * L.pairs) L.mask x p L.shift h.block_pos hx.1 hx.2 h.disjoint]
  have hstart : expected = s := by
    dsimp only [expected, vals, s, ProjectionLayout.secondWords]
    rw [hm]
  have hrun : v = f := congrArg
    (fun mem => run junk reorderPackedBits ω ⟨0, mem, .running⟩ 7) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) ht), hout.2.2⟩

end FusionFields
end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {x : ℕ}
    (h : ProjectionReady a L x) (hreg : ∀ r, 10 ≤ r → b.regs r = a.regs r) :
    ProjectionReady b L x := by
  constructor
  · intro i hi
    rw [hreg _ (Nat.le_add_right ..)]
    exact h.first i hi
  · intro i hi
    rw [hreg _ (by omega)]
    exact h.second i hi
  · rw [hreg _ (by decide), h.mask]
  · rw [hreg _ (by decide), h.input]
  · rw [hreg _ (by decide)]
    exact h.ret

set_option maxHeartbeats 500000 in
private theorem loadFirstProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadFirstProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 0 ((x &&& L.mask) :: L.firstWords), .halted⟩ := by
  have h0 := h.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.first 4 (by simp [ProjectionLayout.firstWords])
  simp [ProjectionLayout.firstWords] at h0 h1 h2 h3 h4
  simp [loadFirstProjection, run, Function.iterate_succ_apply', step, h.mask, h.input,
    h0, h1, h2, h3, h4, ProjectionLayout.firstWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval, BitVec.ofNat_and]

set_option maxHeartbeats 500000 in
private theorem loadSecondProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadSecondProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 1 L.secondWords, .halted⟩ := by
  have h0 := h.second 0 (by simp [ProjectionLayout.secondWords])
  have h1 := h.second 1 (by simp [ProjectionLayout.secondWords])
  have h2 := h.second 2 (by simp [ProjectionLayout.secondWords])
  have h3 := h.second 3 (by simp [ProjectionLayout.secondWords])
  have h4 := h.second 4 (by simp [ProjectionLayout.secondWords])
  have h5 := h.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5
  simp [loadSecondProjection, run, Function.iterate_succ_apply', step,
    h0, h1, h2, h3, h4, h5, ProjectionLayout.secondWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval]

-- The linked code itself can be reused as a standalone subroutine.
theorem projectKey_low : writesBelow projectKey 10 = true := by decide

theorem projectKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (hV : L.Valid w)
    (h : ProjectionReady m L x) :
    let out := run junk projectKey ω ⟨0, m, .running⟩ 34
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  let a := run junk loadFirstProjection ω ⟨0, m, .running⟩ 7
  let b := run junk packMaskedBlocks ω ⟨0, a.mem, .running⟩ 12
  let c := run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7
  let d := run junk reorderPackedBits ω ⟨0, c.mem, .running⟩ 7
  have ha := loadFirstProjection_correct junk ω m L x h
  have ha' : a.mem = m.putWords 0 ((x &&& L.mask) :: L.firstWords) := congrArg Config.mem ha
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    simpa only [b, ha'] using hV.first_correct junk ω m x
  have hpa : ProjectionReady a.mem L x := h.copy
    (run_preserves_high junk ω (show writesBelow loadFirstProjection 10 = true by decide) _ 7)
  have hpb : ProjectionReady b.mem L x := hpa.copy
    (run_preserves_high junk ω (show writesBelow packMaskedBlocks 10 = true by decide) _ 12)
  have hc := loadSecondProjection_correct junk ω b.mem L x hpb
  have hc' : c.mem = b.mem.putWords 0 (L.packed x :: L.secondWords) := by
    change (run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7).mem = _
    rw [hc]
    change b.mem.putWords 1 L.secondWords = (b.mem.setReg 0 (.word (BitVec.ofNat w (L.packed x)))).putWords 1 L.secondWords
    rw [← hb.2.1, Mem.setReg_self_value]
  have hpc : ProjectionReady c.mem L x := hpb.copy
    (run_preserves_high junk ω (show writesBelow loadSecondProjection 10 = true by decide) _ 7)
  have hd : d.status = .halted ∧
      d.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      d.mem.heap = b.mem.heap ∧ d.mem.next = b.mem.next ∧ d.mem.coin = b.mem.coin := by
    simpa only [d, hc'] using hV.second_correct junk ω b.mem x
  have haH : a.status = .halted := congrArg Config.status ha
  have hcH : c.status = .halted := congrArg Config.status hc
  have checksA : ClosedFragment loadFirstProjection ∧ PrivateRegister loadFirstProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksB : ClosedFragment packMaskedBlocks ∧ PrivateRegister packMaskedBlocks 30 :=
    checkLinkedFragment_sound (by decide)
  have checksC : ClosedFragment loadSecondProjection ∧ PrivateRegister loadSecondProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksD : ClosedFragment reorderPackedBits ∧ PrivateRegister reorderPackedBits 30 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 30 projectionStages 33 m d.mem :=
    .cons (by decide) checksA.1 checksA.2 h.ret haH <|
    .cons (by decide) checksB.1 checksB.2 hpa.ret hb.1 <|
    .cons (by decide) checksC.1 checksC.2 hpb.ret hcH <|
    .cons (by decide) checksD.1 checksD.2 hpc.ret hd.1 (.nil _)
  have hf : run junk projectKey ω ⟨0, m, .running⟩ 34 =
      ⟨(linkSequence 30 0 projectionStages).length, d.mem, .halted⟩ := tr.halt junk ω 30
  dsimp only
  rw [hf]
  exact ⟨rfl, hd.2.1, hd.2.2.1.trans hb.2.2.1, hd.2.2.2.1.trans hb.2.2.2.1,
    hd.2.2.2.2.trans hb.2.2.2.2⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem KeyBlock.copy {w : ℕ} {a b : Mem w} {addr : ℕ} {keys : List ℕ}
    (h : KeyBlock a addr keys) (he : b.heap = a.heap) : KeyBlock b addr keys := by
  constructor
  · rw [he]
    exact h.contents
  · exact h.word_fit

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

/-- A zero result applies to the empty table. Otherwise the row has
the unique key matching the query in the compressed trie. -/
def MatchAnswer {w : ℕ} (keys : List ℕ) (x : ℕ) (out : Val w) : Prop :=
  (keys = [] ∧ out = .word 0) ∨
    ∃ (i : ℕ) (hi : i < keys.length), out = .word (BitVec.ofNat w (i + 1)) ∧
      FusionTrie.Matches keys.toFinset x keys[i]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- A don't-care position needs no copy of the raw key's bit.
The mutable row can always store zero in such a position. -/
theorem masked_row_match {keys : Finset ℕ} {x key : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hkey : key ∈ keys) :
    rowMatches (project cols x.testBit) (project cols (rowBranch keys key))
      (project cols (rowCare keys key)) ↔ Matches keys x key := by
  classical
  have h := projected_key_match (query := x) hc hkey
  change rowMatches (project cols x.testBit) (project cols key.testBit)
    (project cols (rowCare keys key)) ↔ Matches keys x key at h
  rw [← h, rowMatches_iff, rowMatches_iff]
  have he (j : ℕ) (hj : (project cols (rowCare keys key)).testBit j = true) :
      (project cols (rowBranch keys key)).testBit j = (project cols key.testBit).testBit j := by
    simp only [project_bit] at hj ⊢
    cases r : cols[j]? with
    | none => simp [r] at hj
    | some i =>
      have ht : rowCare keys key i = true := by simpa [r] using hj
      simp [r, rowBranch, ht]
  constructor
  · intro h j hj
    exact (h j hj).trans (he j hj)
  · intro h j hj
    exact (h j hj).trans (he j hj).symm

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
/-- With spare zero columns, wildcard matching still returns the full
trie's row. A fixed row width can be retained as columns are inserted. -/
theorem fixedWidthMaskedMatch_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (x r : ℕ) (hne : keys ≠ [])
    (hcols : Covers keys.toFinset columns) (hguard : columns.length < r)
    (hr : r ≤ w) (hfit : r * keys.length ≤ w) :
    let W := BitVec.ofNat w
    let q := project columns x.testBit
    let branches := keys.map (fun y => project columns (rowBranch keys.toFinset y))
    let cares := keys.map (fun y => project columns (rowCare keys.toFinset y))
    let start := m.putWords 0 [q, pack r branches, pack r cares, ones r keys.length,
      guards r keys.length, r]
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (W (i + 1)) ∧
        Matches keys.toFinset x keys[i] := by
  intro W q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hpow : 2 ^ columns.length ≤ 2 ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hB : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact (project_bound _ _).trans_le hpow
  have hC : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact (project_bound _ _).trans_le hpow
  have hQ : q < 2 ^ (r - 1) := (project_bound _ _).trans_le hpow
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset x keys[i] := by
    have hr := masked_row_match (x := x) hcols (List.mem_toFinset.mpr (List.getElem_mem hi))
    have hb : bs[i]? = some (project columns (rowBranch keys.toFinset keys[i])) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc : cs[i]? = some (project columns (rowCare keys.toFinset keys[i])) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb, hc]
    constructor
    · rintro ⟨b, c, eb, ec, hm⟩
      exact hr.mp ((Option.some.inj eb).symm ▸ (Option.some.inj ec).symm ▸ hm)
    · exact fun hm => ⟨_, _, rfl, rfl, hr.mpr hm⟩
  have hs := matchRows_correct junk ω m r q bs cs ((Nat.zero_le _).trans_lt hguard)
    hr (by simpa only [hbs] using hfit) (hbs.trans hcs.symm) hQ hB hC
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ keys.length, f.mem.regs 0 = .word (W k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧ (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, Mem.putWords, hbs] using hs
  obtain ⟨hf, hh, hn, hc, k, hk, hout, hmax, hselected⟩ := hspec
  have hp : 0 < keys.length := List.length_pos_iff.mpr hne
  obtain ⟨y, hy⟩ := exists_match keys.toFinset
    ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩ x
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy.1)
  have hmi : Matches keys.toFinset x keys[i] := by simpa only [he] using hy
  have hkp := (Nat.zero_le i).trans_lt (hmax i ((hrow i hi).mpr hmi))
  have hidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hk
  have heq : k - 1 + 1 = k := Nat.sub_add_cancel hkp
  exact ⟨hf, hh, hn, hc, k - 1, hidx, hout.trans (congrArg (fun n => Val.word (W n)) heq.symm),
    (hrow _ hidx).mp (hselected hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

theorem fixedMatchWords_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (keys columns : List ℕ) (x r : ℕ)
    (hcols : Covers keys.toFinset columns) (hwidth : columns.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) :
    let start := m.putWords 0 (project columns x.testBit :: fixedMatchWords keys columns r)
    let out := run junk matchRows ω ⟨0, start, .running⟩ 15
    out.status = .halted ∧ MatchAnswer keys x (out.mem.regs 0) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro start out
  by_cases hne : keys = []
  · subst keys
    let q := project columns x.testBit
    have hq : q < 2 ^ (r - 1) :=
      (project_bound columns x.testBit).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hr : 0 < r := by omega
    have h := matchRows_correct junk ω m r q [] [] hr hrw (by simp) rfl hq (by simp) (by simp)
    obtain ⟨hh, hm, hn, hc, k, hk, ho, _, _⟩ := h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨hh, Or.inl ⟨rfl, ho⟩, hm, hn, hc⟩
  · obtain ⟨hhalt, hheap, hnext, hcoin, hmatch⟩ :=
      fixedWidthMaskedMatch_correct junk ω m keys columns x r hne hcols hwidth hrw hfit
    exact ⟨hhalt, Or.inr hmatch, hheap, hnext, hcoin⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_band_shr (r d lo : ℕ) (xs : List ℕ) (hex : ∀ x ∈ xs, 2 ^ d ∣ x) :
    (pack r xs <<< lo) >>> d = pack r (xs.map (· >>> d)) <<< lo := by
  let ys := xs.map (· >>> d)
  have he : ys.map (2 ^ d * ·) = xs := by
    dsimp only [ys]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_def, id_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel' (hex x hx)
  have hp : pack r xs = 2 ^ d * pack r ys := by
    rw [pack_mul_map, he]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp, Nat.mul_assoc,
    Nat.mul_comm (2 ^ d), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def shiftBandDigit (right : Bool) (d x : ℕ) : ℕ :=
  if right then x >>> d else x <<< d

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def keepBelow (i x : ℕ) : ℕ := x &&& (2 ^ i - 1)

def keepAtOrAbove (i x : ℕ) : ℕ := x ^^^ keepBelow i x

def insertZeroBit (i x : ℕ) : ℕ := keepBelow i x ^^^ (keepAtOrAbove i x <<< 1)

def insertPackedZeroColumn : Program :=
  [.const 3 1, .bin .shl 4 3 1, .bin .sub 4 4 3, .bin .mul 4 4 2,
   .bin .and 5 0 4, .bin .xor 0 0 5, .bin .shl 0 0 3, .bin .xor 0 5 0, .halt]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_mark (cols : List ℕ) (p col : ℕ)
    (hcol : ∀ i, cols[i]? = some p ↔ i = col) (value : Bool) :
    project cols (fun i => decide (i = p) && value) = if value then 2 ^ col else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [project_bit]
  cases value
  · cases cols[i]? <;> simp
  · rcases h : cols[i]? with _ | q
    · have hne : i ≠ col := by intro he; have e := (hcol i).mpr he; rw [h] at e; contradiction
      simp [Ne.symm hne]
    · have he : q = p ↔ i = col := by simpa only [h, Option.some.injEq] using hcol i
      change (decide (q = p) && true) = (2 ^ col).testBit i
      simp [he, Nat.testBit_two_pow, eq_comm (a := col)]

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

/-- Replace every cared-for bit at or below the pivot by a wildcard.
The remaining masked tests match exactly the selected prefix block. -/
theorem prefix_row_match {keys : Finset ℕ} {first key p : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project cols first.testBit) (project cols (rowBranch keys key))
        (project cols (fun i => decide (p < i) && rowCare keys key i)) ↔
      agreeAbove first key p := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro matched i hi care
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hc key hk i care)
    have hbit := matched j
    simp only [project_bit, hj, Option.map_some, Option.getD_some] at hbit
    have hcare : rowCare keys key i = true := decide_eq_true care
    simpa [hi, hcare, rowBranch] using hbit
  · intro matchPrefix j hj
    simp only [project_bit] at hj ⊢
    rcases h : cols[j]? with _ | i
    · simp [h] at hj
    · simp only [h, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      simpa [h, rowBranch, hj.2] using matchPrefix i hj.1 (of_decide_eq_true hj.2)

/-- In sorted column order, the raw prefix filter is one contiguous
mask on the projected row. -/
theorem project_above_pivot {cols : List ℕ} (p col : ℕ) (f : ℕ → Bool)
    (hord : ∀ j i, cols[j]? = some i → (p < i ↔ col < j)) :
    project cols (fun i => decide (p < i) && f i) =
      keepAtOrAbove (col + 1) (project cols f) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [keepAtOrAbove, Nat.testBit_xor, keepBelow, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, project_bit]
  rcases h : cols[j]? with _ | i
  · simp
  · simp only [Option.map_some, Option.getD_some, hord j i h]
    by_cases hj : col < j
    · simp [hj, show ¬ j < col + 1 by omega]
    · simp [hj, show j < col + 1 by omega]

/-- The selected raw position and its index determine the same strict
upper range in a sorted array of distinct significant positions. -/
theorem above_pivot_iff_index {cols : List ℕ} {p col : ℕ}
    (hs : cols.Pairwise (· < ·)) (hp : cols[col]? = some p)
    {j i : ℕ} (hj : cols[j]? = some i) :
    p < i ↔ col < j := by
  obtain ⟨hcol, hpos⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hrow, hraw⟩ := List.getElem?_eq_some_iff.mp hj
  have hs' := List.pairwise_iff_getElem.mp hs
  constructor
  · intro h
    by_contra! hle
    rcases Nat.lt_or_eq_of_le hle with hlt | he
    · have hreverse := hs' j col hrow hcol hlt
      rw [hraw, hpos] at hreverse
      omega
    · subst j
      have he := Option.some.inj (hp.symm.trans hj)
      omega
  · intro h
    rw [← hpos, ← hraw]
    exact hs' col j hcol hrow h

private theorem zipWith_mapped_rows {α β γ δ : Type*} (op : β → γ → δ)
    (f : α → β) (g : α → γ) (rows : List α) :
    (rows.map f).zipWith op (rows.map g) = rows.map (fun k => op (f k) (g k)) := by
  induction rows with
  | nil => rfl
  | cons k rows ih => simp [ih]

/-- One parallel wildcard match produces the guard bits for the whole
prefix block. Shifting the result down turns it into the update mask. -/
theorem prefix_update_mask {keys : Finset ℕ} {first p : ℕ}
    (rows columns : List ℕ) (r col : ℕ) (hc : Covers keys columns)
    (hf : first ∈ keys) (hk : ∀ k ∈ rows, k ∈ keys) (hr : 0 < r)
    (hwidth : columns.length < r) (hcol : col < r)
    (hord : ∀ j i, columns[j]? = some i → (p < i ↔ col < j)) :
    let q := project columns first.testBit
    let b := rows.map (fun k => project columns (rowBranch keys k))
    let c := rows.map (fun k => keepAtOrAbove (col + 1) (project columns (rowCare keys k)))
    let rep := ones r rows.length
    let g := guards r rows.length
    let dif := ((q * rep) ^^^ pack r b) &&& pack r c
    let mask := (((dif + g) - rep) ^^^ g) &&& g
    mask >>> (r - 1 - col) =
      pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0)) := by
  intro q b c rep g dif mask
  have hfit (f : ℕ → Bool) : project columns f < 2 ^ (r - 1) :=
    (project_bound columns f).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbs : ∀ x ∈ b, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hfit _
  have hcs : ∀ x ∈ c, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [← project_above_pivot p col _ hord]
    exact hfit _
  have stepMatch := match_mask r q b c hr (by simp [b, c]) (hfit _) hbs hcs
  dsimp only at stepMatch
  have hmask :
      mask = pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0)) := by
    have he : b.zipWith (fun x y => if rowMatches q x y then 2 ^ (r - 1) else 0) c =
        rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0) := by
      dsimp only [b, c]
      rw [zipWith_mapped_rows]
      apply List.map_congr_left
      intro k hmem
      rw [← project_above_pivot p col _ hord]
      simp [q, prefix_row_match hc hf (hk k hmem)]
    rw [he] at stepMatch
    simpa [mask, dif, g, rep, b] using stepMatch
  rw [hmask]
  have hd : ∀ x ∈ rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0),
      2 ^ (r - 1 - col) ∣ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    split
    · exact pow_dvd_pow _ (by omega)
    · exact dvd_zero _
  have hshift := pack_band_shr r (r - 1 - col) 0 _ hd
  simp only [Nat.shiftLeft_zero, List.map_map] at hshift
  rw [hshift]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_apply]
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
    congr 1
    omega
  · simp

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_get_field (r : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hx : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> (r * i)) &&& (2 ^ r - 1) = xs[i] := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : j < r
  · simp only [hj, decide_true, Bool.and_true]
    rw [pack_testBit r xs hx i j hj, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hpow := (hx _ (List.getElem_mem hi)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [Nat.testBit_lt_two_pow hpow]
    simp [hj]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem blockSizes_congr {w : ℕ} {a b : Mem w} (h : a.heap = b.heap) :
    blockSizes a = blockSizes b := by
  unfold blockSizes
  rw [h]


theorem SlottedKeyBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (he : n.heap = m.heap) :
    SlottedKeyBlock n addr slots keys := ⟨by rw [he]; exact h.contents, h.distinct, h.wordFit⟩

theorem SlottedKeyBlock.length_eq {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) : slots.length = keys.length := by
  obtain ⟨_, _, _, hl⟩ := h.contents
  exact hl.length_eq

theorem readSlottedKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys)
    (hiReg : m.regs 0 = .word (BitVec.ofNat w i))
    (hslots : m.regs 1 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w s)) (hptr : m.regs 3 = .ptr addr) :
    let out := run junk readSlottedKey ω ⟨0, m, .running⟩ 8
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w keys[i]) := by
  intro out
  let W := BitVec.ofNat w
  obtain ⟨block, hheap, _, hmap⟩ := h.contents
  have hil : i < slots.length := hmap.length_eq.symm ▸ hi
  obtain ⟨hsize, hread⟩ := hmap.get hil hi
  change slots[i] < block.size at hsize
  change block.data slots[i] = .word (W keys[i]) at hread
  have hprod : s ≤ s * slots.length := by simpa using Nat.mul_le_mul_left s (show 1 ≤ slots.length by omega)
  have hsw : s ≤ w := hprod.trans hfit
  have hpos : 0 < w := hs.trans_le hsw
  have hsword : s < 2 ^ w := hsw.trans_lt Nat.lt_two_pow_self
  have hbitpos : s * i < 2 ^ w :=
    ((Nat.mul_le_mul_left _ hil.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hpacked : pack s slots < 2 ^ w :=
    (pack_bound s slots hslot).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hiFit : slots[i] < 2 ^ w :=
    (hslot _ (List.getElem_mem hil)).trans_le (Nat.pow_le_pow_right (by decide) hsw)
  have hidx : (W slots[i]).toNat = slots[i] := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFit]
  have hmul : W i * W s = W (s * i) := by rw [Nat.mul_comm s i]; exact BitVec.ofNat_mul_ofNat _ _
  have hshr : W (pack s slots) >>> (W (s * i)).toNat = W (pack s slots >>> (s * i)) :=
    word_shr w _ _ hpacked hbitpos
  have hmask : 1#w <<< (W s).toNat - 1#w = W (2 ^ s - 1) := word_mask w s hpos hsword
  have hfield : W (pack s slots >>> (s * i)) &&& W (2 ^ s - 1) = W slots[i] := by
    rw [← BitVec.ofNat_and, pack_get_field s slots i hil hslot]
  dsimp only [W] at hmul hshr hmask hfield hidx hread
  simp [out, run, Function.iterate_succ_apply', readSlottedKey, step, Mem.setReg, Function.update,
    BinOp.eval, hiReg, hslots, hwidth, hptr, hheap, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.toNat_shiftLeft, -BitVec.toNat_sub, hmul, hshr, hmask, hfield, hidx, hsize, hread]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (i p s addr : ℕ) (hw : 0 < w)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) (hptr : m.regs 29 = .ptr addr)
    (hpack : m.regs 33 = .word (BitVec.ofNat w p)) (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) :
    let a := ((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, p, s]
    run junk loadSlotWitness ω ⟨0, m, .running⟩ 7 = ⟨6, a.setReg 3 (.ptr addr), .halted⟩ := by
  have hs : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _), Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, loadSlotWitness, hrow, hptr, hpack, hwidth,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, hs]

attribute [local irreducible] run

theorem readSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys) (hptr : m.regs 29 = .ptr addr)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1)))
    (hpack : m.regs 33 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) (hret : m.regs 31 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk readSlotWitness ω ⟨0, m, .running⟩ 16
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W keys[i]) ∧ out.mem.regs 8 = .word (W (i + 1)) := by
  intro W out
  have hlen : 1 ≤ slots.length := by rw [h.length_eq]; omega
  have hsw : s ≤ w :=
    (show s ≤ s * slots.length by simpa using Nat.mul_le_mul_left s hlen).trans hfit
  have hw : 0 < w := hs.trans_le hsw
  let load := run junk loadSlotWitness ω ⟨0, m, .running⟩ 7
  let a := (((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, pack s slots, s]).setReg 3 (.ptr addr)
  have ha : load = ⟨6, a, .halted⟩ :=
    loadSlotWitness_correct junk ω m i (pack s slots) s addr hw hrow hptr hpack hwidth
  let b := run junk readSlottedKey ω ⟨0, a, .running⟩ 8
  have hc : b.status = .halted ∧ b.mem.heap = a.heap ∧ b.mem.next = a.next ∧ b.mem.coin = a.coin ∧
      b.mem.regs 0 = .word (W keys[i]) := by
    apply readSlottedKey_correct junk ω a addr slots keys s i hi hs hfit hslot
    · exact h.copy (by simp [a, Mem.setReg])
    all_goals simp [a, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hb, hbH, hbN, hbC, hbO⟩ := hc
  have hpr : a.regs 31 ≠ .word 0 := by
    simpa [a, Mem.setReg, Function.update, Mem.putWords] using hret
  have hi8 : b.mem.regs 8 = .word (W (i + 1)) := by
    have he := run_preserves_high junk ω (show writesBelow readSlottedKey 7 = true by decide)
      ⟨0, a, .running⟩ 8 8 (by decide)
    change b.mem.regs 8 = a.regs 8 at he
    rw [he]
    simp [a, W, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hc₁, hp₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment loadSlotWitness 31 = true by decide)
  obtain ⟨hc₂, hp₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlottedKey 31 = true by decide)
  have tail : FragmentSequenceTrace junk ω 31 [readSlottedKey] 8 load.mem b.mem := by
    rw [ha]
    exact .cons (by decide) hc₂ hp₂ hpr hb (.nil _)
  have trace : FragmentSequenceTrace junk ω 31 slotWitnessStages 15 m b.mem :=
    .cons (by decide) hc₁ hp₁ hret (by change load.status = .halted; rw [ha]) tail
  have hOut : out = ⟨(linkSequence 31 0 slotWitnessStages).length, b.mem, .halted⟩ :=
    trace.halt junk ω 31
  rw [hOut]
  exact ⟨rfl, by simpa [a, Mem.setReg] using hbH, by simpa [a, Mem.setReg] using hbN,
    by simpa [a, Mem.setReg] using hbC, hbO, hi8⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The mutable row matrices and rank-order slot list describe the same
keys, and the projection descriptor supplies the current column order. -/
structure SlottedLookupReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (addr r s x : ℕ) : Prop where
  project : ProjectionReady m L x
  rows : WordBundle m 21 (fixedMatchWords keys L.positions r)
  keyPointer : m.regs 29 = .ptr addr
  outerReturn : m.regs 31 ≠ .word 0
  slotWord : m.regs 33 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 34 = .word (BitVec.ofNat w s)
  keyBlock : SlottedKeyBlock m addr slots keys

def mutableLookupStages : List Program := matchStages ++ [confirmSlottedRow]

def lookupSlottedNode : Program := linkSequence 31 0 mutableLookupStages ++ [.halt]

private theorem checkSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (x y i : ℕ) (hw : 0 < w) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x)) (hkey : m.regs 0 = .word (BitVec.ofNat w y))
    (hindex : m.regs 8 = .word (BitVec.ofNat w (i + 1))) :
    let out := run junk checkSlotWitness ω ⟨0, m, .running⟩ 6
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w (if y = x then i + 1 else 0)) := by
  have he : BitVec.ofNat w y = BitVec.ofNat w x ↔ y = x := by
    constructor
    · intro h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat h
    · exact congrArg (BitVec.ofNat w)
  by_cases hh : y = x <;>
    simp [run, Function.iterate_succ_apply', step, checkSlotWitness, hquery, hkey, hindex, he,
      Mem.setReg, Function.update, hh, hw.ne']

attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
theorem confirmSlottedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys slots : List ℕ) (addr s x : ℕ) (hw : 0 < w) (hn : keys.length ≤ w) (hx : x < 2 ^ w)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (hBlock : SlottedKeyBlock m addr slots keys) (hptr : m.regs 29 = .ptr addr)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x))
    (hpack : m.regs 33 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 34 = .word (BitVec.ofNat w s))
    (hret : m.regs 31 ≠ .word 0) (hmatch : MatchAnswer keys x (m.regs 0)) :
    let f := run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  rcases hmatch with ⟨hempty, hzero⟩ | ⟨i, hi, hrow, hmatch⟩
  · have hstep : run junk confirmSlottedRow ω ⟨0, m, .running⟩ 2 = ⟨1, m, .halted⟩ := by
      simp [run, Function.iterate_succ_apply', step, confirmSlottedRow, hzero]
    have hf : f = ⟨1, m, .halted⟩ := by
      change run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24 = _
      rw [show 24 = 2 + 22 by decide, run_add_steps, hstep, run_stable _ _ _ _
        (show Status.halted ≠ Status.running by decide)]
    rw [hf]
    exact ⟨rfl, Or.inl ⟨by simp [hempty], hzero⟩, rfl, rfl, rfl⟩
  · let a := run junk readSlotWitness ω ⟨0, m, .running⟩ 16
    let y := keys[i]
    obtain ⟨ha, ham, han, hac, hay, hai⟩ :=
      readSlotWitness_correct junk ω m addr slots keys s i hi hs hfit hslot hBlock hptr hrow hpack hwidth hret
    have preserve : ∀ j, 10 ≤ j → a.mem.regs j = m.regs j :=
      fun j hj => run_preserves_high junk ω (show writesBelow readSlotWitness 10 = true by decide)
        ⟨0, m, .running⟩ 16 j hj
    have haq : a.mem.regs 28 = .word (BitVec.ofNat w x) := by rw [preserve _ (by decide), hquery]
    have har : a.mem.regs 31 ≠ .word 0 := by rw [preserve _ (by decide)]; exact hret
    have hy : y < 2 ^ w := hBlock.wordFit _ (List.getElem_mem hi)
    let b := run junk checkSlotWitness ω ⟨0, a.mem, .running⟩ 6
    obtain ⟨hb, hbm, hbn, hbc, hbr⟩ := checkSlotWitness_correct junk ω a.mem x y i hw hx hy haq hay hai
    obtain ⟨s₁, p₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlotWitness 31 = true by decide)
    obtain ⟨s₂, p₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment checkSlotWitness 31 = true by decide)
    have ht : FragmentSequenceTrace junk ω 31 confirmSlotStages 22 m b.mem :=
      .cons (by decide) s₁ p₁ hret ha (.cons (by decide) s₂ p₂ har hb (.nil _))
    let pre : Program := [.bnz 0 2, .halt]
    have htail : run junk confirmSlottedRow ω ⟨2, m, .running⟩ 23 =
        ⟨2 + (linkSequence 31 2 confirmSlotStages).length, b.mem, .halted⟩ :=
      ht.haltAt junk ω 31 pre
    have hnonzero : m.regs 0 ≠ .word 0#w := by
      have hf : i + 1 < 2 ^ w := (Nat.succ_le_of_lt hi).trans_lt (hn.trans_lt Nat.lt_two_pow_self)
      rw [hrow]
      intro h
      have he := congrArg BitVec.toNat (Val.word.inj h)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at he
    have hhead : run junk confirmSlottedRow ω ⟨0, m, .running⟩ 1 = ⟨2, m, .running⟩ := by
      simp [run, step, confirmSlottedRow, hnonzero]
    have hf : f = ⟨2 + (linkSequence 31 2 confirmSlotStages).length, b.mem, .halted⟩ := by
      change run junk confirmSlottedRow ω ⟨0, m, .running⟩ 24 = _
      rw [show 24 = 1 + 23 by decide, run_add_steps, hhead, htail]
    rw [hf]
    refine ⟨rfl, ?_, hbm.trans ham, hbn.trans han, hbc.trans hac⟩
    by_cases he : y = x
    · exact Or.inr ⟨i, hi, he, by simpa [he] using hbr⟩
    · have hnot : x ∉ keys := by
        intro hm
        have hs : FusionTrie.Matches keys.toFinset x x := ⟨List.mem_toFinset.mpr hm, by simp⟩
        exact he (FusionTrie.matches_unique hmatch hs)
      exact Or.inl ⟨hnot, by simpa [he] using hbr⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

private theorem filter_length_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    (keys.filter fun x => decide (x < keys[i])).length = i := by
  induction keys generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hnone : (tail.filter fun x => decide (x < head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using (Nat.not_lt_of_le (hhead a ha).le)
      simp [hnone]
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hfirst := hhead tail[i] (List.getElem_mem hi')
      have he := ih htail i hi'
      simp [List.getElem_cons_succ, hfirst, he]

/-- A row in strict order has its physical row number as strict rank. -/
theorem strict_rank_at_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    keyRank keys.toFinset keys[i] = i := by
  unfold keyRank
  have hnd : keys.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  let p := fun (a : ℕ) => decide (a < keys[i])
  have he : (keys.filter p).toFinset = keys.toFinset.filter (· < keys[i]) := by
    ext a
    simp [p]
  rw [← he, List.toFinset_card_of_nodup (hnd.filter p)]
  exact filter_length_row keys h i hi

/-- Form the second query by taking the extreme bits below the first
mismatch. An exact hit leaves the query unchanged. -/
def secondRankQuery (x first : ℕ) : ℕ :=
  if first < x then setBelow x (branchBit x first) else clearBelow x (branchBit x first)

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A later fragment may reuse all query parameters after changing
scratch registers and leaving the key storage intact. -/
theorem SlottedLookupReady.copy {w : ℕ} {m n : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {addr r s x : ℕ}
    (h : SlottedLookupReady m L keys slots addr r s x) (hm : n.heap = m.heap)
    (hr : ∀ j, 10 ≤ j → n.regs j = m.regs j) :
    SlottedLookupReady n L keys slots addr r s x := by
  refine ⟨h.project.copy hr, ?_, ?_, ?_, ?_, ?_, h.keyBlock.copy hm⟩
  · intro i hi
    rw [hr _ (by omega)]
    exact h.rows i hi
  · rw [hr _ (by decide)]; exact h.keyPointer
  · rw [hr _ (by decide)]; exact h.outerReturn
  · rw [hr _ (by decide)]; exact h.slotWord
  · rw [hr _ (by decide)]; exact h.slotWidth

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def outsidePack (b n mask skip : ℕ) (shift : ℕ → ℕ) : ℕ :=
  ∑ j ∈ (Finset.range n).erase skip, blockBits b mask j <<< shift j

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

def outsideShiftWord (L : ProjectionLayout) (skip : ℕ) : ℕ :=
  shiftWord L.blockWidth L.pairs (Function.update (fun i => 2 ^ L.shift i) skip 0)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem word_udiv {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x / y) := by
  have hr := (Nat.div_le_self x y).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hr]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Build the repeated low-bit word from its geometric-sum formula. The
formula also covers zero rows. -/
theorem repeat_word_division (width count : ℕ) (hw : 0 < width) :
    (2 ^ (width * count) - 1) / (2 ^ width - 1) = ones width count := by
  have hd : 2 ^ width - 1 + 1 = 2 ^ width := Nat.sub_add_cancel (Nat.two_pow_pos width)
  have hprod : 2 ^ (width * count) = (2 ^ width - 1) * ones width count + 1 := by
    induction count with
    | zero => simp [ones, pack]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih]
      change ((2 ^ width - 1) * ones width k + 1) * 2 ^ width =
        (2 ^ width - 1) * (2 ^ width * ones width k + 1) + 1
      have hbase : ((2 ^ width - 1) + 1) * 2 ^ width = 2 ^ width * 2 ^ width :=
        congrArg (· * 2 ^ width) hd
      nlinarith only [hd, hbase]
  have hpos : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hw.ne')
  rw [hprod, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hpos]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

open scoped BigOperators

theorem ones_range (width count : ℕ) :
    ones width count = ∑ i ∈ Finset.range count, 2 ^ (width * i) := by
  have hrepl : List.replicate count 1 = (List.range count).map (fun _ => (1 : ℕ)) := by
    simp
  unfold ones
  rw [hrepl, pack_range]
  simp

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionRepairReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {p r n : ℕ}
    (h : ProjectionRepairReady a L p r n) (he : ∀ i, 20 ≤ i → b.regs i = a.regs i) :
    ProjectionRepairReady b L p r n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.weights
  · rw [he _ (by decide)]; exact h.blockWidth
  · rw [he _ (by decide)]; exact h.pairs
  · rw [he _ (by decide)]; exact h.newBit
  · rw [he _ (by decide)]; exact h.evenMask
  · rw [he _ (by decide)]; exact h.productOffset
  · rw [he _ (by decide)]; exact h.productMask
  · rw [he _ (by decide)]; exact h.selectorWidth
  · rw [he _ (by decide)]; exact h.selectorRepeat
  · rw [he _ (by decide)]; exact h.selectorGuard
  · rw [he _ (by decide)]; exact h.selectorWeights
  · rw [he _ (by decide)]; exact h.ret

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- The reordering multiplier of one selected bit. Its exponent is
the distance from its packed position to the extraction position. -/
def reorderFactor (b offset : ℕ) (shift : ℕ → ℕ) (p : ℕ) : ℕ :=
  2 ^ (offset - (p % b + shift (p / b)))

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def reorderFields (L : ProjectionLayout) : List ℕ :=
  L.positions.map (reorderFactor L.blockWidth L.bitOffset L.shift)

theorem ProjectionLayout.reorderHead_eq (L : ProjectionLayout) :
    L.secondWords.head? = some (pack L.flagsWidth (reorderFields L)) := by
  simp only [ProjectionLayout.secondWords, ProjectionLayout.moved, reorderFields,
    List.map_map, Function.comp_def, List.head?_cons]
  rfl

theorem reorderFactor_fit {w : ℕ} {L : ProjectionLayout} (h : L.Valid w) (p : ℕ) :
    reorderFactor L.blockWidth L.bitOffset L.shift p < 2 ^ L.flagsWidth :=
  Nat.pow_lt_pow_right (by decide) ((Nat.sub_le _ _).trans_lt h.offset_lt)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def positionsBeforeBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b < j)

def positionsInBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b = j)

def positionsAfterBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (j < p / b)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Packed raw significant positions, in increasing order. This supports
both the new column rank and the endpoints of a changed projection block. -/
structure PositionRankReady {w : ℕ} (m : Mem w) (positions : List ℕ) (r : ℕ) : Prop where
  positionsWord : m.regs 70 = .word (BitVec.ofNat w (pack r positions))
  repeatWord : m.regs 71 = .word (BitVec.ofNat w (ones r positions.length))
  guardWord : m.regs 72 = .word (BitVec.ofNat w (guards r positions.length))
  fieldWidth : m.regs 73 = .word (BitVec.ofNat w r)
  ret : m.regs 68 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def readHeaderCells {w : ℕ} (m : Mem w) (block : Block w) (dst source : ℕ) : ℕ → Mem w
  | 0 => m
  | n + 1 =>
    readHeaderCells ((m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source))
      block (dst + 1) (source + 1) n

theorem readHeaderCells_frame {w : ℕ} (m : Mem w) (block : Block w) (dst source n : ℕ) :
    (readHeaderCells m block dst source n).heap = m.heap ∧
      (readHeaderCells m block dst source n).next = m.next ∧
      (readHeaderCells m block dst source n).coin = m.coin := by
  induction n generalizing m dst source with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ih _ _ _

theorem readHeaderCells_outside {w : ℕ} (m : Mem w) (block : Block w) (dst source n r : ℕ)
    (hr : r ≠ 9) (hout : r < dst ∨ dst + n ≤ r) :
    (readHeaderCells m block dst source n).regs r = m.regs r := by
  induction n generalizing m dst source with
  | zero => rfl
  | succ n ih =>
    have hne : r ≠ dst := by rcases hout <;> omega
    have htail : r < dst + 1 ∨ dst + 1 + n ≤ r := by rcases hout <;> omega
    rw [readHeaderCells, ih _ _ _ htail]
    simp [Mem.setReg, Function.update, hr, hne]

theorem readHeaderCells_value {w : ℕ} (m : Mem w) (block : Block w) (dst source n i : ℕ)
    (hdst : 9 < dst) (hi : i < n) :
    (readHeaderCells m block dst source n).regs (dst + i) = block.data (source + i) := by
  induction n generalizing m dst source i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, readHeaderCells]
      rw [readHeaderCells_outside _ _ _ _ _ _ hdst.ne' (Or.inl (by omega))]
      simp [Mem.setReg, Function.update]
    | succ i =>
      rw [readHeaderCells, show dst + (i + 1) = dst + 1 + i by omega, ih _ _ _ i (by omega) (by omega)]
      rw [show source + 1 + i = source + (i + 1) by omega]

private theorem loadHeaderCell_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hsize : source < block.size) (hword : source < 2 ^ w) :
    run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadHeaderCell, hptr, hheap, hsize,
    Nat.mod_eq_of_lt hword, Mem.setReg, Function.update]

private theorem loadHeaderCell_closed (dst source : ℕ) :
    ClosedFragment (loadHeaderCell dst source) := by
  intro pc hpc
  have h : pc = 0 ∨ pc = 1 ∨ pc = 2 := by
    change pc < 3 at hpc
    omega
  rcases h with rfl | rfl | rfl <;> simp [loadHeaderCell, Instr.inside]

private theorem loadHeaderCell_private (dst source : ℕ) (hr : dst < 32) :
    PrivateRegister (loadHeaderCell dst source) 32 := by
  intro ins hi
  simp only [loadHeaderCell, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp [Instr.destination]
  · simpa only [Instr.destination, ne_eq, Option.some.injEq] using hr.ne
  · decide

theorem loadHeaderCells_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source n : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hret : m.regs 32 ≠ .word 0) (hdst : 9 < dst)
    (hreg : dst + n ≤ 32) (hsize : source + n ≤ block.size) (hword : source + n ≤ 2 ^ w) :
    FragmentSequenceTrace junk ω 32 (loadHeaderCells dst source n) (3 * n) m
      (readHeaderCells m block dst source n) := by
  induction n generalizing m dst source with
  | zero => exact .nil m
  | succ n ih =>
    let p := (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source)
    have hpc : run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
        ⟨2, p, .halted⟩ :=
      loadHeaderCell_correct junk ω m block addr dst source hptr hheap (by omega) (by omega)
    have hp : p.regs 8 = .ptr addr := by
      simp [p, Mem.setReg, Function.update, show 8 ≠ dst by omega, hptr]
    have hr : p.regs 32 ≠ .word 0 := by
      simp [p, Mem.setReg, Function.update, show 32 ≠ dst by omega]
      exact hret
    have htail : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n)
        (3 * n) p (readHeaderCells p block (dst + 1) (source + 1) n) :=
      ih p (dst + 1) (source + 1) hp hheap hr (by omega) (by omega) (by omega) (by omega)
    have htail' : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n) (3 * n)
        (run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3).mem
        (readHeaderCells p block (dst + 1) (source + 1) n) := by
      rw [hpc]
      exact htail
    have h := FragmentSequenceTrace.cons (code := loadHeaderCell dst source) (t := 3)
      (by simp [loadHeaderCell]) (loadHeaderCell_closed _ _)
      (loadHeaderCell_private _ _ (by omega)) hret (congrArg Config.status hpc) htail'
    simpa only [loadHeaderCells, readHeaderCells, Nat.mul_succ, Nat.add_comm 3] using h

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def querySlottedHeapNode (tail : Program) : Program :=
  [.const 32 1] ++ linkSequence 32 1 (loadSlottedNodeStages ++ [tail]) ++ [.halt]

def lookupSlottedHeapNode : Program := querySlottedHeapNode lookupSlottedNode

def rankSlottedHeapNode : Program := querySlottedHeapNode rankSlottedNode

private def afterSlottedHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := ((m.setReg 29 (m.regs 27)).setReg 30 (.word 1)).setReg 31 (.word 1)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 33 (head.data 18)
  (b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 34 (head.data 19)

private theorem finishSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hsize : 20 ≤ head.size) (hfit : 20 ≤ 2 ^ w)
    (hheap : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk finishSlottedHeader ω ⟨0, m, .running⟩ 8 =
      ⟨7, afterSlottedHeader m head, .halted⟩ := by
  have h18 : (BitVec.ofNat w 18).toNat = 18 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 18 < 2 ^ w by omega)]
  have h19 : (BitVec.ofNat w 19).toNat = 19 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 19 < 2 ^ w by omega)]
  simp [run, Function.iterate_succ_apply', step, finishSlottedHeader, afterSlottedHeader,
    Mem.setReg, Function.update, hptr, hheap, -BitVec.toNat_ofNat, h18, h19,
    show 18 < head.size by omega, show 19 < head.size by omega]

attribute [local irreducible] run readHeaderCells

set_option maxHeartbeats 1200000 in
theorem loadSlottedNode_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr r s x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x)) :
    ∃ out, FragmentSequenceTrace junk ω 32 loadSlottedNodeStages 62 (m.setReg 32 (.word 1)) out ∧
      SlottedLookupReady out L keys slots keyAddr r s x ∧ out.regs 32 ≠ .word 0 ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin ∧
      (∀ i, i = 8 ∨ 35 ≤ i → out.regs i = m.regs i) := by
  let a := m.setReg 32 (.word 1)
  let b := readHeaderCells a head 10 0 18
  let c := afterSlottedHeader b head
  have h20 : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  have hpos : 0 < w := by omega
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hpos.ne')] at h
    exact Nat.one_ne_zero h
  have aRet : a.regs 32 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using hOne
  have aPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hptr
  have trA : FragmentSequenceTrace junk ω 32 (loadHeaderCells 10 0 18) 54 a b :=
    loadHeaderCells_trace junk ω a head addr 10 0 18 aPtr hnode.header aRet
      (by decide) (by decide) ((show 18 ≤ 20 by decide).trans hnode.headerSize)
      ((show 18 ≤ 20 by decide).trans h20)
  have bValue i (hi : i < 18) : b.regs (10 + i) = head.data i := by
    simpa only [Nat.zero_add, b] using readHeaderCells_value a head 10 0 18 i (by decide) hi
  have bFrame : b.heap = m.heap ∧ b.next = m.next ∧ b.coin = m.coin := readHeaderCells_frame a head 10 0 18
  have bKeep i (hn : i ≠ 9) (hi : i < 10 ∨ 28 ≤ i) : b.regs i = a.regs i :=
    readHeaderCells_outside _ _ _ _ _ _ hn hi
  have bRet : b.regs 32 ≠ .word 0 := by rw [bKeep _ (by decide) (Or.inr (by decide))]; exact aRet
  have bPtr : b.regs 8 = .ptr addr := (bKeep _ (by decide) (Or.inl (by decide))).trans aPtr
  have bHead : b.heap addr = some head := by rw [bFrame.1]; exact hnode.header
  have cLow i (hl : 10 ≤ i) (hh : i ≤ 28) : c.regs i = b.regs i := by
    simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
      show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
      show i ≠ 34 by omega]
  have cFirst : WordBundle c 10 L.firstWords := by
    intro i hi
    have hn : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [cLow _ (by omega) (by omega), bValue _ (by omega), hnode.firstWords i hi]
  have cSecond : WordBundle c 15 L.secondWords := by
    intro i hi
    have hn : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [cLow _ (by omega) (by omega), show 15 + i = 10 + (5 + i) by omega,
      bValue _ (by omega), hnode.secondWords i hi]
  have cRows : WordBundle c 21 (fixedMatchWords keys L.positions r) := by
    intro i hi
    have hn : i < 5 := by simpa [fixedMatchWords] using hi
    rw [cLow _ (by omega) (by omega), show 21 + i = 10 + (11 + i) by omega,
      bValue _ (by omega), hnode.matchingWords i hi]
  have cMask : c.regs 26 = .word (BitVec.ofNat w L.mask) := by
    rw [cLow _ (by decide) (by decide), show 26 = 10 + 16 by decide, bValue _ (by decide), hnode.mask]
  have cInput : c.regs 28 = .word (BitVec.ofNat w x) := by
    rw [cLow _ (by decide) (by decide), bKeep _ (by decide) (Or.inr le_rfl)]
    simpa [a, Mem.setReg, Function.update] using hinput
  have cRet : c.regs 32 ≠ .word 0 := by
    simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using bRet
  have cReady : SlottedLookupReady c L keys slots keyAddr r s x := by
    refine ⟨⟨cFirst, cSecond, cMask, cInput, ?_⟩, cRows, ?_, ?_, ?_, ?_, hnode.keyBlock.copy bFrame.1⟩
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using (bValue 17 (by decide)).trans hnode.pointer
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWord
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWidth
  have cRun : run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8 = ⟨7, c, .halted⟩ :=
    finishSlottedHeader_correct junk ω b head addr hnode.headerSize h20 bHead bPtr
  obtain ⟨closed, priv⟩ := checkLinkedFragment_sound (show checkLinkedFragment finishSlottedHeader 32 = true by decide)
  have hcTrace : FragmentSequenceTrace junk ω 32 [finishSlottedHeader] 8 b c := by
    have htail : FragmentSequenceTrace junk ω 32 [] 0 (run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8).mem c := by
      rw [cRun]
      exact .nil _
    exact .cons (by decide) closed priv bRet (congrArg Config.status cRun) htail
  have cKeep i (hi : i = 8 ∨ 35 ≤ i) : c.regs i = m.regs i := by
    have hcb : c.regs i = b.regs i := by
      simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
        show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
        show i ≠ 34 by omega]
    rw [hcb, bKeep _ (by omega) (by omega)]
    simp [a, Mem.setReg, Function.update, show i ≠ 32 by omega]
  exact ⟨c, trA.append hcTrace, cReady, cRet, bFrame.1, bFrame.2.1, bFrame.2.2, cKeep⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def headerCellHeap {w : ℕ} (head : Block w) (i : ℕ) (v : Val w) : Block w :=
  { head with data := Function.update head.data i v }

private theorem commitHeaderCell_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr i : ℕ) (hheap : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (hi : i < head.size) (hfit : i < 2 ^ w) (hown : head.callerOwned = false) :
    let a := m.setReg 7 (.word (BitVec.ofNat w i))
    let B := headerCellHeap head i (m.regs (40 + i))
    run junk (commitHeaderCell i) ω ⟨0, m, .running⟩ 3 =
      ⟨2, {a with heap := Function.update a.heap addr (some B)}, .halted⟩ := by
  have hne : 40 + i ≠ 7 := by omega
  simp [run, Function.iterate_succ_apply', step, commitHeaderCell, hptr, hheap, hown, hi,
    hne, Mem.setReg, Function.update, headerCellHeap, Nat.mod_eq_of_lt hfit]

private theorem commitHeaderCell_closed (i : ℕ) : ClosedFragment (commitHeaderCell i) := by
  intro pc hp
  have hpc : pc < 3 := hp
  interval_cases pc <;> simp [commitHeaderCell, Instr.inside]

private theorem commitHeaderCell_private (i : ℕ) : PrivateRegister (commitHeaderCell i) 32 := by
  intro ins hi
  simp [commitHeaderCell] at hi
  rcases hi with rfl | rfl | rfl <;> simp [Instr.destination]

attribute [local irreducible] run

private theorem commitHeader_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr start n : ℕ)
    (hh : m.heap addr = some head) (hp : m.regs 8 = .ptr addr) (hr : m.regs 32 ≠ .word 0)
    (hown : head.callerOwned = false) (hsize : start + n ≤ head.size) (hfit : start + n ≤ 2 ^ w) :
    ∃ out B, FragmentSequenceTrace junk ω 32 (commitHeaderStages start n) (3 * n) m out ∧
      out.heap addr = some B ∧ B.size = head.size ∧ B.callerOwned = head.callerOwned ∧
      (∀ i, B.data i = if start ≤ i ∧ i < start + n then m.regs (40 + i) else head.data i) ∧
      (∀ j, j ≠ addr → out.heap j = m.heap j) ∧ out.next = m.next ∧ out.coin = m.coin := by
  induction n generalizing m head start with
  | zero =>
    exact ⟨m, head, .nil _, hh, rfl, rfl, fun i => by simp, fun _ _ => rfl, rfl, rfl⟩
  | succ n ih =>
    let H := headerCellHeap head start (m.regs (40 + start))
    let a := {m.setReg 7 (.word (BitVec.ofNat w start)) with
      heap := Function.update m.heap addr (some H)}
    have ha : run junk (commitHeaderCell start) ω ⟨0, m, .running⟩ 3 = ⟨2, a, .halted⟩ :=
      commitHeaderCell_correct junk ω m head addr start hh hp (by omega) (by omega) hown
    have haHeap : a.heap addr = some H := by simp [a]
    have haPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hp
    have haRet : a.regs 32 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using hr
    have hHOwn : H.callerOwned = false := hown
    have hHSize : start + 1 + n ≤ H.size := by change start + 1 + n ≤ head.size; omega
    obtain ⟨out, B, tr, hOut, hBSize, hBOwn, hData, hHeap, hNext, hCoin⟩ :=
      ih a H (start + 1) haHeap haPtr haRet hHOwn hHSize (by omega)
    have htrace : FragmentSequenceTrace junk ω 32
        (commitHeaderCell start :: commitHeaderStages (start + 1) n) (3 + 3 * n) m out := by
      refine .cons (by simp [commitHeaderCell]) (commitHeaderCell_closed _) (commitHeaderCell_private _) hr
        (congrArg Config.status ha) ?_
      rw [ha]
      exact tr
    refine ⟨out, B, ?_, hOut, hBSize, hBOwn, ?_, ?_, hNext, hCoin⟩
    · simpa only [commitHeaderStages, Nat.mul_succ, Nat.add_comm] using htrace
    · intro i
      rw [hData]
      by_cases hIn : start + 1 ≤ i ∧ i < start + 1 + n
      · have hm : start ≤ i ∧ i < start + (n + 1) := by omega
        rw [if_pos hIn, if_pos hm]
        simp [a, Mem.setReg, Function.update, show 40 + i ≠ 7 by omega]
      · by_cases he : i = start
        · have hm : start ≤ i ∧ i < start + (n + 1) := by omega
          rw [if_neg hIn, if_pos hm]
          simp [H, headerCellHeap, he]
        · have hm : ¬ (start ≤ i ∧ i < start + (n + 1)) := by omega
          rw [if_neg hIn, if_neg hm]
          simp [H, headerCellHeap, he]
    · intro j hj
      rw [hHeap j hj]
      simp [a, hj]

/-- The basic header writeback preserves capacity, ownership and all
additional header cells. -/
structure HeaderTailFrame {w : ℕ} (before after : Block w) : Prop where
  size : after.size = before.size
  owner : after.callerOwned = before.callerOwned
  data : ∀ i, 20 ≤ i → after.data i = before.data i

/-- The fixed-length writeback takes 61 instructions and preserves the
heap outside the header block, total space, allocator and coin cursor. -/
theorem commitSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hword : 5 ≤ w) (hsize : 20 ≤ head.size)
    (hh : m.heap addr = some head) (hown : head.callerOwned = false)
    (hptr : m.regs 8 = .ptr addr) (hret : m.regs 32 ≠ .word 0) :
    let out := run junk commitSlottedHeader ω ⟨0, m, .running⟩ 61
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ B, out.mem.heap addr = some B ∧ HeaderTailFrame head B ∧
        (∀ i, i < 20 → B.data i = m.regs (40 + i)) := by
  intro out
  have hfit : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  obtain ⟨mem, B, tr, hMem, hSize, hOwn, hData, hHeap, hNext, hCoin⟩ :=
    commitHeader_trace junk ω m head addr 0 20 hh hptr hret hown hsize hfit
  have hOut : out = ⟨(linkSequence 32 0 (commitHeaderStages 0 20)).length, mem, .halted⟩ :=
    tr.halt junk ω 32
  rw [hOut]
  refine ⟨rfl, hNext, hCoin, ?_, hHeap, B, hMem, ⟨hSize, hOwn, ?_⟩, ?_⟩
  · unfold Mem.space
    rw [hNext]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : i = addr
    · subst i
      simp [hMem, hh, hSize, hOwn]
    · rw [hHeap _ he]
  · intro i hi
    simpa [Nat.not_lt_of_ge hi] using hData i
  · intro i hi
    simpa [hi] using hData i

/-- The staged values are the precise fields required by the ordinary
heap-node lookup and rank entry points. -/
structure SlottedHeaderStaging {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (keyAddr r s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  rows : WordBundle m 51 (fixedMatchWords keys L.positions r)
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keysPtr : m.regs 57 = .ptr keyAddr
  slotWord : m.regs 58 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)

/-- Commit a staged mutable node representation. A subsequent call
to either query entry point can read this exact header from the heap. -/
theorem commitSlottedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ) (addr keyAddr r s : ℕ)
    (hword : 5 ≤ w) (hsize : 20 ≤ head.size) (hh : m.heap addr = some head)
    (hown : head.callerOwned = false) (hsep : keyAddr ≠ addr)
    (hkey : SlottedKeyBlock m keyAddr slots keys) (hptr : m.regs 8 = .ptr addr)
    (hret : m.regs 32 ≠ .word 0) (hstage : SlottedHeaderStaging m L keys slots keyAddr r s) :
    let out := run junk commitSlottedHeader ω ⟨0, m, .running⟩ 61
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      ∃ B, SlottedHeapNode out.mem addr keyAddr L keys slots r s B ∧ HeaderTailFrame head B := by
  intro out
  obtain ⟨hHalt, hNext, hCoin, hSpace, hOther, B, hB, hFrame, hData⟩ :=
    commitSlottedHeader_correct junk ω m head addr hword hsize hh hown hptr hret
  have hBlocks : blockSizes out.mem = blockSizes m := by
    funext i
    by_cases hi : i = addr
    · subst i
      simp [out, blockSizes, hB, hh, hFrame.size]
    · simp [out, blockSizes, hOther i hi]
  refine ⟨hHalt, hNext, hCoin, hSpace, hBlocks, B, ?_, hFrame⟩
  refine ⟨hB, by simpa [hFrame.size] using hsize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hData _ (by omega), hstage.first i hi]
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [hData _ (by omega), show 40 + (5 + i) = 45 + i by omega, hstage.second i hi]
  · intro i hi
    have h5 : i < 5 := by simpa [fixedMatchWords] using hi
    rw [hData _ (by omega), show 40 + (11 + i) = 51 + i by omega, hstage.rows i hi]
  · exact (hData 16 (by decide)).trans hstage.mask
  · exact (hData 17 (by decide)).trans hstage.keysPtr
  · exact (hData 18 (by decide)).trans hstage.slotWord
  · exact (hData 19 (by decide)).trans hstage.slotWidth
  · refine ⟨?_, hkey.distinct, hkey.wordFit⟩
    rw [hOther _ hsep]
    exact hkey.contents

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def fillKeySlot {w : ℕ} (B : Block w) (slot key : ℕ) : Block w :=
  { B with data := Function.update B.data slot (.word (BitVec.ofNat w key)) }

private def updateKeyBlock {w : ℕ} (m : Mem w) (addr : ℕ) (B : Block w) (slot key : ℕ) : Mem w :=
  { m with heap := Function.update m.heap addr (some (fillKeySlot B slot key)) }

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem guards_eq_shifted_ones (r n : ℕ) :
    guards r n = ones r n <<< (r - 1) := by
  rw [Nat.shiftLeft_eq]
  induction n with
  | zero => simp [guards, ones, pack]
  | succ n ih =>
    change 2 ^ r * guards r n + 2 ^ (r - 1) =
      (2 ^ r * ones r n + 1) * 2 ^ (r - 1)
    rw [ih]
    ring

set_option maxHeartbeats 800000 in
theorem makeFieldMasks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 0 < r) (hwidth : r ≤ w) (hfit : r * n ≤ w) :
    let W := BitVec.ofNat w
    let start := (m.setReg 0 (.word (W r))).setReg 1 (.word (W n))
    let f := run junk makeFieldMasks ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧ f.mem.regs 5 = .word (W (ones r n)) ∧
      f.mem.regs 6 = .word (W (guards r n)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  let numerator := (2 : ℕ) ^ (r * n) - 1
  let denominator := (2 : ℕ) ^ r - 1
  have hw : 0 < w := hr.trans_le hwidth
  have hw_r : r < 2 ^ w := hwidth.trans_lt Nat.lt_two_pow_self
  have hw_p : r * n < 2 ^ w := hfit.trans_lt Nat.lt_two_pow_self
  have hw_q : r - 1 < 2 ^ w := (Nat.sub_le _ _).trans_lt hw_r
  have hn : numerator < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hfit)
  have hd : denominator < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hwidth)
  have hm : W r * W n = W (r * n) := BitVec.ofNat_mul_ofNat _ _
  have hnum : (1#w <<< (W (r * n)).toNat) - 1#w = W numerator := word_mask w _ hw hw_p
  have hden : (1#w <<< (W r).toNat) - 1#w = W denominator := word_mask w _ hw hw_r
  have hsub : W r - 1#w = W (r - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') hr
  have hdiv : W numerator / W denominator = W (ones r n) := by
    apply BitVec.eq_of_toNat_eq
    have hx : numerator / denominator < 2 ^ w := (Nat.div_le_self _ _).trans_lt hn
    have he := repeat_word_division r n hr
    change numerator / denominator = ones r n at he
    rw [← he]
    simp only [W, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hx]
  have hshift : W (ones r n) <<< (W (r - 1)).toNat = W (guards r n) := by
    rw [word_shl _ _ _ hw_q, ← guards_eq_shifted_ones]
  dsimp only [W] at hm hnum hden hsub hdiv hshift
  simp [f, start, W, run, Function.iterate_succ_apply', step, makeFieldMasks, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    hm, hnum, hden, hsub, hdiv, hshift]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def afterLoadPreparedSlotInsertion {w : ℕ} (m : Mem w) : Mem w :=
  let a := (m.setReg 51 (m.regs 1)).setReg 52 (m.regs 0)
  let b := ((a.setReg 10 (m.regs 57)).setReg 11 (m.regs 61)).setReg 12 (.word 1)
  (((b.setReg 0 (m.regs 64)).setReg 1 (m.regs 63)).setReg 2 (m.regs 59)).setReg 3 (m.regs 62)

def afterInsertionStaging {w : ℕ} (m : Mem w) (r n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := ((m.setReg 58 (m.regs 0)).setReg 8 (m.regs 60)).setReg 55 (m.regs 66)
  let b := ((a.setReg 4 (.word 1)).setReg 5 (.word (W (r * n)))).setReg 5 (.word (W (2 ^ (r * n))))
  let c := (b.setReg 53 (.word (W (ones r (n + 1))))).setReg 6 (.word (W (r - 1)))
  c.setReg 54 (.word (W (guards r (n + 1))))

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie Classical

theorem pack_above_cutoff (r cutoff : ℕ) (xs : List ℕ) (hr : 0 < r) (hc : cutoff ≤ r)
    (hx : ∀ x ∈ xs, x < 2 ^ r) :
    let t := pack r xs
    t ^^^ (t &&& ((2 ^ cutoff - 1) * ones r xs.length)) =
      pack r (xs.map (keepAtOrAbove cutoff)) := by
  intro t
  let low := 2 ^ cutoff - 1
  have hlo : low < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hc)
  have rep (n : ℕ) : pack r (List.replicate n low) = low * ones r n := by
    have he : List.replicate n low = (List.replicate n 1).map (low * ·) := by simp
    rw [he, ← pack_mul_map]
    rfl
  have meet (ys : List ℕ) :
      ys.zipWith (· &&& ·) (List.replicate ys.length low) = ys.map (keepBelow cutoff) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        List.map_cons, ih, keepBelow]
      rfl
  rw [← rep, pack_and r hr _ _ (by simp) hx
    (fun v hv => ((List.mem_replicate.mp hv).2).symm ▸ hlo), meet]
  rw [pack_xor r hr _ _ (by simp) hx]
  · congr 1
    clear hx
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, keepAtOrAbove]
  · intro x hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact Nat.and_lt_two_pow _ hlo

set_option maxHeartbeats 2000000 in
theorem markPrefixRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} (first p : ℕ) (rows columns : List ℕ) (r col : ℕ)
    (hc : FusionTrie.Covers keys columns) (hf : first ∈ keys) (hk : ∀ k ∈ rows, k ∈ keys)
    (hwidth : columns.length < r) (hcol : col < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (hord : ∀ j i, columns[j]? = some i → (p < i ↔ col < j)) :
    let W := BitVec.ofNat w
    let q := FusionTrie.project columns first.testBit
    let b := rows.map (fun k => FusionTrie.project columns (FusionTrie.rowBranch keys k))
    let c := rows.map (fun k => FusionTrie.project columns (FusionTrie.rowCare keys k))
    let rep := ones r rows.length
    let g := guards r rows.length
    let start := m.putWords 0 [q, pack r b, pack r c, rep, g, col + 1, 0, r - 1 - col]
    let f := run junk markPrefixRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 0 = .word (W (pack r
        (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0)))) := by
  intro W q b c rep g start f
  let cutoff := col + 1
  let d := r - 1 - col
  let cf := c.map (keepAtOrAbove cutoff)
  let diff := ((q * rep) ^^^ pack r b) &&& pack r cf
  let mask := (((diff + g) - rep) ^^^ g) &&& g
  let marked := pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0))
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hcut : cutoff < 2 ^ w := (show cutoff ≤ w by dsimp [cutoff]; omega).trans_lt Nat.lt_two_pow_self
  have hd : d < 2 ^ w := (show d ≤ w by dsimp [d]; omega).trans_lt Nat.lt_two_pow_self
  have hcfit : ∀ x ∈ c, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact (FusionTrie.project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have hwordMask : (1#w <<< (W cutoff).toNat) - 1#w =
      W (2 ^ cutoff - 1) := word_mask w cutoff hw hcut
  have hfilter :
      W (pack r c) ^^^ (W (pack r c) &&& (W (2 ^ cutoff - 1) * W rep)) = W (pack r cf) := by
    dsimp only [W]
    simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_and, ← BitVec.ofNat_xor]
    have hnat := pack_above_cutoff r cutoff c hr (by dsimp [cutoff]; omega) hcfit
    exact congrArg (BitVec.ofNat w) (by simpa [rep, cf, c] using hnat)
  have hgle : rep ≤ diff + g := (guard_ones r rows.length hr).trans (Nat.le_add_left _ _)
  have hgb : g < 2 ^ w := by
    have hb : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp := pack_bound r (List.replicate rows.length (2 ^ (r - 1)))
      (fun i hi => ((List.mem_replicate.mp hi).2).symm ▸ hb)
    exact (show g < 2 ^ (r * rows.length) by simpa [g, guards] using hp).trans_le
      (Nat.pow_le_pow_right (by decide) hfit)
  have hconv :
      (((((W q * W rep ^^^ W (pack r b)) &&& W (pack r cf)) + W g) - W rep) ^^^ W g) &&& W g =
        W mask := by
    have hb : rep < 2 ^ w := (guard_ones r rows.length hr).trans_lt hgb
    have hsub := BitVec.ofNat_sub_ofNat_of_le (w := w) (diff + g) rep hb hgle
    dsimp only [W, mask, diff] at hsub ⊢
    simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
      ← BitVec.ofNat_add, hsub]
  have hmaskfit : mask < 2 ^ w := Nat.and_lt_two_pow _ hgb
  have hshift : W mask >>> (W d).toNat = W marked := by
    rw [word_shr w mask d hmaskfit hd]
    dsimp only [marked, mask, diff, cf, c, cutoff, d, b, g, rep, q]
    have he := FusionTrie.prefix_update_mask rows columns r col hc hf hk hr hwidth hcol hord
    dsimp only at he
    simpa only [List.map_map, Function.comp_def] using congrArg (BitVec.ofNat w) he
  change _ ∧ _ ∧ _ ∧ _ ∧ f.mem.regs 0 = .word (W marked)
  dsimp only [W, cutoff, d] at hwordMask hfilter hconv hshift
  simp [f, run, Function.iterate_succ_apply', step, markPrefixRows, matchRowsBody, start,
    W, Mem.putWords, Mem.setReg, Function.update, BinOp.eval,
    -BitVec.toNat_ofNat, -BitVec.ofNat_xor, -BitVec.ofNat_pow]
  rw [hwordMask, hfilter, hconv, hshift]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem RowInsertionReady.copy {w : ℕ} {m n : Mem w} {a : RowInsertionArgs}
    (h : RowInsertionReady m a) (he : ∀ i, 13 ≤ i → n.regs i = m.regs i) :
    RowInsertionReady n a := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [he _ (by omega)]
    exact h.words j hj
  · rw [he _ (by decide)]
    exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A nonempty guard word exposes the exact row count through one
most-significant-bit operation and a division by the row width. -/
theorem guards_log2 (r n : ℕ) (hr : 0 < r) (hn : 0 < n) :
    (guards r n).log2 = r * n - 1 := by
  have hpow : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhi : guards r n < 2 ^ (r * n) := by
    simpa only [guards, List.length_replicate] using pack_bound r (List.replicate n (2 ^ (r - 1)))
      (fun x hx => (List.mem_replicate.mp hx).2.symm ▸ hpow)
  have hlo : 2 ^ (r * n - 1) ≤ guards r n := by
    have hlen : n = (n - 1) + 1 := by omega
    have he : r * n - 1 = r * (n - 1) + (r - 1) := by
      have h := congrArg (r * ·) hlen
      rw [Nat.mul_succ] at h
      omega
    rw [he, pow_add]
    conv_rhs => rw [hlen]
    unfold guards
    rw [List.replicate_add, pack_append]
    simp [pack]
  have hne : guards r n ≠ 0 := (Nat.two_pow_pos _).trans_le hlo |>.ne'
  apply (Nat.log2_eq_iff hne).mpr
  refine ⟨hlo, ?_⟩
  have hpos : 0 < r * n := Nat.mul_pos hr hn
  simpa only [Nat.sub_add_cancel hpos] using hhi

structure RowRuntimeInputs {w : ℕ} (m : Mem w) (keys oldCols newCols : List ℕ)
    (query first r s col witness rank : ℕ) : Prop where
  rows : WordBundle m 21 (fixedMatchWords keys oldCols r)
  matchedIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertIndex : m.regs 39 = .word (BitVec.ofNat w rank)
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  column : m.regs 77 = .word (BitVec.ofNat w col)
  projectedWitness : m.regs 80 = .word (BitVec.ofNat w (project newCols first.testBit))
  newDirection : m.regs 81 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 82 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  ret : m.regs 32 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem NodeInsertReady.copy {w : ℕ} {m a : Mem w} {L : ProjectionLayout}
    {addr keyAddr query slot r s count offset slotWord : ℕ}
    (h : NodeInsertReady m L addr keyAddr query slot r s count offset slotWord)
    (he : ∀ j, 40 ≤ j → a.regs j = m.regs j) :
    NodeInsertReady a L addr keyAddr query slot r s count offset slotWord := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [he _ (by omega)]; exact h.first i hi
  · intro i hi; rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPtr
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.headPtr
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotIndex
  · rw [he _ (by decide)]; exact h.splitOffset
  · rw [he _ (by decide)]; exact h.oldSlots
  · rw [he _ (by decide)]; exact h.rowCount
  · rw [he _ (by decide)]; exact h.rowWidth
  · rw [he _ (by decide)]; exact h.rowRepeat
  · rw [he _ (by decide)]; exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem SlotAvailability.release {capacity mask i : ℕ} {lo hi : List ℕ}
    (h : SlotAvailability capacity mask (lo ++ i :: hi)) (hunique : (lo ++ i :: hi).Nodup) :
    SlotAvailability capacity (mask ||| 2 ^ i) (lo ++ hi) := by
  have hIndex : i < capacity := h.liveFits i (by simp)
  have hfree : i ∉ lo ++ hi := by
    have he : (lo ++ i :: hi).Perm (i :: (lo ++ hi)) := List.perm_middle
    exact (List.nodup_cons.mp (he.nodup_iff.mp hunique)).1
  refine ⟨Nat.or_lt_two_pow h.fits (Nat.pow_lt_pow_right (by decide) hIndex), ?_, ?_⟩
  · intro j hj
    apply h.liveFits j
    rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ hj
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  · intro j hj
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases he : j = i
    · subst j
      simp [hfree]
    · simp only [he, Ne.symm he, decide_false, Bool.or_false, h.free j hj, List.mem_append, List.mem_cons,
        false_or]

def releaseFusionSlot : Program :=
  [.const 2 1, .bin .shl 2 2 1, .bin .or 0 0 2, .halt]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem ProjectionLayout.Complete.fresh {L : ProjectionLayout} (h : L.Complete) {p : ℕ}
    (hp : L.mask.testBit p = false) : p ∉ L.positions := fun hm => by
  have he := (h.bits p).mp hm
  rw [hp] at he
  contradiction

/-- If the mask already contains the new branch bit, its strict rank is
exactly the column index used by the row insertion routine. -/
theorem ProjectionLayout.Complete.existing_column {L : ProjectionLayout} (h : L.Complete) {p : ℕ}
    (hp : L.mask.testBit p = true) :
    L.positions[(L.positions.filter (fun q => decide (q < p))).length]? = some p := by
  classical
  let xs := L.positions
  have hmem : p ∈ xs := (h.bits p).mpr hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hsize, hvalue⟩ := List.getElem?_eq_some_iff.mp hi
  have he : (xs.filter (fun q => decide (q < p))).toFinset = xs.toFinset.filter (· < p) := by
    ext j
    simp
  have hn : xs.Nodup := h.sorted.imp (fun he => he.ne)
  have hF : (xs.filter (fun q => decide (q < p))).Nodup := hn.filter _
  have hRank : (xs.filter (fun q => decide (q < p))).length = FusionTrie.keyRank xs.toFinset p := by
    rw [← List.toFinset_card_of_nodup hF, he]
    rfl
  have hiRank : FusionTrie.keyRank xs.toFinset p = i := by
    rw [← hvalue]
    exact FusionTrie.strict_rank_at_row xs h.sorted i hsize
  change xs[(xs.filter (fun q => decide (q < p))).length]? = _
  rw [hRank, hiRank]
  exact hi

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

/-- Inputs immediately after insertion nomination. The original projection
descriptor is still in place, and the chosen matched key is in register 37. -/
structure ExistingPlacementReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys : List ℕ) (query first rowWidth slotWidth posWidth witness rank mask : ℕ) : Prop where
  projection : ProjectionReady (m.setReg 28 (.word (BitVec.ofNat w first))) L first
  positions : PositionRankReady m L.positions posWidth
  rows : WordBundle m 21 (fixedMatchWords keys L.positions rowWidth)
  ret : m.regs 32 ≠ .word 0
  slotWidthWord : m.regs 59 = .word (BitVec.ofNat w slotWidth)
  firstKey : m.regs 37 = .word (BitVec.ofNat w first)
  witnessIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertionRank : m.regs 39 = .word (BitVec.ofNat w rank)
  pivot : m.regs 35 = .word (BitVec.ofNat w (branchBit query first))
  newDirection : m.regs 5 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 6 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  freeMask : m.regs 69 = .word (BitVec.ofNat w mask)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Header fields that remain fixed in the branch where insertion reuses
an existing significant column. The pointer and the old slot word are
also saved for the later writeback. -/
structure CapturedInsertHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keyPointer : m.regs 57 = .ptr keyAddr
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  nodePointer : m.regs 60 = .ptr addr
  key : m.regs 61 = .word (BitVec.ofNat w query)
  slotsWord : m.regs 64 = .word (BitVec.ofNat w (pack s slots))
  rowReturn : m.regs 32 ≠ .word 0
  outerReturn : m.regs 68 ≠ .word 0

private def capturedInsertHeaderMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 40 (L.firstWords ++ L.secondWords)
  let b := (((a.setReg 56 (.word (W L.mask))).setReg 57 (.ptr keyAddr)).setReg 59 (.word (W s))).setReg 60 (.ptr addr)
  let c := (b.setReg 61 (.word (W query))).setReg 64 (.word (W (pack s slots)))
  (c.setReg 32 (.word 1)).setReg 68 (.word 1)

private theorem captureExistingInsertHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr query r s : ℕ)
    (h : SlottedLookupReady m L keys slots keyAddr r s query) (hptr : m.regs 8 = .ptr addr) :
    run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20 =
      ⟨19, capturedInsertHeaderMem m L slots addr keyAddr query s, .halted⟩ := by
  have h0 := h.project.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.project.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.project.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.project.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.project.first 4 (by simp [ProjectionLayout.firstWords])
  have h5 := h.project.second 0 (by simp [ProjectionLayout.secondWords])
  have h6 := h.project.second 1 (by simp [ProjectionLayout.secondWords])
  have h7 := h.project.second 2 (by simp [ProjectionLayout.secondWords])
  have h8 := h.project.second 3 (by simp [ProjectionLayout.secondWords])
  have h9 := h.project.second 4 (by simp [ProjectionLayout.secondWords])
  have h10 := h.project.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp [run, Function.iterate_succ_apply', step, captureExistingInsertHeader, capturedInsertHeaderMem,
    Mem.setReg, Function.update, Mem.putWords, ProjectionLayout.firstWords, ProjectionLayout.secondWords,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h.project.mask, h.project.input,
    h.keyPointer, h.slotWidth, h.slotWord, hptr]

attribute [local irreducible] run

theorem captureExistingInsertHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr query r s : ℕ)
    (hw : 0 < w) (h : SlottedLookupReady m L keys slots keyAddr r s query) (hptr : m.regs 8 = .ptr addr) :
    let out := run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      CapturedInsertHeader out.mem L slots addr keyAddr query s ∧
      (∀ i, i < 32 ∨ i = 33 ∨ i = 34 ∨ (69 ≤ i ∧ i ≤ 73) ∨ 83 ≤ i → out.mem.regs i = m.regs i) := by
  intro out
  let a := m.putWords 40 (L.firstWords ++ L.secondWords)
  let c := capturedInsertHeaderMem m L slots addr keyAddr query s
  have hOut : out = ⟨19, c, .halted⟩ := captureExistingInsertHeader_state junk ω m L keys slots addr keyAddr query r s h hptr
  have hLen : (L.firstWords ++ L.secondWords).length = 11 := by simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords]
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  have hcKeep i (hi : i ≤ 50) (h32 : i ≠ 32) : c.regs i = a.regs i := by
    simp [c, a, capturedInsertHeaderMem, Mem.setReg, Function.update, h32, show i ≠ 56 by omega,
      show i ≠ 57 by omega, show i ≠ 59 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega,
      show i ≠ 64 by omega, show i ≠ 68 by omega]
  have hfirst : WordBundle c 40 L.firstWords := by
    intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hcKeep _ (by omega) (by omega)]
    have hey := Mem.putWords_at m 40 (L.firstWords ++ L.secondWords) i (by omega)
    simpa only [List.getElem_append_left hi, a] using hey
  have hsecond : WordBundle c 45 L.secondWords := by
    intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    have h5 : L.firstWords.length = 5 := by simp [ProjectionLayout.firstWords]
    rw [hcKeep _ (by omega) (by omega), show 45 + i = 40 + (5 + i) by omega]
    have hey := Mem.putWords_at m 40 (L.firstWords ++ L.secondWords) (5 + i) (by omega)
    rw [List.getElem_append_right (by omega)] at hey
    simpa only [h5, show 5 + i - 5 = i by omega, a] using hey
  rw [hOut]
  refine ⟨rfl, by simp [c, capturedInsertHeaderMem, Mem.setReg],
    by simp [c, capturedInsertHeaderMem, Mem.setReg], by simp [c, capturedInsertHeaderMem, Mem.setReg],
    ⟨hfirst, hsecond, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try (simp [c, capturedInsertHeaderMem, Mem.setReg, Function.update, hw.ne']; done)
  intro i hi
  have ha : i < 40 ∨ 40 + (L.firstWords ++ L.secondWords).length ≤ i := by omega
  change c.regs i = m.regs i
  have hc : c.regs i = a.regs i := by
    simp [c, a, capturedInsertHeaderMem, Mem.setReg, Function.update, show i ≠ 32 by omega,
      show i ≠ 56 by omega, show i ≠ 57 by omega, show i ≠ 59 by omega, show i ≠ 60 by omega,
      show i ≠ 61 by omega, show i ≠ 64 by omega, show i ≠ 68 by omega]
  exact hc.trans (Mem.putWords_outside m 40 _ _ ha)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadedInsertNominationStages : List Program :=
  [captureExistingInsertHeader, nominateFusionInsertion]

private def loadedNominationWrites : List ℕ := List.range 10 ++ [27, 28, 35, 36, 37, 38, 39]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def placementWrites : List ℕ := List.range 10 ++ [28, 62, 69, 77, 80, 81, 82]
private def rowRuntimeWrites : List ℕ := [7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 65, 66, 67]

def insertExistingTailStages : List Program :=
  [selectExistingPlacement, prepareRuntimeRowInsert, insertPreparedNodeExistingColumn]

def insertExistingTail : Program := linkSequence 83 0 insertExistingTailStages ++ [.halt]

private theorem CapturedInsertHeader.copy {w : ℕ} {m b : Mem w} {L : ProjectionLayout}
    {slots : List ℕ} {addr keyAddr query s : ℕ}
    (h : CapturedInsertHeader m L slots addr keyAddr query s)
    (he : ∀ j, j = 32 ∨ j = 68 ∨ (40 ≤ j ∧ j ≤ 61) ∨ j = 64 → b.regs j = m.regs j) :
    CapturedInsertHeader b L slots addr keyAddr query s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [he _ (by omega)]; exact h.first i hi
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPointer
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.nodePointer
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotsWord
  · rw [he _ (by decide)]; exact h.rowReturn
  · rw [he _ (by decide)]; exact h.outerReturn

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def loadedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 20))).setReg 69 (head.data 20)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 21))).setReg 70 (head.data 21)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 22))).setReg 71 (head.data 22)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 23))).setReg 72 (head.data 23)
  let e := (d.setReg 7 (.word (BitVec.ofNat w 24))).setReg 73 (head.data 24)
  e.setReg 83 (.word 1)

private theorem loadInsertionHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk loadInsertionHeader ω ⟨0, m, .running⟩ 12 =
      ⟨11, loadedInsertionHeader m head, .halted⟩ := by
  have h25 : 25 ≤ 2 ^ w :=
    (show 25 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 25) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h25)]
  simp [run, Function.iterate_succ_apply', step, loadInsertionHeader, loadedInsertionHeader,
    Mem.setReg, Function.update, hptr, hh, -BitVec.toNat_ofNat,
    hNat 20 (by decide), hNat 21 (by decide), hNat 22 (by decide), hNat 23 (by decide), hNat 24 (by decide),
    show 20 < head.size by omega, show 21 < head.size by omega, show 22 < head.size by omega,
    show 23 < head.size by omega, show 24 < head.size by omega]

attribute [local irreducible] run

theorem loadInsertionHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (positions : List ℕ) (addr posWidth mask : ℕ) (hw : 5 ≤ w)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (h : InsertionHeader head positions posWidth mask) :
    let out := run junk loadInsertionHeader ω ⟨0, m, .running⟩ 12
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 69 = .word (BitVec.ofNat w mask) ∧
      PositionRankReady (out.mem.setReg 68 (.word 1)) positions posWidth ∧
      out.mem.regs 83 ≠ .word 0 ∧ (∀ j, j = 8 ∨ (10 ≤ j ∧ j ≤ 34) ∨ 84 ≤ j → out.mem.regs j = m.regs j) := by
  intro out
  have hOut : out = ⟨11, loadedInsertionHeader m head, .halted⟩ :=
    loadInsertionHeader_state junk ω m head addr hw h.size hh hptr
  rw [hOut]
  have hw0 : w ≠ 0 := by omega
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.freeMask]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawPositions]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawRepeat]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawGuard]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawWidth]
  · simp [Mem.setReg, Function.update, hw0]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, hw0]
  · intro j hj
    simp [loadedInsertionHeader, Mem.setReg, Function.update, show j ≠ 7 by omega,
      show j ≠ 69 by omega, show j ≠ 70 by omega, show j ≠ 71 by omega,
      show j ≠ 72 by omega, show j ≠ 73 by omega, show j ≠ 83 by omega]

private def afterFreeMaskStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 20)) with
    heap := Function.update m.heap addr
      (some { head with data := Function.update head.data 20 (m.regs 69) }) }

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem SlottedHeapNode.copy {w : ℕ} {m a : Mem w} {addr keyAddr : ℕ}
    {L : ProjectionLayout} {keys slots : List ℕ} {r s : ℕ} {head : Block w}
    (h : SlottedHeapNode m addr keyAddr L keys slots r s head) (he : a.heap = m.heap) :
    SlottedHeapNode a addr keyAddr L keys slots r s head :=
  ⟨(congrFun he addr).trans h.header, h.headerSize, h.firstWords, h.secondWords,
    h.matchingWords, h.mask, h.pointer, h.slotWord, h.slotWidth, h.keyBlock.copy he⟩

theorem SlottedLookupReady.copyRange {w : ℕ} {m a : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {keyAddr r s x : ℕ}
    (h : SlottedLookupReady m L keys slots keyAddr r s x) (he : a.heap = m.heap)
    (hr : ∀ i, 10 ≤ i → i ≤ 34 → a.regs i = m.regs i) :
    SlottedLookupReady a L keys slots keyAddr r s x := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h.keyBlock.copy he⟩
  · intro i hi
    have ht : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.project.first i hi
  · intro i hi
    have ht : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.project.second i hi
  · rw [hr _ (by decide) (by decide)]; exact h.project.mask
  · rw [hr _ (by decide) (by decide)]; exact h.project.input
  · rw [hr _ (by decide) (by decide)]; exact h.project.ret
  · intro i hi
    have ht : i < 5 := by simpa [fixedMatchWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.rows i hi
  · rw [hr _ (by decide) (by decide)]; exact h.keyPointer
  · rw [hr _ (by decide) (by decide)]; exact h.outerReturn
  · rw [hr _ (by decide) (by decide)]; exact h.slotWord
  · rw [hr _ (by decide) (by decide)]; exact h.slotWidth

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem PositionRankReady.copy {w : ℕ} {m a : Mem w} {positions : List ℕ} {r : ℕ}
    (h : PositionRankReady m positions r)
    (he : ∀ i, i = 68 ∨ (70 ≤ i ∧ i ≤ 73) → a.regs i = m.regs i) :
    PositionRankReady a positions r := by
  constructor
  · rw [he _ (by decide)]; exact h.positionsWord
  · rw [he _ (by decide)]; exact h.repeatWord
  · rw [he _ (by decide)]; exact h.guardWord
  · rw [he _ (by decide)]; exact h.fieldWidth
  · rw [he _ (by decide)]; exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

structure RepairFactorBandReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p s : ℕ) : Prop where
  factors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  oldShift : m.regs 90 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  newShift : m.regs 19 = .word (BitVec.ofNat w s)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  lowerRank : m.regs 78 =
    .word (BitVec.ofNat w (positionsBeforeBlock L.blockWidth (p / L.blockWidth) L.positions).length)
  bandCount : m.regs 79 =
    .word (BitVec.ofNat w (positionsInBlock L.blockWidth (p / L.blockWidth) L.positions).length)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

structure NewProjectionFactorReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p : ℕ) : Prop where
  oldFactors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  rawBit : m.regs 35 = .word (BitVec.ofNat w p)
  chosenShift : m.regs 19 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  columnRank : m.regs 77 = .word (BitVec.ofNat w (L.positions.filter fun a => decide (a < p)).length)
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  factorOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  ret : m.regs 89 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

structure NovelFactorInputs {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p width k posWidth : ℕ) : Prop where
  repair : ProjectionRepairReady m L p width (k ^ 2 / 2)
  positions : PositionRankReady m L.positions posWidth
  bit : m.regs 35 = .word (BitVec.ofNat w p)
  oldFactors : m.regs 45 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  bitOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  factorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  factorReturn : m.regs 89 ≠ .word 0
  ret : m.regs 91 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

set_option maxHeartbeats 1100000 in
theorem countPackedFields_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 0 < r) (hrw : r ≤ w) (hfit : r * n ≤ w)
    (hguards : m.regs 0 = .word (BitVec.ofNat w (guards r n)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w r)) :
    let f := run junk countPackedFields ω ⟨0, m, .running⟩ 8
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 1 = .word (BitVec.ofNat w n) := by
  intro f
  by_cases he : n = 0
  · subst n
    simp [f, countPackedFields, run, Function.iterate_succ_apply', step, guards, pack, hguards,
      Mem.setReg, Function.update]
  · let W := BitVec.ofNat w
    have hw : 0 < w := hr.trans_le hrw
    have hn : 0 < n := Nat.pos_of_ne_zero he
    have hpow : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    have hg : guards r n < 2 ^ w := by
      have hf := pack_bound r (List.replicate n (2 ^ (r - 1)))
        (fun i hi => (List.mem_replicate.mp hi).2.symm ▸ hpow)
      exact (show guards r n < 2 ^ (r * n) by simpa only [guards, List.length_replicate] using hf).trans_le
        (Nat.pow_le_pow_right (by decide) hfit)
    have hgpos : 0 < guards r n := by
      cases n with
      | zero => omega
      | succ n =>
        change 0 < 2 ^ r * guards r n + 2 ^ (r - 1)
        exact Nat.add_pos_right _ (Nat.two_pow_pos _)
    have hgNat : (W (guards r n)).toNat = guards r n := by simp [W, Nat.mod_eq_of_lt hg]
    have hgNZ : W (guards r n) ≠ 0#w := by
      intro h
      have he := congrArg BitVec.toNat h
      rw [hgNat] at he
      exact hgpos.ne' he
    have hlog := guards_log2 r n hr hn
    have ha : W (r * n - 1) + 1#w = W (r * n) := by
      dsimp only [W]
      rw [show 1#w = BitVec.ofNat w 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.mul_pos hr hn)]
    have hdiv : W (r * n) / W r = W n := by
      rw [word_udiv (hfit.trans_lt Nat.lt_two_pow_self) (hrw.trans_lt Nat.lt_two_pow_self),
        Nat.mul_comm r n, Nat.mul_div_cancel _ hr]
    dsimp only [W] at hgNZ hgNat ha hdiv
    simp [f, countPackedFields, run, Function.iterate_succ_apply', step, hguards, hwidth,
      Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.toNat_udiv,
      hgNZ, hgNat, hlog, ha, hdiv]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The collector for a changed column count is a repeated-bit word
shifted by the new count minus one. Its preparation is independent of
the previous collector and uses the same geometric mask formula. -/
theorem collector_eq_shifted_ones (r n : ℕ) (hr : 0 < r) :
    collector r n = ones (r - 1) n <<< (n - 1) := by
  rw [collector, ones_range, Nat.shiftLeft_eq, Finset.sum_mul]
  calc
    (∑ j ∈ Finset.range n, 2 ^ (r * (n - 1 - j) + j)) =
        ∑ j ∈ Finset.range n, 2 ^ (r * (n - 1 - (n - 1 - j)) + (n - 1 - j)) :=
      (Finset.sum_range_reflect (fun j => (2 : ℕ) ^ (r * (n - 1 - j) + j)) n).symm
    _ = ∑ j ∈ Finset.range n, 2 ^ ((r - 1) * j) * 2 ^ (n - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : n - 1 - (n - 1 - j) = j := by omega
      have ht : r * j = (r - 1) * j + j := by
        calc
          _ = ((r - 1) + 1) * j := by rw [Nat.sub_add_cancel hr]
          _ = _ := by simp [Nat.add_mul]
      rw [he, ht, ← pow_add]
      congr 1
      omega

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem exactRepeatedWordDivision {w : ℕ} (r n : ℕ) (hr : 0 < r)
    (hrw : r ≤ w) (hfit : r * n ≤ w) :
    BitVec.ofNat w (2 ^ (r * n) - 1) / BitVec.ofNat w (2 ^ r - 1) = BitVec.ofNat w (ones r n) := by
  let num := (2 : ℕ) ^ (r * n) - 1
  let den := (2 : ℕ) ^ r - 1
  have hnum : num < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hden : den < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hrw)
  have hquot : num / den < 2 ^ w := (Nat.div_le_self _ _).trans_lt hnum
  have he : ones r n = num / den := (repeat_word_division r n hr).symm
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat w num / BitVec.ofNat w den).toNat = _
  rw [he]
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum, Nat.mod_eq_of_lt hden,
    Nat.mod_eq_of_lt hquot]

set_option maxHeartbeats 1400000 in
theorem refreshProjectionMetadata_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 1 < r) (hn : 0 < n) (hrw : r ≤ w) (hfit : r * n ≤ w)
    (hwidth : m.regs 0 = .word (BitVec.ofNat w r)) (hcount : m.regs 1 = .word (BitVec.ofNat w n)) :
    let W := BitVec.ofNat w
    let f := run junk refreshProjectionMetadata ω ⟨0, m, .running⟩ 20
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 5 = .word (W (ones r n)) ∧ f.mem.regs 9 = .word (W (collector r n)) ∧
      f.mem.regs 10 = .word (W (r * (n - 1))) ∧ f.mem.regs 11 = .word (W (2 ^ n - 1)) := by
  intro W f
  have hw : 0 < w := (show 0 < r by omega).trans_le hrw
  have hOne := Nat.one_lt_two_pow hw.ne'
  have hN : n ≤ w := (show n ≤ r * n by simpa using Nat.mul_le_mul_right n (show 1 ≤ r by omega)).trans hfit
  have hLite : (r - 1) * n ≤ w := (Nat.mul_le_mul_right n (Nat.sub_le r 1)).trans hfit
  have hDiff : r - 1 ≤ w := (Nat.sub_le r 1).trans hrw
  have hmul1 : W r * W n = W (r * n) := BitVec.ofNat_mul_ofNat _ _
  have hmul2 : W (r - 1) * W n = W ((r - 1) * n) := BitVec.ofNat_mul_ofNat _ _
  have hmul3 : W r * W (n - 1) = W (r * (n - 1)) := BitVec.ofNat_mul_ofNat _ _
  have mask (p : ℕ) (hp : p ≤ w) : (1#w <<< (W p).toNat) - 1#w = W (2 ^ p - 1) :=
    word_mask w p hw (hp.trans_lt Nat.lt_two_pow_self)
  have sub (p : ℕ) (hp : 0 < p) : W p - 1#w = W (p - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ hOne hp
  have hd1 := exactRepeatedWordDivision r n (by omega) hrw hfit
  have hd2 := exactRepeatedWordDivision (r - 1) n (by omega) hDiff hLite
  have hcollect : W (ones (r - 1) n) <<< (W (n - 1)).toNat = W (collector r n) := by
    rw [word_shl w _ _ (((Nat.sub_le n 1).trans hN).trans_lt Nat.lt_two_pow_self),
      collector_eq_shifted_ones r n (by omega)]
  dsimp only [W] at hmul1 hmul2 hmul3 mask sub hcollect
  simp [f, run, Function.iterate_succ_apply', step, refreshProjectionMetadata, hwidth, hcount,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.ofNat_pow, -BitVec.toNat_ofNat,
    -BitVec.toNat_udiv, -BitVec.toNat_mul, -BitVec.toNat_sub]
  rw [hmul1, mask _ hfit, mask _ hrw, hd1, sub r (by omega), hmul2,
    mask _ hLite, mask _ hDiff, hd2, sub n hn, hcollect, hmul3, mask _ hN]
  exact ⟨rfl, rfl, rfl, rfl⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Projection fields in the registers used to write a node header. -/
structure StagedProjectionHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)

private def factorWordWrites : List ℕ := List.range 20 ++ [40, 45, 56, 74, 75, 76, 77, 78, 79, 90]
private def positionTableWrites : List ℕ := List.range 10 ++ [70, 71, 72, 92]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def stagedProjectionMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (key : ℕ) : Mem w :=
  let a := m.putWords 10 (L.firstWords ++ L.secondWords)
  ((a.setReg 26 (.word (BitVec.ofNat w L.mask))).setReg 28 (.word (BitVec.ofNat w key))).setReg 30 (.word 1)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Count-dependent selector constants for the fixed node capacity.
They are reused on each repair while the capacity stays fixed. -/
structure ProjectionSelectorWords {w : ℕ} (m : Mem w) (width count : ℕ) : Prop where
  widthWord : m.regs 95 = .word (BitVec.ofNat w width)
  repeatWord : m.regs 96 = .word (BitVec.ofNat w (ones width count))
  guardWord : m.regs 97 = .word (BitVec.ofNat w (guards width count))
  weights : m.regs 98 = .word (BitVec.ofNat w (shiftWeights width count))

private noncomputable def afterPrepareNovelDescriptor {w : ℕ} (m : Mem w) (L : ProjectionLayout) (keys : List ℕ)
    (rowWidth p width n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 100 (fixedMatchWords keys L.positions rowWidth)
  let b := (((a.setReg 81 (m.regs 5)).setReg 82 (m.regs 6)).setReg 86 (.word (W L.blockWidth))).setReg
    87 (.word (W L.bitOffset))
  let c := b.putWords 20 [L.mask, projectionShiftWord L, L.blockWidth]
  let d := ((((c.setReg 1 (.word 2)).setReg 2 (.word (W (2 * L.blockWidth)))).setReg
    23 (.word (W (L.pairs - 1)))).setReg 3 (.word 1)).setReg 23 (.word (W L.pairs))
  let e := d.putWords 24 [p, evenBlockMask L.blockWidth L.pairs, 2 * L.blockWidth * (L.pairs - 1),
    2 ^ (2 * L.blockWidth) - 1, width, ones width n, guards width n, shiftWeights width n]
  (((e.setReg 89 (.word 1)).setReg 91 (.word 1)).setReg 93 (.word 1)).setReg 33 (.word 1)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem ProjectionSelectorHeader.copy {w : ℕ} {head B : Block w} {flagsWidth width count : ℕ}
    (h : ProjectionSelectorHeader head flagsWidth width count) (hsize : B.size = head.size)
    (hdata : ∀ i, 25 ≤ i → B.data i = head.data i) : ProjectionSelectorHeader B flagsWidth width count :=
  ⟨hsize.symm ▸ h.size, (hdata 25 (by decide)).trans h.flags, (hdata 26 (by decide)).trans h.widthWord,
    (hdata 27 (by decide)).trans h.repeatWord, (hdata 28 (by decide)).trans h.guardWord,
    (hdata 29 (by decide)).trans h.weights⟩

private def loadedProjectionSelectors {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 25))).setReg 88 (head.data 25)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 26))).setReg 95 (head.data 26)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 27))).setReg 96 (head.data 27)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 28))).setReg 97 (head.data 28)
  (d.setReg 7 (.word (BitVec.ofNat w 29))).setReg 98 (head.data 29)

private theorem loadProjectionSelectors_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 30 ≤ head.size)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk loadProjectionSelectors ω ⟨0, m, .running⟩ 11 =
      ⟨10, loadedProjectionSelectors m head, .halted⟩ := by
  have h30 : 30 ≤ 2 ^ w :=
    (show 30 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 30) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h30)]
  simp [run, Function.iterate_succ_apply', step, loadProjectionSelectors, loadedProjectionSelectors,
    Mem.setReg, Function.update, hptr, hh, -BitVec.toNat_ofNat,
    hNat 25 (by decide), hNat 26 (by decide), hNat 27 (by decide), hNat 28 (by decide), hNat 29 (by decide),
    show 25 < head.size by omega, show 26 < head.size by omega, show 27 < head.size by omega,
    show 28 < head.size by omega, show 29 < head.size by omega]

attribute [local irreducible] run

/-- Load every projection selector into its operational register from
the node pointer, preserving the ordinary and auxiliary inputs. -/
theorem loadProjectionSelectors_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr flagsWidth width count : ℕ) (hw : 5 ≤ w)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (h : ProjectionSelectorHeader head flagsWidth width count) :
    let out := run junk loadProjectionSelectors ω ⟨0, m, .running⟩ 11
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 88 = .word (BitVec.ofNat w flagsWidth) ∧ ProjectionSelectorWords out.mem width count ∧
      (∀ i, 8 ≤ i → i ≤ 85 → out.mem.regs i = m.regs i) := by
  intro out
  have hOut : out = ⟨10, loadedProjectionSelectors m head, .halted⟩ :=
    loadProjectionSelectors_state junk ω m head addr hw h.size hh hptr
  rw [hOut]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.flags]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.widthWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.repeatWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.guardWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.weights]
  · intro i hlo hhi
    simp [loadedProjectionSelectors, Mem.setReg, Function.update, show i ≠ 7 by omega, show i ≠ 88 by omega,
      show i ≠ 95 by omega, show i ≠ 96 by omega, show i ≠ 97 by omega, show i ≠ 98 by omega]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem saveDeletionRank_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveDeletionRank ω ⟨0, m, .running⟩ 3 =
      match m.regs 0 with
      | .word x =>
        ⟨2, (m.setReg 7 (.word 1)).setReg 38 (.word (x - 1)), .halted⟩
      | .ptr _ => ⟨1, m.setReg 7 (.word 1), .stuck⟩ := by
  cases h : m.regs 0 <;> simp [run, Function.iterate_succ_apply', step, saveDeletionRank,
    h, Mem.setReg, Function.update, BinOp.eval]

private theorem loadDeletionRows_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys cols : List ℕ) (r : ℕ) (h : WordBundle m 21 (fixedMatchWords keys cols r)) :
    run junk loadMatchRows ω ⟨0, m, .running⟩ 6 = ⟨5, m.putWords 1 (fixedMatchWords keys cols r), .halted⟩ := by
  have h0 := h 0 (by simp [fixedMatchWords])
  have h1 := h 1 (by simp [fixedMatchWords])
  have h2 := h 2 (by simp [fixedMatchWords])
  have h3 := h 3 (by simp [fixedMatchWords])
  have h4 := h 4 (by simp [fixedMatchWords])
  simp [fixedMatchWords] at h0 h1 h2 h3 h4
  simp [loadMatchRows, run, Function.iterate_succ_apply', step, h0, h1, h2, h3, h4, fixedMatchWords,
    Mem.putWords, Mem.setReg, Function.update]

attribute [local irreducible] run

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8192 in
/-- Find and confirm the actual full key before selecting a rank to
delete. The projection of the input key is retained for the parent
prefix comparison. A zero result means the key was absent. -/
theorem nominateFusionDeletion_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (keyAddr r s x : ℕ)
    (hV : L.Valid w) (h : SlottedLookupReady m L keys slots keyAddr r s x) (hx : x < 2 ^ w)
    (hcols : Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) (hs : 0 < s) (hfitS : s * slots.length ≤ w)
    (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let W := BitVec.ofNat w
    let out := run junk nominateFusionDeletion ω ⟨0, m, .running⟩ 85
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 80 = .word (W (project L.positions x.testBit)) ∧
      ((x ∉ keys ∧ out.mem.regs 0 = .word 0) ∨
        ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧ out.mem.regs 0 = .word (W (i + 1)) ∧
          out.mem.regs 38 = .word (W i)) ∧
      (∀ j, 10 ≤ j → j ≠ 38 → j ≠ 80 → out.mem.regs j = m.regs j) := by
  intro W out
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hLen : keys.length ≤ w :=
    (show keys.length ≤ r * keys.length by simpa using Nat.mul_le_mul_right keys.length hr).trans hfit
  let q := project L.positions x.testBit
  let a := run junk projectKey ω ⟨0, m, .running⟩ 34
  obtain ⟨aH, aQ, aHeap, aNext, aCoin⟩ := projectKey_correct junk ω m L x hV h.project
  have aKeep j (hj : 10 ≤ j) : a.mem.regs j = m.regs j :=
    run_preserves_high junk ω projectKey_low ⟨0, m, .running⟩ 34 j hj
  have aRet : a.mem.regs 31 ≠ .word 0 := (aKeep 31 (by decide)).symm ▸ h.outerReturn
  let b := run junk saveWitnessProjection ω ⟨0, a.mem, .running⟩ 2
  have hb : b = ⟨1, a.mem.setReg 80 (a.mem.regs 0), .halted⟩ := by
    simp [b, run, Function.iterate_succ_apply', step, saveWitnessProjection, Mem.setReg]
  have bKeep j (hj : 10 ≤ j) (h80 : j ≠ 80) : b.mem.regs j = m.regs j := by
    rw [hb]
    simpa [Mem.setReg, Function.update, h80] using aKeep j hj
  have bRet : b.mem.regs 31 ≠ .word 0 := (bKeep 31 (by decide) (by decide)).symm ▸ h.outerReturn
  have bRows : WordBundle b.mem 21 (fixedMatchWords keys L.positions r) := by
    intro j hj
    have hj5 : j < 5 := by simpa [fixedMatchWords] using hj
    rw [bKeep _ (by omega) (by omega)]
    exact h.rows j hj
  have bQ : b.mem.regs 0 = .word (W q) := by
    rw [hb]
    exact aQ
  let c := run junk loadMatchRows ω ⟨0, b.mem, .running⟩ 6
  have hc : c = ⟨5, b.mem.putWords 1 (fixedMatchWords keys L.positions r), .halted⟩ :=
    loadDeletionRows_state junk ω b.mem keys L.positions r bRows
  have cMem : c.mem = b.mem.putWords 0 (q :: fixedMatchWords keys L.positions r) := by
    rw [hc]
    change b.mem.putWords 1 _ = (b.mem.setReg 0 (.word (W q))).putWords 1 _
    rw [← bQ, Mem.setReg_self_value]
  have cKeep j (hj : 10 ≤ j) : c.mem.regs j = b.mem.regs j :=
    run_preserves_high junk ω (show writesBelow loadMatchRows 10 = true by decide) ⟨0, b.mem, .running⟩ 6 j hj
  have cRet : c.mem.regs 31 ≠ .word 0 := (cKeep 31 (by decide)).symm ▸ bRet
  let d := run junk matchRows ω ⟨0, c.mem, .running⟩ 15
  have dSpec := fixedMatchWords_correct junk ω b.mem keys L.positions x r hcols hwidth hrw hfit
  dsimp only at dSpec
  rw [← cMem] at dSpec
  obtain ⟨dH, dMatch, dHeap, dNext, dCoin⟩ := dSpec
  have dKeep j (hj : 10 ≤ j) : d.mem.regs j = b.mem.regs j :=
    (run_preserves_high junk ω (show writesBelow matchRows 10 = true by decide) ⟨0, c.mem, .running⟩ 15 j hj).trans
      (cKeep j hj)
  have dBack j (hj : j ∈ [28, 29, 31, 33, 34]) : d.mem.regs j = m.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      rw [dKeep _ (by decide), bKeep _ (by decide) (by decide)]
  have bMem : b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    rw [hb]
    exact ⟨aHeap, aNext, aCoin⟩
  have dRet : d.mem.regs 31 ≠ .word 0 := (dBack 31 (by decide)).symm ▸ h.outerReturn
  let e := run junk confirmSlottedRow ω ⟨0, d.mem, .running⟩ 24
  obtain ⟨eH, eLookup, eHeap, eNext, eCoin⟩ :=
    confirmSlottedRow_correct junk ω d.mem keys slots keyAddr s x hw hLen hx hs hfitS hslot
      (h.keyBlock.copy (dHeap.trans bMem.1))
      ((dBack 29 (by decide)).trans h.keyPointer) ((dBack 28 (by decide)).trans h.project.input)
      ((dBack 33 (by decide)).trans h.slotWord) ((dBack 34 (by decide)).trans h.slotWidth) dRet dMatch
  have eKeep j (hj : 10 ≤ j) : e.mem.regs j = b.mem.regs j :=
    (run_preserves_high junk ω (show writesBelow confirmSlottedRow 10 = true by decide) ⟨0, d.mem, .running⟩ 24 j hj).trans
      (dKeep j hj)
  have eRet : e.mem.regs 31 ≠ .word 0 := (eKeep 31 (by decide)).symm ▸ bRet
  let f := run junk saveDeletionRank ω ⟨0, e.mem, .running⟩ 3
  have hf := saveDeletionRank_state junk ω e.mem
  obtain ⟨k, hK, hAnswer⟩ : ∃ k : BitVec w, e.mem.regs 0 = .word k ∧
      ((x ∉ keys ∧ k = 0) ∨ ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧ k = W (i + 1)) := by
    rcases eLookup with ⟨hn, h0⟩ | ⟨i, hi, he, h0⟩
    · exact ⟨0, h0, Or.inl ⟨hn, rfl⟩⟩
    · exact ⟨W (i + 1), h0, Or.inr ⟨i, hi, he, rfl⟩⟩
  rw [hK] at hf
  have hf' : f = ⟨2, (e.mem.setReg 7 (.word 1)).setReg 38 (.word (k - 1)), .halted⟩ := hf
  have tr : FragmentSequenceTrace junk ω 31 deletionNominationStages 84 m f.mem :=
    .consChecked (by decide) (by decide) h.outerReturn aH
      (.consChecked (by decide) (by decide) aRet (congrArg Config.status hb)
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc)
          (.consChecked (by decide) (by decide) cRet dH
            (.consChecked (by decide) (by decide) dRet eH
              (.consChecked (by decide) (by decide) eRet (congrArg Config.status hf') (.nil _))))))
  have hOut : out = ⟨(linkSequence 31 0 deletionNominationStages).length, f.mem, .halted⟩ :=
    tr.halt junk ω 31
  have fKeep j (hj : 10 ≤ j) (h38 : j ≠ 38) : f.mem.regs j = b.mem.regs j := by
    rw [hf']
    simpa [Mem.setReg, Function.update, show j ≠ 7 by omega, h38] using eKeep j hj
  have fLookup : f.mem.regs 0 = .word k := by rw [hf']; simpa [Mem.setReg, Function.update] using hK
  rw [hOut]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf']; exact eHeap.trans (dHeap.trans bMem.1)
  · rw [hf']; exact eNext.trans (dNext.trans bMem.2.1)
  · rw [hf']; exact eCoin.trans (dCoin.trans bMem.2.2)
  · rw [fKeep 80 (by decide) (by decide), hb]
    simpa [Mem.setReg, Function.update] using aQ
  · rcases hAnswer with ⟨hn, hk⟩ | ⟨i, hi, he, hk⟩
    · exact Or.inl ⟨hn, fLookup.trans (congrArg Val.word hk)⟩
    · refine Or.inr ⟨i, hi, he, fLookup.trans (congrArg Val.word hk), ?_⟩
      have hSub : W (i + 1) - 1#w = W i := by
        change BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i
        rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (by omega)]
        simp
      rw [hf']
      simp [Mem.setReg, Function.update, hk, hSub]
  · intro j hj hj38 hj80
    exact (fKeep j hj hj38).trans (bKeep j hj hj80)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

set_option maxHeartbeats 1600000 in
theorem readAndErasePackedField_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (rows : List ℕ) (r i : ℕ) (hi : i < rows.length) (hr : 0 < r)
    (hFit : r * rows.length ≤ w) (hRows : ∀ x ∈ rows, x < 2 ^ r)
    (hWord : m.regs 0 = .word (BitVec.ofNat w (pack r rows)))
    (hIndex : m.regs 1 = .word (BitVec.ofNat w i)) (hWidth : m.regs 2 = .word (BitVec.ofNat w r)) :
    let out := run junk readAndErasePackedField ω ⟨0, m, .running⟩ 14
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w (pack r (rows.eraseIdx i))) ∧
      out.mem.regs 3 = .word (BitVec.ofNat w rows[i]) := by
  intro out
  let W := BitVec.ofNat w
  let p := r * i
  let x := rows[i]
  let a := rows.take i
  let b := rows.drop (i + 1)
  let word := pack r rows
  have ha : a.length = i := by simp [a, Nat.min_eq_left hi.le]
  have hSplit : a ++ x :: b = rows := by
    change rows.take i ++ rows[i] :: rows.drop (i + 1) = rows
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hErase : rows.eraseIdx i = a ++ b := List.eraseIdx_eq_take_drop_succ rows i
  have hLeft y (hy : y ∈ a) : y < 2 ^ r := hRows y (hSplit ▸ List.mem_append_left _ hy)
  have hx : x < 2 ^ r := hRows x (List.getElem_mem hi)
  have hRw : r ≤ w := (by simpa using Nat.mul_le_mul_left r (show 1 ≤ rows.length by omega) :
    r ≤ r * rows.length).trans hFit
  have hw : 0 < w := hr.trans_le hRw
  have hp' : p + r ≤ w := by
    change r * i + r ≤ w
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left r (Nat.succ_le_of_lt hi)).trans hFit
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hpw : p + r < 2 ^ w := hp'.trans_lt Nat.lt_two_pow_self
  have hWordFit : word < 2 ^ w :=
    (pack_bound r rows hRows).trans_le (Nat.pow_le_pow_right (by decide) hFit)
  have hMul : W i * W r = W p := by
    rw [show p = i * r from Nat.mul_comm _ _]
    exact BitVec.ofNat_mul_ofNat _ _
  have hAdd : W p + W r = W (p + r) := (BitVec.ofNat_add _ _).symm
  have hMaskP : (1#w <<< (W p).toNat) - 1#w = W (2 ^ p - 1) := word_mask w p hw hp
  have hMaskR : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) :=
    word_mask w r hw (hRw.trans_lt Nat.lt_two_pow_self)
  have hRead : (W word >>> (W p).toNat) &&& W (2 ^ r - 1) = W x := by
    rw [word_shr w _ _ hWordFit hp, ← BitVec.ofNat_and]
    exact congrArg W (pack_get_field r rows i hi hRows)
  have hEraseWord : (W word >>> (W (p + r)).toNat <<< (W p).toNat) +
      (W word &&& W (2 ^ p - 1)) = W (pack r (rows.eraseIdx i)) := by
    rw [word_shr w _ _ hWordFit hpw, word_shl w _ _ hp, ← BitVec.ofNat_and, ← BitVec.ofNat_add, hErase]
    apply congrArg W
    have he := pack_erase r a b x hLeft hx
    simpa only [hSplit, ha, p, word] using he
  dsimp only [W, p, word, x] at hMul hAdd hMaskP hMaskR hRead hEraseWord
  simp [out, run, Function.iterate_succ_apply', step, readAndErasePackedField,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    hWord, hIndex, hWidth, hMul, hAdd, hMaskP, hMaskR, hRead, hEraseWord]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadEraseField_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (src index width : ℕ) (hi : 2 ≤ index) (hw : 2 ≤ width) :
    run junk (loadEraseField src index width) ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 0 (m.regs src)).setReg 1 (m.regs index)).setReg 2 (m.regs width), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadEraseField, Mem.setReg, Function.update,
    show index ≠ 0 by omega, show width ≠ 0 by omega, show width ≠ 1 by omega]

private theorem saveEraseField_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (dst removed : ℕ) (hd : dst ≠ 3) :
    run junk (saveEraseField dst removed) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg dst (m.regs 0)).setReg removed (m.regs 3), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveEraseField, Mem.setReg, Function.update, Ne.symm hd]

attribute [local irreducible] run

theorem eraseSavedField_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (src index width dst removed : ℕ) (hidx : 2 ≤ index) (hwr : 2 ≤ width)
    (hd : dst ≠ 3) (hDiff : dst ≠ removed) (hd68 : dst ≠ 68) (hr68 : removed ≠ 68)
    (rows : List ℕ) (r i : ℕ) (hi : i < rows.length) (hr : 0 < r)
    (hFit : r * rows.length ≤ w) (hRows : ∀ x ∈ rows, x < 2 ^ r)
    (hWord : m.regs src = .word (BitVec.ofNat w (pack r rows)))
    (hIndex : m.regs index = .word (BitVec.ofNat w i))
    (hWidth : m.regs width = .word (BitVec.ofNat w r)) (hRet : m.regs 68 ≠ .word 0) :
    let out := run junk (eraseSavedField src index width dst removed) ω ⟨0, m, .running⟩ 22
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs dst = .word (BitVec.ofNat w (pack r (rows.eraseIdx i))) ∧
      out.mem.regs removed = .word (BitVec.ofNat w rows[i]) ∧
      ∀ j, 8 ≤ j → j ≠ dst → j ≠ removed → out.mem.regs j = m.regs j := by
  intro out
  let a := run junk (loadEraseField src index width) ω ⟨0, m, .running⟩ 4
  have ha : a = ⟨3, ((m.setReg 0 (m.regs src)).setReg 1 (m.regs index)).setReg 2 (m.regs width), .halted⟩ :=
    loadEraseField_state junk ω m src index width hidx hwr
  have aKeep j (hj : 8 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  have aRet : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ hRet
  let b := run junk readAndErasePackedField ω ⟨0, a.mem, .running⟩ 14
  obtain ⟨bH, bHeap, bNext, bCoin, bWord, bRemoved⟩ :=
    readAndErasePackedField_correct junk ω a.mem rows r i hi hr hFit hRows
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hWord)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hIndex)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hWidth)
  have bKeep j (hj : 8 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow readAndErasePackedField 8 = true by decide)
      ⟨0, a.mem, .running⟩ 14 j hj).trans (aKeep j hj)
  have bRet : b.mem.regs 68 ≠ .word 0 := (bKeep 68 (by decide)).symm ▸ hRet
  let c := run junk (saveEraseField dst removed) ω ⟨0, b.mem, .running⟩ 3
  have hc : c = ⟨2, (b.mem.setReg dst (b.mem.regs 0)).setReg removed (b.mem.regs 3), .halted⟩ :=
    saveEraseField_state junk ω b.mem dst removed hd
  have hLoad : checkLinkedFragment (loadEraseField src index width) 68 = true := by
    simp [checkLinkedFragment, loadEraseField, Instr.inside, Instr.destination, List.range_succ] <;> exact decide_eq_true trivial
  have hSave : checkLinkedFragment (saveEraseField dst removed) 68 = true := by
    simp [checkLinkedFragment, saveEraseField, Instr.inside, Instr.destination, List.range_succ, hd68, hr68] <;> exact decide_eq_true trivial
  have trace : FragmentSequenceTrace junk ω 68 (eraseSavedFieldStages src index width dst removed) 21 m c.mem :=
    .consChecked hLoad (by simp [loadEraseField]) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked hSave (by simp [saveEraseField]) bRet (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 68 0 (eraseSavedFieldStages src index width dst removed)).length,
      c.mem, .halted⟩ := trace.halt junk ω 68
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans ?_, bNext.trans ?_, bCoin.trans ?_, ?_, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; rfl
  · rw [ha]; rfl
  · simpa [Mem.setReg, Function.update, hDiff] using bWord
  · simpa [Mem.setReg, Function.update] using bRemoved
  · intro j hj hjd hjr
    simpa [Mem.setReg, Function.update, hjd, hjr] using bKeep j hj

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem SlottedKeyBlock.eraseRank {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (i : ℕ) :
    SlottedKeyBlock m addr (slots.eraseIdx i) (keys.eraseIdx i) := by
  obtain ⟨B, hB, hOwn, hMap⟩ := h.contents
  have hErase : List.Forall₂ (fun slot key => slot < B.size ∧ B.data slot = .word (BitVec.ofNat w key))
      (slots.eraseIdx i) (keys.eraseIdx i) := by
    clear hB hOwn h
    induction hMap generalizing i with
    | nil => simp
    | cons hHead hTail ih =>
      cases i <;> simp [List.eraseIdx, hHead, hTail, ih]
  exact ⟨⟨B, hB, hOwn, hErase⟩, h.distinct.eraseIdx i,
    fun key hkey => h.wordFit key (List.eraseIdx_subset hkey)⟩

private theorem releaseSavedSlot_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (mask slot : ℕ) (hf : slot < 2 ^ w)
    (hm : m.regs 69 = .word (BitVec.ofNat w mask)) (hs : m.regs 62 = .word (BitVec.ofNat w slot)) :
    let out := run junk releaseSavedSlot ω ⟨0, m, .running⟩ 4
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 69 = .word (BitVec.ofNat w (mask ||| 2 ^ slot)) ∧
      ∀ j, j ≠ 0 → j ≠ 69 → out.mem.regs j = m.regs j := by
  intro out
  have hbit : 1#w <<< (BitVec.ofNat w slot).toNat = BitVec.ofNat w (2 ^ slot) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 slot hf
  simp [out, run, Function.iterate_succ_apply', step, releaseSavedSlot, Mem.setReg, Function.update, BinOp.eval,
    hm, hs, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, hbit, ← BitVec.ofNat_or]
  intro j h0 h69
  simp [h0, h69]

attribute [local irreducible] run

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
/-- Delete the selected logical rank from both matrices and the packed
slot order. The removed care row identifies the parent column, while
the physical slot is released for a later insertion. -/
theorem eraseNodeArrays_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys slots columns : List ℕ) (r s i cap mask keyAddr : ℕ) (hi : i < keys.length)
    (hWidth : columns.length < r) (hs : 0 < s) (hFit : r * keys.length ≤ w)
    (hSF : s * slots.length ≤ w) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s)
    (hKey : SlottedKeyBlock m keyAddr slots keys) (hAvail : SlotAvailability cap mask slots)
    (hRows : WordBundle m 21 (fixedMatchWords keys columns r))
    (hRank : m.regs 38 = .word (BitVec.ofNat w i))
    (hSlots : m.regs 64 = .word (BitVec.ofNat w (pack s slots)))
    (hSW : m.regs 59 = .word (BitVec.ofNat w s)) (hMask : m.regs 69 = .word (BitVec.ofNat w mask))
    (h68 : m.regs 68 ≠ .word 0) (h83 : m.regs 83 ≠ .word 0) :
    let W := BitVec.ofNat w
    let lo := keys.eraseIdx i
    let newSlots := slots.eraseIdx i
    let nextMask := mask ||| 2 ^ slots[i]'(hKey.length_eq.symm ▸ hi)
    let out := run junk eraseNodeArrays ω ⟨0, m, .running⟩ 71
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 51 = .word (W (pack r (lo.map (fun key => project columns (rowBranch keys.toFinset key))))) ∧
      out.mem.regs 52 = .word (W (pack r (lo.map (fun key => project columns (rowCare keys.toFinset key))))) ∧
      out.mem.regs 76 = .word (W (project columns (rowCare keys.toFinset keys[i]))) ∧
      out.mem.regs 58 = .word (W (pack s newSlots)) ∧ out.mem.regs 69 = .word (W nextMask) ∧
      SlottedKeyBlock out.mem keyAddr newSlots lo ∧ SlotAvailability cap nextMask newSlots ∧
      (∀ j, 8 ≤ j → j ∉ [51, 52, 58, 62, 69, 76, 86] → out.mem.regs j = m.regs j) := by
  intro W lo newSlots nextMask out
  let bs := keys.map (fun k => project columns (rowBranch keys.toFinset k))
  let cs := keys.map (fun k => project columns (rowCare keys.toFinset k))
  have hr : 0 < r := by omega
  have hiS : i < slots.length := hKey.length_eq.symm ▸ hi
  have hFitDigit (f : ℕ → Bool) : project columns f < 2 ^ r :=
    (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hWidth.le)
  have hBF : ∀ x ∈ bs, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hFitDigit _
  have hCF : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hFitDigit _
  have hSlotDigits : ∀ x ∈ slots, x < 2 ^ s := fun k hk => (hAvail.liveFits k hk).trans_le hCapSlot
  have hBranches : m.regs 21 = .word (W (pack r bs)) := by
    simpa [fixedMatchWords, bs, W] using hRows 0 (by simp [fixedMatchWords])
  have hCare : m.regs 22 = .word (W (pack r cs)) := by
    simpa [fixedMatchWords, cs, W] using hRows 1 (by simp [fixedMatchWords])
  have hRW : m.regs 25 = .word (W r) := by
    simpa [fixedMatchWords, W] using hRows 4 (by simp [fixedMatchWords])
  let a := run junk (eraseSavedField 22 38 25 52 76) ω ⟨0, m, .running⟩ 22
  obtain ⟨aH, aHeap, aNext, aCoin, aCare, aGone, aKeep⟩ :=
    eraseSavedField_correct junk ω m 22 38 25 52 76 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) cs r i (by simpa [cs] using hi) hr
      (by simpa [cs] using hFit) hCF hCare hRank hRW h68
  have a68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide) (by decide) (by decide)).symm ▸ h68
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide) (by decide)).symm ▸ h83
  let b := run junk (eraseSavedField 21 38 25 51 86) ω ⟨0, a.mem, .running⟩ 22
  obtain ⟨bH, bHeap, bNext, bCoin, bBranch, _, bKeep⟩ :=
    eraseSavedField_correct junk ω a.mem 21 38 25 51 86 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) bs r i (by simpa [bs] using hi) hr
      (by simpa [bs] using hFit) hBF ((aKeep 21 (by decide) (by decide) (by decide)).trans hBranches)
      ((aKeep 38 (by decide) (by decide) (by decide)).trans hRank)
      ((aKeep 25 (by decide) (by decide) (by decide)).trans hRW) a68
  have bBack j (hj : j ∈ [38, 59, 64, 68, 69, 83]) : b.mem.regs j = m.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [bKeep _ (by decide) (by decide) (by decide), aKeep _ (by decide) (by decide) (by decide)]
  have b83 : b.mem.regs 83 ≠ .word 0 := (bBack 83 (by decide)).symm ▸ h83
  let c := run junk (eraseSavedField 64 38 59 58 62) ω ⟨0, b.mem, .running⟩ 22
  obtain ⟨cH, cHeap, cNext, cCoin, cSlots, cSlot, cKeep⟩ :=
    eraseSavedField_correct junk ω b.mem 64 38 59 58 62 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) slots s i hiS hs hSF hSlotDigits
      ((bBack 64 (by decide)).trans hSlots) ((bBack 38 (by decide)).trans hRank)
      ((bBack 59 (by decide)).trans hSW) ((bBack 68 (by decide)).symm ▸ h68)
  have cMask : c.mem.regs 69 = .word (W mask) :=
    (cKeep 69 (by decide) (by decide) (by decide)).trans ((bBack 69 (by decide)).trans hMask)
  have c83 : c.mem.regs 83 ≠ .word 0 := (cKeep 83 (by decide) (by decide) (by decide)).symm ▸ b83
  have hSlot : slots[i] < 2 ^ w :=
    ((hAvail.liveFits _ (List.getElem_mem hiS)).le.trans hCap).trans_lt Nat.lt_two_pow_self
  let d := run junk releaseSavedSlot ω ⟨0, c.mem, .running⟩ 4
  obtain ⟨dH, dHeap, dNext, dCoin, dMask, dKeep⟩ :=
    releaseSavedSlot_correct junk ω c.mem mask slots[i] hSlot cMask cSlot
  have trace : FragmentSequenceTrace junk ω 83 eraseNodeArraysStages 70 m d.mem :=
    .consChecked (by decide) (by decide) h83 aH
      (.consChecked (by decide) (by decide) a83 bH
        (.consChecked (by decide) (by decide) b83 cH
          (.consChecked (by decide) (by decide) c83 dH (.nil _))))
  have hOut : out = ⟨(linkSequence 83 0 eraseNodeArraysStages).length, d.mem, .halted⟩ :=
    trace.halt junk ω 83
  have dMem : d.mem.heap = m.heap := dHeap.trans (cHeap.trans (bHeap.trans aHeap))
  have hRelease : SlotAvailability cap nextMask newSlots := by
    let left := slots.take i
    let right := slots.drop (i + 1)
    have hSplit : left ++ slots[i] :: right = slots := by
      change slots.take i ++ slots[i] :: slots.drop (i + 1) = slots
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    have hAv : SlotAvailability cap mask (left ++ slots[i] :: right) := hSplit.symm ▸ hAvail
    have hN : (left ++ slots[i] :: right).Nodup := hSplit.symm ▸ hKey.distinct
    simpa only [nextMask, newSlots, List.eraseIdx_eq_take_drop_succ] using hAv.release hN
  rw [hOut]
  refine ⟨rfl, dMem, dNext.trans (cNext.trans (bNext.trans aNext)),
    dCoin.trans (cCoin.trans (bCoin.trans aCoin)), ?_, ?_, ?_, ?_, dMask, (hKey.eraseRank i).copy dMem, hRelease, ?_⟩
  · rw [dKeep 51 (by decide) (by decide), cKeep 51 (by decide) (by decide) (by decide)]
    simpa only [bs, List.eraseIdx_map, lo] using bBranch
  · rw [dKeep 52 (by decide) (by decide), cKeep 52 (by decide) (by decide) (by decide),
      bKeep 52 (by decide) (by decide) (by decide)]
    simpa only [cs, List.eraseIdx_map, lo] using aCare
  · rw [dKeep 76 (by decide) (by decide), cKeep 76 (by decide) (by decide) (by decide),
      bKeep 76 (by decide) (by decide) (by decide)]
    simpa only [cs, List.getElem_map] using aGone
  · exact (dKeep 58 (by decide) (by decide)).trans cSlots
  · intro j hj hChanged
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hChanged
    rw [dKeep j (by omega) hChanged.2.2.2.2.1,
      cKeep j hj hChanged.2.2.1 hChanged.2.2.2.1,
      bKeep j hj hChanged.1 hChanged.2.2.2.2.2.2,
      aKeep j hj hChanged.2.1 hChanged.2.2.2.2.2.1]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadSavedGuards_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (guard width : ℕ) (hw : width ≠ 0) :
    run junk (loadSavedGuards guard width) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 0 (m.regs guard)).setReg 2 (m.regs width), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadSavedGuards, Mem.setReg, Function.update, hw]

private theorem decrementCount_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (dst n : ℕ) (hn : 0 < n) (hN : n < 2 ^ w) (hi : m.regs 1 = .word (BitVec.ofNat w n)) :
    run junk (decrementCount dst) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 4 (.word 1)).setReg dst (.word (BitVec.ofNat w (n - 1))), .halted⟩ := by
  have hd : BitVec.ofNat w n - 1#w = BitVec.ofNat w (n - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt hn hN) hn
  simp [run, Function.iterate_succ_apply', step, decrementCount, Mem.setReg, Function.update, BinOp.eval, hi, hd]

attribute [local irreducible] run

theorem countAfterErase_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (guard width dst r n : ℕ) (hWidthReg : width ≠ 0) (hDst : dst ≠ 68)
    (hr : 0 < r) (hn : 0 < n) (hrw : r ≤ w) (hFit : r * n ≤ w)
    (hGuard : m.regs guard = .word (BitVec.ofNat w (guards r n)))
    (hWidth : m.regs width = .word (BitVec.ofNat w r)) (hRet : m.regs 68 ≠ .word 0) :
    let out := run junk (countAfterErase guard width dst) ω ⟨0, m, .running⟩ 15
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs dst = .word (BitVec.ofNat w (n - 1)) ∧
      (∀ j, 5 ≤ j → j ≠ dst → out.mem.regs j = m.regs j) := by
  intro out
  let a := run junk (loadSavedGuards guard width) ω ⟨0, m, .running⟩ 3
  have ha : a = ⟨2, (m.setReg 0 (m.regs guard)).setReg 2 (m.regs width), .halted⟩ :=
    loadSavedGuards_state junk ω m guard width hWidthReg
  have aKeep j (hj : 5 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 2 by omega]
  have aRet : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ hRet
  let b := run junk countPackedFields ω ⟨0, a.mem, .running⟩ 8
  obtain ⟨bH, bHeap, bNext, bCoin, bCount⟩ := countPackedFields_correct junk ω a.mem r n hr hrw hFit
    (by rw [ha]; simpa [Mem.setReg, Function.update] using hGuard)
    (by rw [ha]; simpa [Mem.setReg, Function.update] using hWidth)
  have bKeep j (hj : 5 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow countPackedFields 5 = true by decide)
      ⟨0, a.mem, .running⟩ 8 j hj).trans (aKeep j hj)
  have bRet : b.mem.regs 68 ≠ .word 0 := (bKeep 68 (by decide)).symm ▸ hRet
  have hLe : n ≤ r * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ r by omega)
  have hN : n < 2 ^ w := (hLe.trans hFit).trans_lt Nat.lt_two_pow_self
  let c := run junk (decrementCount dst) ω ⟨0, b.mem, .running⟩ 3
  have hc : c = ⟨2, (b.mem.setReg 4 (.word 1)).setReg dst (.word (BitVec.ofNat w (n - 1))), .halted⟩ :=
    decrementCount_state junk ω b.mem dst n hn hN bCount
  have hLoad : checkLinkedFragment (loadSavedGuards guard width) 68 = true := by
    simp [checkLinkedFragment, loadSavedGuards, Instr.inside, Instr.destination, List.range_succ] <;>
      exact decide_eq_true trivial
  have hDec : checkLinkedFragment (decrementCount dst) 68 = true := by
    simp [checkLinkedFragment, decrementCount, Instr.inside, Instr.destination, List.range_succ, hDst] <;>
      exact decide_eq_true trivial
  have trace : FragmentSequenceTrace junk ω 68 (countAfterEraseStages guard width dst) 14 m c.mem :=
    .consChecked hLoad (by simp [loadSavedGuards]) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked hDec (by simp [decrementCount]) bRet (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 68 0 (countAfterEraseStages guard width dst)).length, c.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans ?_, bNext.trans ?_, bCoin.trans ?_, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; rfl
  · rw [ha]; rfl
  · simp [Mem.setReg, Function.update]
  · intro j hj hne
    simpa [Mem.setReg, Function.update, hne, show j ≠ 4 by omega] using bKeep j hj

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadMaskParameters_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width count : ℕ) (hc : count ≠ 0) :
    run junk (loadMaskParameters width count) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 0 (m.regs width)).setReg 1 (m.regs count), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadMaskParameters, Mem.setReg, Function.update, hc]

private theorem saveFieldMasks_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (repeatReg guardReg : ℕ) (hr : repeatReg ≠ 6) :
    run junk (saveFieldMasks repeatReg guardReg) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg repeatReg (m.regs 5)).setReg guardReg (m.regs 6), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveFieldMasks, Mem.setReg, Function.update, Ne.symm hr]

attribute [local irreducible] run

theorem refreshSavedFieldMasks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width count repeatReg guardReg r n : ℕ) (hc : count ≠ 0) (hRepeat : repeatReg ≠ 6)
    (hDiff : repeatReg ≠ guardReg) (hr68 : repeatReg ≠ 68) (hg68 : guardReg ≠ 68)
    (hr : 0 < r) (hrw : r ≤ w) (hFit : r * n ≤ w)
    (hWidth : m.regs width = .word (BitVec.ofNat w r))
    (hCount : m.regs count = .word (BitVec.ofNat w n)) (hRet : m.regs 68 ≠ .word 0) :
    let out := run junk (refreshSavedFieldMasks width count repeatReg guardReg) ω ⟨0, m, .running⟩ 17
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs repeatReg = .word (BitVec.ofNat w (ones r n)) ∧
      out.mem.regs guardReg = .word (BitVec.ofNat w (guards r n)) ∧
      (∀ j, 7 ≤ j → j ≠ repeatReg → j ≠ guardReg → out.mem.regs j = m.regs j) := by
  intro out
  let a := run junk (loadMaskParameters width count) ω ⟨0, m, .running⟩ 3
  have ha : a = ⟨2, (m.setReg 0 (m.regs width)).setReg 1 (m.regs count), .halted⟩ :=
    loadMaskParameters_state junk ω m width count hc
  have aKeep j (hj : 7 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have aRet : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ hRet
  let b := run junk makeFieldMasks ω ⟨0, a.mem, .running⟩ 10
  have haMem : a.mem = (m.setReg 0 (.word (BitVec.ofNat w r))).setReg 1 (.word (BitVec.ofNat w n)) := by
    rw [ha, hWidth, hCount]
  have bSpec := makeFieldMasks_correct junk ω m r n hr hrw hFit
  dsimp only at bSpec
  rw [← haMem] at bSpec
  obtain ⟨bH, bRepeat, bGuard, bHeap, bNext, bCoin⟩ := bSpec
  have bKeep j (hj : 7 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow makeFieldMasks 7 = true by decide)
      ⟨0, a.mem, .running⟩ 10 j hj).trans (aKeep j hj)
  have bRet : b.mem.regs 68 ≠ .word 0 := (bKeep 68 (by decide)).symm ▸ hRet
  let c := run junk (saveFieldMasks repeatReg guardReg) ω ⟨0, b.mem, .running⟩ 3
  have hcMem : c = ⟨2, (b.mem.setReg repeatReg (b.mem.regs 5)).setReg guardReg (b.mem.regs 6), .halted⟩ :=
    saveFieldMasks_state junk ω b.mem repeatReg guardReg hRepeat
  have hLoad : checkLinkedFragment (loadMaskParameters width count) 68 = true := by
    simp [checkLinkedFragment, loadMaskParameters, Instr.inside, Instr.destination, List.range_succ] <;>
      exact decide_eq_true trivial
  have hSave : checkLinkedFragment (saveFieldMasks repeatReg guardReg) 68 = true := by
    simp [checkLinkedFragment, saveFieldMasks, Instr.inside, Instr.destination, List.range_succ, hr68, hg68] <;>
      exact decide_eq_true trivial
  have tr : FragmentSequenceTrace junk ω 68 (refreshSavedFieldMasksStages width count repeatReg guardReg)
      16 m c.mem :=
    .consChecked hLoad (by simp [loadMaskParameters]) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked hSave (by simp [saveFieldMasks]) bRet (congrArg Config.status hcMem) (.nil _)))
  have hOut : out = ⟨(linkSequence 68 0 (refreshSavedFieldMasksStages width count repeatReg guardReg)).length,
      c.mem, .halted⟩ := tr.halt junk ω 68
  rw [hOut, hcMem]
  refine ⟨rfl, bHeap, bNext, bCoin, ?_, ?_, ?_⟩
  · simpa [Mem.setReg, Function.update, hDiff] using bRepeat
  · simpa [Mem.setReg, Function.update] using bGuard
  · intro j hj h1 h2
    simpa [Mem.setReg, Function.update, h1, h2] using bKeep j hj

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem saveErasedRowWidth_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveErasedRowWidth ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 55 (m.regs 25), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveErasedRowWidth, Mem.setReg]

attribute [local irreducible] run

set_option maxRecDepth 4096 in
theorem refreshErasedRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 0 < r) (hn : 0 < n) (hrw : r ≤ w) (hFit : r * n ≤ w)
    (hGuard : m.regs 24 = .word (BitVec.ofNat w (guards r n)))
    (hWidth : m.regs 25 = .word (BitVec.ofNat w r))
    (h68 : m.regs 68 ≠ .word 0) (h83 : m.regs 83 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk refreshErasedRows ω ⟨0, m, .running⟩ 35
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 53 = .word (W (ones r (n - 1))) ∧ out.mem.regs 54 = .word (W (guards r (n - 1))) ∧
      out.mem.regs 55 = .word (W r) ∧ out.mem.regs 65 = .word (W (n - 1)) ∧
      (∀ j, 7 ≤ j → j ∉ [53, 54, 55, 65] → out.mem.regs j = m.regs j) := by
  intro W out
  let a := run junk (countAfterErase 24 25 65) ω ⟨0, m, .running⟩ 15
  obtain ⟨aH, aHeap, aNext, aCoin, aCount, aKeep⟩ :=
    countAfterErase_correct junk ω m 24 25 65 r n (by decide) (by decide) hr hn hrw hFit hGuard hWidth h68
  have a68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide) (by decide)).symm ▸ h68
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide)).symm ▸ h83
  have aWidth : a.mem.regs 25 = .word (W r) := (aKeep 25 (by decide) (by decide)).trans hWidth
  let b := run junk (refreshSavedFieldMasks 25 65 53 54) ω ⟨0, a.mem, .running⟩ 17
  obtain ⟨bH, bHeap, bNext, bCoin, bRep, bGuard, bKeep⟩ :=
    refreshSavedFieldMasks_correct junk ω a.mem 25 65 53 54 r (n - 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr hrw
      ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hFit) aWidth aCount a68
  have b83 : b.mem.regs 83 ≠ .word 0 := (bKeep 83 (by decide) (by decide) (by decide)).symm ▸ a83
  let c := run junk saveErasedRowWidth ω ⟨0, b.mem, .running⟩ 2
  have hc : c = ⟨1, b.mem.setReg 55 (b.mem.regs 25), .halted⟩ := saveErasedRowWidth_state junk ω b.mem
  have tr : FragmentSequenceTrace junk ω 83 refreshErasedRowsStages 34 m c.mem :=
    .consChecked (by decide) (by decide) h83 aH
      (.consChecked (by decide) (by decide) a83 bH
        (.consChecked (by decide) (by decide) b83 (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 83 0 refreshErasedRowsStages).length, c.mem, .halted⟩ :=
    tr.halt junk ω 83
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans aHeap, bNext.trans aNext, bCoin.trans aCoin, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Mem.setReg, Function.update] using bRep
  · simpa [Mem.setReg, Function.update] using bGuard
  · simpa [Mem.setReg, Function.update] using (bKeep 25 (by decide) (by decide) (by decide)).trans aWidth
  · simpa [Mem.setReg, Function.update] using (bKeep 65 (by decide) (by decide) (by decide)).trans aCount
  · intro j hj hOutside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hOutside
    simpa [Mem.setReg, Function.update, hOutside.2.2.1] using
      (bKeep j hj hOutside.1 hOutside.2.1).trans (aKeep j (by omega) hOutside.2.2.2)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

private theorem matched_prefix_bit {keys : Finset ℕ} {query first other : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) (hother : other ∈ keys)
    (hprefix : agreeAbove first other (branchBit query first)) :
    other.testBit (branchBit query first) = first.testBit (branchBit query first) := by
  by_contra hdiff
  have hne : other ≠ first := fun h => hdiff (by rw [h])
  have hbit : branchBit first other = branchBit query first := branchBit_eq hprefix (Ne.symm hdiff)
  have he := hmatch.2 other hother hne
  rw [hbit] at he
  have hneq : query ≠ first := by
    intro h
    apply hfresh
    rw [h]
    exact hmatch.1
  exact differ_at_branch hneq he

private theorem no_care_in_matched_prefix {keys : Finset ℕ} {query first key : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) (hkey : key ∈ keys)
    (hprefix : agreeAbove first key (branchBit query first)) : ¬ Cares keys key (branchBit query first) := by
  rintro ⟨other, hother, hne, hbit⟩
  have hka : agreeAbove key other (branchBit query first) := hbit ▸ agree_above_branch key other
  have hk := matched_prefix_bit hmatch hfresh hkey hprefix
  have ho := matched_prefix_bit hmatch hfresh hother (hprefix.trans hka)
  have hdiff := differ_at_branch (Ne.symm hne)
  rw [hbit] at hdiff
  exact hdiff (hk.trans ho.symm)

/-- When deleting a non-isolated leaf, the lowest tested bit of that
leaf is the one at the branch its sibling now replaces. -/
theorem deletion_pivot_lowest {keys : Finset ℕ} {key first : ℕ} (hkey : key ∈ keys)
    (hmatch : Matches (keys.erase key) key first) :
    Cares keys key (branchBit key first) ∧ ∀ bit, Cares keys key bit → branchBit key first ≤ bit := by
  have hfresh : key ∉ keys.erase key := Finset.notMem_erase _ _
  have hc (bit : ℕ) := cares_insert_new (bit := bit) hmatch hfresh
  simp only [Finset.insert_erase hkey] at hc
  refine ⟨(hc _).mpr (Or.inl rfl), ?_⟩
  intro bit hBit
  rcases (hc bit).mp hBit with h | h
  · exact h.ge
  · exact h.1.le

/-- Erase the deleted leaf's parent branch from exactly the rows with
the same prefix. This describes every bit of every surviving row. -/
theorem cares_erase_iff {keys : Finset ℕ} {query first key bit : ℕ}
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first)
    (hkey : key ∈ keys.erase query) :
    Cares (keys.erase query) key bit ↔ Cares keys key bit ∧
      ¬ (bit = branchBit query first ∧ agreeAbove query key (branchBit query first)) := by
  have hfresh : query ∉ keys.erase query := Finset.notMem_erase _ _
  have hAbove := agree_above_branch query first
  have hc := cares_insert_existing (bit := bit) hmatch hfresh hkey
  rw [Finset.insert_erase hquery] at hc
  constructor
  · intro h
    refine ⟨hc.mpr (Or.inl h), ?_⟩
    rintro ⟨rfl, hp⟩
    exact no_care_in_matched_prefix hmatch hfresh hkey (hAbove.symm.trans hp) h
  · intro ⟨h, hnot⟩
    exact (hc.mp h).resolve_right (fun ⟨hb, hp⟩ => hnot ⟨hb, hAbove.trans hp⟩)

/-- A column away from the deleted leaf's parent remains in use
exactly when it was in use before the deletion. -/
theorem live_column_erase_iff {keys : Finset ℕ} {query first bit : ℕ}
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first)
    (hbit : bit ≠ branchBit query first) :
    (∃ key ∈ keys.erase query, Cares (keys.erase query) key bit) ↔
      ∃ key ∈ keys, Cares keys key bit := by
  constructor
  · rintro ⟨key, hkey, hc⟩
    exact ⟨key, Finset.mem_of_mem_erase hkey, ((cares_erase_iff hquery hmatch hkey).mp hc).1⟩
  · rintro ⟨key, hkey, hc⟩
    by_cases he : key = query
    · subst key
      have hfresh : query ∉ keys.erase query := Finset.notMem_erase _ _
      have hp := cares_insert_new (bit := bit) hmatch hfresh
      rw [Finset.insert_erase hquery] at hp
      exact ⟨first, hmatch.1, ((hp.mp hc).resolve_left hbit).2⟩
    · have hk : key ∈ keys.erase query := Finset.mem_erase.mpr ⟨he, hkey⟩
      exact ⟨key, hk, (cares_erase_iff hquery hmatch hk).mpr ⟨hc, fun h => hbit h.1⟩⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

/-- Subtracting one flips the low zero bits and the first set bit. -/
theorem xor_pred_of_lowest (x p : ℕ) (hp : x.testBit p = true)
    (hBelow : ∀ j < p, x.testBit j = false) : x ^^^ (x - 1) = 2 ^ (p + 1) - 1 := by
  induction p generalizing x with
  | zero =>
    have hOdd : x % 2 = 1 := by simpa only [Nat.testBit_zero, decide_eq_true_eq] using hp
    have hHalf : (x - 1) / 2 = x / 2 := by omega
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    cases j with
    | zero =>
      have hEven : (x - 1) % 2 ≠ 1 := by omega
      simp [hOdd, hEven]
    | succ j => simp [Nat.testBit_succ, hHalf]
  | succ p ih =>
    have hEven : x % 2 ≠ 1 := by
      simpa only [Nat.testBit_zero, decide_eq_false_iff_not] using hBelow 0 (by omega)
    have hPos : 0 < x := by
      by_contra! h
      have hz : x = 0 := by omega
      simp [hz] at hp
    have hHalf : (x - 1) / 2 = x / 2 - 1 := by omega
    have hp' : (x / 2).testBit p = true := by simpa only [Nat.testBit_succ] using hp
    have hBelow' (j : ℕ) (hj : j < p) : (x / 2).testBit j = false := by
      simpa only [Nat.testBit_succ] using hBelow (j + 1) (by omega)
    have hRec := ih (x / 2) hp' hBelow'
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    cases j with
    | zero =>
      have hOdd : (x - 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
    | succ j =>
      simp only [Nat.testBit_succ, hHalf, ← Nat.testBit_xor, hRec, Nat.testBit_two_pow_sub_one]
      simp

theorem readLowestSetBit_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (x p : ℕ) (hX : x < 2 ^ w) (hp : x.testBit p = true)
    (hBelow : ∀ j < p, x.testBit j = false)
    (hInput : m.regs 0 = .word (BitVec.ofNat w x)) :
    let out := run junk readLowestSetBit ω ⟨0, m, .running⟩ 5
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w p) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro out
  have hx : 1 ≤ x := by
    have hn : x ≠ 0 := fun hz => by simp [hz] at hp
    omega
  have hSub : BitVec.ofNat w x - 1#w = BitVec.ofNat w (x - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (hx.trans_lt hX) hx
  have hXor : (BitVec.ofNat w x ^^^ BitVec.ofNat w (x - 1)).toNat = 2 ^ (p + 1) - 1 := by
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hX),
      xor_pred_of_lowest x p hp hBelow]
  have hLog : (2 ^ (p + 1) - 1).log2 = p := by
    have hPow : 0 < 2 ^ p := Nat.two_pow_pos _
    apply (Nat.log2_eq_iff (by rw [pow_succ]; omega)).mpr
    constructor
    · rw [pow_succ]; omega
    · have he := Nat.two_pow_pos (p + 1)
      omega
  simp [out, readLowestSetBit, run, Function.iterate_succ_apply', step,
    Mem.setReg, Function.update, BinOp.eval, hInput, hSub, hXor, hLog,
    -BitVec.toNat_xor, -BitVec.toNat_ofNat, -BitVec.toNat_sub]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open Classical in
/-- A surviving row keeps its care and branch fields except for the
removed parent test. The row editor can clear both with one mask. -/
theorem erase_surviving_row_bits {keys : Finset ℕ} {query first key bit : ℕ}
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first)
    (hkey : key ∈ keys.erase query) :
    let clear := decide (bit = branchBit query first ∧ agreeAbove query key (branchBit query first))
    rowCare (keys.erase query) key bit = (rowCare keys key bit && !clear) ∧
      rowBranch (keys.erase query) key bit = (rowBranch keys key bit && !clear) := by
  classical
  intro clear
  have hCare : rowCare (keys.erase query) key bit = (rowCare keys key bit && !clear) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [rowCare, clear, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] using cares_erase_iff (bit := bit) hquery hmatch hkey
  refine ⟨hCare, ?_⟩
  simp only [rowBranch, hCare]
  rw [Bool.and_right_comm]

open FusionFields

/-- The least set bit of the stored care row identifies the projected
column of the deleted key's parent. -/
theorem deletion_pivot_projected {keys : Finset ℕ} {L : ProjectionLayout} {query first : ℕ}
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first)
    (hComplete : L.Complete) (hCover : Covers keys L.positions) :
    let p := branchBit query first
    let col := (L.positions.filter fun q => decide (q < p)).length
    let care := project L.positions (rowCare keys query)
    L.positions[col]? = some p ∧ care.testBit col = true ∧ ∀ j < col, care.testBit j = false := by
  classical
  intro p col care
  obtain ⟨hPivot, hLowest⟩ := deletion_pivot_lowest hquery hmatch
  have hCol : L.positions[col]? = some p :=
    hComplete.existing_column ((hComplete.bits p).mp (hCover query hquery p hPivot))
  refine ⟨hCol, ?_, ?_⟩
  · simp [care, project_bit, hCol, rowCare, hPivot, p]
  · intro j hj
    obtain ⟨hlt, hp⟩ := List.getElem?_eq_some_iff.mp hCol
    have hjl := hj.trans hlt
    have hBefore := (List.pairwise_iff_getElem.mp hComplete.sorted) j col hjl hlt hj
    have hLess : L.positions[j] < p := hBefore.trans_eq hp
    have hNo : ¬ Cares keys query L.positions[j] := fun he => (Nat.not_lt_of_ge (hLowest _ he)) hLess
    simp only [care, project_bit, List.getElem?_eq_getElem hjl]
    simp [rowCare, hNo]

/-- Read the deletion pivot directly from the projected care row. -/
theorem readDeletionPivot_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys : Finset ℕ) (L : ProjectionLayout) (query first : ℕ) (hquery : query ∈ keys)
    (hmatch : Matches (keys.erase query) query first)
    (hComplete : L.Complete) (hCover : Covers keys L.positions) (hFit : L.positions.length ≤ w)
    (hInput : m.regs 0 = .word (BitVec.ofNat w (project L.positions (rowCare keys query)))) :
    let col := (L.positions.filter fun q => decide (q < branchBit query first)).length
    let out := run junk readLowestSetBit ω ⟨0, m, .running⟩ 5
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w col) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  obtain ⟨_, hp, hBelow⟩ := deletion_pivot_projected hquery hmatch hComplete hCover
  exact readLowestSetBit_correct junk ω m _ _
    ((project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hFit)) hp hBelow hInput

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

private def clearBits (value mask : ℕ) : ℕ := value ^^^ (value &&& mask)

private theorem pack_clear_map {α : Type*} (rows : List α) (r : ℕ) (hr : 0 < r)
    (value flag : α → ℕ) (hValue : ∀ k ∈ rows, value k < 2 ^ r) (hFlag : ∀ k ∈ rows, flag k < 2 ^ r) :
    clearBits (pack r (rows.map value)) (pack r (rows.map flag)) =
      pack r (rows.map (fun k => clearBits (value k) (flag k))) := by
  have hBound : ∀ x ∈ rows.map (fun k => value k &&& flag k), x < 2 ^ r := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact Nat.and_lt_two_pow _ (hFlag k hk)
  unfold clearBits
  rw [pack_and r hr _ _ (by simp) (by simpa using hValue) (by simpa using hFlag),
    List.zipWith_map, List.zipWith_self, pack_xor r hr _ _ (by simp) (by simpa using hValue) hBound,
    List.zipWith_map, List.zipWith_self]

open Classical in
private theorem projected_clear {keys : Finset ℕ} {query first key : ℕ} (cols : List ℕ) (col : ℕ)
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first)
    (hk : key ∈ keys.erase query)
    (hcol : ∀ i, cols[i]? = some (branchBit query first) ↔ i = col) :
    let flag := if agreeAbove query key (branchBit query first) then 2 ^ col else 0
    project cols (rowCare (keys.erase query) key) = clearBits (project cols (rowCare keys key)) flag ∧
      project cols (rowBranch (keys.erase query) key) = clearBits (project cols (rowBranch keys key)) flag := by
  intro flag
  have hm := project_mark cols (branchBit query first) col hcol
    (decide (agreeAbove query key (branchBit query first)))
  have hMark : project cols (fun bit => decide (bit = branchBit query first ∧
      agreeAbove query key (branchBit query first))) = flag := by
    by_cases h : agreeAbove query key (branchBit query first)
    all_goals simpa [h, flag] using hm
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    rw [← hMark, clearBits, Nat.testBit_xor, Nat.testBit_and] <;> simp only [project_bit]
  all_goals
    cases he : cols[j]? with
    | none => simp [he]
    | some bit =>
      simp only [he, Option.map_some, Option.getD_some]
      obtain ⟨hc, hb⟩ := erase_surviving_row_bits (bit := bit) hquery hmatch hk
      first | rw [hc] | rw [hb]
      cases rowCare keys key bit <;> cases rowBranch keys key bit <;>
        cases decide (bit = branchBit query first ∧ agreeAbove query key (branchBit query first)) <;> decide

private theorem clearMarkedRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (mask branch care : ℕ) (hmask : m.regs 0 = .word (BitVec.ofNat w mask))
    (hbranch : m.regs 1 = .word (BitVec.ofNat w branch)) (hcare : m.regs 10 = .word (BitVec.ofNat w care)) :
    let out := run junk clearMarkedRows ω ⟨0, m, .running⟩ 5
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 2 = .word (BitVec.ofNat w (clearBits care mask)) ∧
      out.mem.regs 1 = .word (BitVec.ofNat w (clearBits branch mask)) := by
  simp [clearMarkedRows, run, Function.iterate_succ_apply', step, BinOp.eval,
    Mem.setReg, Function.update, hmask, hbranch, hcare, clearBits,
    ← BitVec.ofNat_and, ← BitVec.ofNat_xor]

attribute [local irreducible] run

open Classical in
/-- Clear the parent test in every surviving row using a single packed
prefix comparison. The input contains only the surviving rows in their
old column order. -/
theorem eraseParentFromRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys : Finset ℕ) (query first : ℕ) (hquery : query ∈ keys)
    (hmatch : Matches (keys.erase query) query first) (rows cols : List ℕ) (r col : ℕ)
    (hc : Covers keys cols) (hk : ∀ k ∈ rows, k ∈ keys.erase query)
    (hwidth : cols.length < r) (hcol : col < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (hindex : ∀ i, cols[i]? = some (branchBit query first) ↔ i = col) (hsort : cols.Pairwise (· < ·)) :
    let W := BitVec.ofNat w
    let p := branchBit query first
    let q := project cols query.testBit
    let b := fun k => project cols (rowBranch keys k)
    let c := fun k => project cols (rowCare keys k)
    let saved := m.putWords 10 [pack r (rows.map c), 0, 1]
    let start := saved.putWords 0 [q, pack r (rows.map b), pack r (rows.map c), ones r rows.length,
      guards r rows.length, col + 1, 0, r - 1 - col]
    let out := run junk eraseParentFromRows ω ⟨0, start, .running⟩ 21
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 2 = .word (W (pack r (rows.map (fun k => project cols (rowCare (keys.erase query) k))))) ∧
      out.mem.regs 1 = .word (W (pack r (rows.map (fun k => project cols (rowBranch (keys.erase query) k))))) := by
  intro W p q b c saved start out
  let mark := fun k => if agreeAbove query k p then 2 ^ col else 0
  let a := run junk markPrefixRows ω ⟨0, start, .running⟩ 15
  have hrow k (h : k ∈ rows) : k ∈ keys := Finset.mem_of_mem_erase (hk k h)
  have horder j i (h : cols[j]? = some i) : p < i ↔ col < j :=
    above_pivot_iff_index hsort ((hindex col).mpr rfl) h
  obtain ⟨aH, aHeap, aNext, aCoin, aMark⟩ :=
    markPrefixRows_correct junk ω saved query p rows cols r col hc hquery hrow hwidth hcol hrw hfit horder
  have aKeep j (hj : 10 ≤ j) : a.mem.regs j = start.regs j :=
    run_preserves_high junk ω (show writesBelow markPrefixRows 10 = true by decide)
      ⟨0, start, .running⟩ 15 j hj
  have aBranch : a.mem.regs 1 = .word (W (pack r (rows.map b))) := by
    rw [show a.mem.regs 1 = start.regs 1 from run_private_register junk ω
      (checkLinkedFragment_sound (show checkLinkedFragment markPrefixRows 1 = true by decide)).2
      ⟨0, start, .running⟩ 15]
    simp [start, W, Mem.putWords, Mem.setReg, Function.update]
  have aCare : a.mem.regs 10 = .word (W (pack r (rows.map c))) := by
    rw [aKeep 10 (by decide)]
    simp [start, saved, W, Mem.putWords, Mem.setReg, Function.update]
  have hRet : start.regs 12 ≠ .word 0 := by
    simp [start, saved, Mem.putWords, Mem.setReg, Function.update, show w ≠ 0 by omega]
  let z := run junk clearMarkedRows ω ⟨0, a.mem, .running⟩ 5
  obtain ⟨zH, zHeap, zNext, zCoin, zCare, zBranch⟩ :=
    clearMarkedRows_correct junk ω a.mem (pack r (rows.map mark)) (pack r (rows.map b))
      (pack r (rows.map c)) aMark aBranch aCare
  have trace : FragmentSequenceTrace junk ω 12 [markPrefixRows, clearMarkedRows] 20 start z.mem :=
    .consChecked (by decide) (by decide) hRet aH
      (.consChecked (by decide) (by decide) ((aKeep 12 (by decide)).symm ▸ hRet) zH (.nil _))
  have hOut : out = ⟨(linkSequence 12 0 [markPrefixRows, clearMarkedRows]).length, z.mem, .halted⟩ :=
    trace.halt junk ω 12
  have hFitMark k (_ : k ∈ rows) : mark k < 2 ^ r := by
    dsimp [mark]
    split
    · exact Nat.pow_lt_pow_right (by decide) hcol
    · exact Nat.two_pow_pos _
  have hFits (f : ℕ → Bool) : project cols f < 2 ^ r :=
    (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  rw [hOut]
  refine ⟨rfl, zHeap.trans aHeap, zNext.trans aNext, zCoin.trans aCoin, ?_, ?_⟩
  · rw [zCare, pack_clear_map rows r (by omega) c mark (fun _ _ => hFits _) hFitMark]
    congr 2
    apply congrArg (pack r)
    exact List.map_congr_left (fun k h => (projected_clear cols col hquery hmatch (hk k h) hindex).1.symm)
  · rw [zBranch, pack_clear_map rows r (by omega) b mark (fun _ _ => hFits _) hFitMark]
    congr 2
    apply congrArg (pack r)
    exact List.map_congr_left (fun k h => (projected_clear cols col hquery hmatch (hk k h) hindex).2.symm)

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The survivor matrices in the old row model, with the projected
deleted key and the removed care row saved for prefix selection. -/
structure DeletionPatchReady {w : ℕ} (m : Mem w) (keys : Finset ℕ) (rows cols : List ℕ)
    (query r : ℕ) : Prop where
  branches : m.regs 51 = .word (BitVec.ofNat w (pack r (rows.map fun k => project cols (rowBranch keys k))))
  care : m.regs 52 = .word (BitVec.ofNat w (pack r (rows.map fun k => project cols (rowCare keys k))))
  repeatWord : m.regs 53 = .word (BitVec.ofNat w (ones r rows.length))
  guardWord : m.regs 54 = .word (BitVec.ofNat w (guards r rows.length))
  width : m.regs 55 = .word (BitVec.ofNat w r)
  removedCare : m.regs 76 = .word (BitVec.ofNat w (project cols (rowCare keys query)))
  projected : m.regs 80 = .word (BitVec.ofNat w (project cols query.testBit))

private def patchSavedInput {w : ℕ} (m : Mem w) (col : ℕ) : Mem w :=
  (m.setReg 77 (.word (BitVec.ofNat w col))).setReg 8 (.word 1)

set_option maxHeartbeats 5100000 in
private theorem prepareParentPatch_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys : Finset ℕ) (rows cols : List ℕ) (query r col : ℕ)
    (h : DeletionPatchReady m keys rows cols query r) (hcol : col < r) (hrw : r ≤ w)
    (hPivot : m.regs 0 = .word (BitVec.ofNat w col)) :
    let b := pack r (rows.map fun k => project cols (rowBranch keys k))
    let c := pack r (rows.map fun k => project cols (rowCare keys k))
    let saved := (patchSavedInput m col).putWords 10 [c, 0, 1]
    let staged := saved.putWords 0 [project cols query.testBit, b, c, ones r rows.length,
      guards r rows.length, col + 1, 0, r - 1 - col]
    run junk prepareParentPatch ω ⟨0, m, .running⟩ 14 = ⟨13, staged, .halted⟩ := by
  intro b c saved staged
  let W := BitVec.ofNat w
  have hAdd : W col + 1#w = W (col + 1) := (BitVec.ofNat_add _ _).symm
  have hSub : W r - W (col + 1) = W (r - 1 - col) := by
    dsimp only [W]
    have hi : col + 1 ≤ r := Nat.succ_le_of_lt hcol
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ ((hi.trans hrw).trans_lt Nat.lt_two_pow_self) hi]
    congr 1
    omega
  dsimp only [W] at hAdd hSub
  simp [run, Function.iterate_succ_apply', step, prepareParentPatch, staged, saved, patchSavedInput, b, c,
    Mem.setReg, Mem.putWords, Function.update, BinOp.eval, hPivot, h.width, h.projected, h.branches, h.care,
    h.repeatWord, h.guardWord, hAdd, hSub]
  funext j
  by_cases hj : j ≤ 12
  · interval_cases j <;> simp [Function.update]
  · by_cases h77 : j = 77
    · subst j
      simp [Function.update]
    · simp [Function.update, h77, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega,
        show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega,
        show j ≠ 12 by omega]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
/-- Find the parent from the deleted row and clear the corresponding
prefix block of both survivor matrices. No original-key witness is
needed as an operational input. -/
theorem patchSavedDeletionRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys : Finset ℕ) (L : ProjectionLayout) (rows : List ℕ) (query first r : ℕ)
    (hQuery : query ∈ keys) (hMatch : Matches (keys.erase query) query first)
    (hComplete : L.Complete) (hCover : Covers keys L.positions) (hRows : ∀ k ∈ rows, k ∈ keys.erase query)
    (hwidth : L.positions.length < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (h : DeletionPatchReady m keys rows L.positions query r) (hRet : m.regs 83 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk patchSavedDeletionRows ω ⟨0, m, .running⟩ 46
    let col := (L.positions.filter fun q => decide (q < branchBit query first)).length
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 51 = .word (W (pack r (rows.map fun k => project L.positions (rowBranch (keys.erase query) k)))) ∧
      out.mem.regs 52 = .word (W (pack r (rows.map fun k => project L.positions (rowCare (keys.erase query) k)))) ∧
      out.mem.regs 77 = .word (W col) ∧
      (∀ j, 13 ≤ j → j ≠ 51 → j ≠ 52 → j ≠ 77 → out.mem.regs j = m.regs j) := by
  intro W out col
  let bword := pack r (rows.map fun k => project L.positions (rowBranch keys k))
  let cword := pack r (rows.map fun k => project L.positions (rowCare keys k))
  let q := project L.positions query.testBit
  let a := run junk loadRemovedCare ω ⟨0, m, .running⟩ 2
  have ha : a = ⟨1, m.setReg 0 (m.regs 76), .halted⟩ := by
    simp [a, loadRemovedCare, run, Function.iterate_succ_apply', step, Mem.setReg, Function.update]
  let b := run junk readLowestSetBit ω ⟨0, a.mem, .running⟩ 5
  obtain ⟨bH, bPivot, bHeap, bNext, bCoin⟩ :=
    readDeletionPivot_correct junk ω a.mem keys L query first hQuery hMatch hComplete hCover (by omega)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using h.removedCare)
  obtain ⟨hColAt, _, _⟩ := deletion_pivot_projected hQuery hMatch hComplete hCover
  have hi : col < L.positions.length := (List.getElem?_eq_some_iff.mp hColAt).1
  have hIndex j : L.positions[j]? = some (branchBit query first) ↔ j = col := by
    refine ⟨?_, fun he => he.symm ▸ hColAt⟩
    intro hj
    obtain ⟨hI, hKey⟩ := List.getElem?_eq_some_iff.mp hj
    have hN : L.positions.Nodup := hComplete.sorted.imp (fun he => he.ne)
    exact hN.getElem_inj_iff.mp (hKey.trans (List.getElem?_eq_some_iff.mp hColAt).2.symm)
  have bKeep j (hj : 13 ≤ j) : b.mem.regs j = m.regs j := by
    change (run junk readLowestSetBit ω ⟨0, a.mem, .running⟩ 5).mem.regs j = _
    rw [run_preserves_high junk ω (show writesBelow readLowestSetBit 13 = true by decide) _ 5 j hj, ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega]
  have bReady : DeletionPatchReady b.mem keys rows L.positions query r :=
    ⟨(bKeep 51 (by decide)).trans h.branches, (bKeep 52 (by decide)).trans h.care,
      (bKeep 53 (by decide)).trans h.repeatWord, (bKeep 54 (by decide)).trans h.guardWord,
      (bKeep 55 (by decide)).trans h.width, (bKeep 76 (by decide)).trans h.removedCare,
      (bKeep 80 (by decide)).trans h.projected⟩
  let c := run junk prepareParentPatch ω ⟨0, b.mem, .running⟩ 14
  let staged := ((patchSavedInput b.mem col).putWords 10 [cword, 0, 1]).putWords 0
    [q, bword, cword, ones r rows.length, guards r rows.length, col + 1, 0, r - 1 - col]
  have hc : c = ⟨13, staged, .halted⟩ :=
    prepareParentPatch_state junk ω b.mem keys rows L.positions query r col bReady (hi.trans hwidth) hrw bPivot
  let d := run junk eraseParentFromRows ω ⟨0, c.mem, .running⟩ 21
  have dSpec := eraseParentFromRows_correct junk ω (patchSavedInput b.mem col) keys query first hQuery hMatch
    rows L.positions r col hCover hRows hwidth (hi.trans hwidth) hrw hfit hIndex hComplete.sorted
  have dSpec' : d.status = .halted ∧ d.mem.heap = b.mem.heap ∧ d.mem.next = b.mem.next ∧
      d.mem.coin = b.mem.coin ∧ d.mem.regs 2 = .word (W (pack r
        (rows.map fun k => project L.positions (rowCare (keys.erase query) k)))) ∧
      d.mem.regs 1 = .word (W (pack r (rows.map fun k => project L.positions (rowBranch (keys.erase query) k)))) := by
    dsimp only [d]
    rw [hc]
    exact dSpec
  obtain ⟨dH, dHeap, dNext, dCoin, dCare, dBranch⟩ := dSpec'
  let e := run junk saveParentPatch ω ⟨0, d.mem, .running⟩ 3
  have he : e = ⟨2, (d.mem.setReg 51 (d.mem.regs 1)).setReg 52 (d.mem.regs 2), .halted⟩ := by
    simp [e, saveParentPatch, run, Function.iterate_succ_apply', step, Mem.setReg, Function.update]
  let touched : List ℕ := List.range 13 ++ [77]
  have cKeep j (hj : 13 ≤ j) (h77 : j ≠ 77) : c.mem.regs j = b.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong prepareParentPatch touched = true by decide)
      ⟨0, b.mem, .running⟩ 14 j (by simp [touched, h77]; omega)
  have dKeep j (hj : 13 ≤ j) : d.mem.regs j = c.mem.regs j :=
    run_preserves_high junk ω (show writesBelow eraseParentFromRows 13 = true by decide)
      ⟨0, c.mem, .running⟩ 21 j hj
  have aRet : a.mem.regs 83 ≠ .word 0 := by rw [ha]; simpa [Mem.setReg, Function.update] using hRet
  have bRet : b.mem.regs 83 ≠ .word 0 := (bKeep 83 (by decide)).symm ▸ hRet
  have cRet : c.mem.regs 83 ≠ .word 0 := (cKeep 83 (by decide) (by decide)).symm ▸ bRet
  have dRet : d.mem.regs 83 ≠ .word 0 := (dKeep 83 (by decide)).symm ▸ cRet
  have tr : FragmentSequenceTrace junk ω 83 patchSavedDeletionRowsStages 45 m e.mem :=
    .consChecked (by decide) (by decide) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc)
          (.consChecked (by decide) (by decide) cRet dH
            (.consChecked (by decide) (by decide) dRet (congrArg Config.status he) (.nil _)))))
  have hOut : out = ⟨(linkSequence 83 0 patchSavedDeletionRowsStages).length, e.mem, .halted⟩ :=
    tr.halt junk ω 83
  rw [hOut, he]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dHeap.trans (bHeap.trans (by rw [ha]; rfl))
  · exact dNext.trans (bNext.trans (by rw [ha]; rfl))
  · exact dCoin.trans (bCoin.trans (by rw [ha]; rfl))
  · simpa [Mem.setReg, Function.update] using dBranch
  · simpa [Mem.setReg, Function.update] using dCare
  · simp only [Mem.setReg, Function.update_of_ne (by decide : (77 : ℕ) ≠ 51),
      Function.update_of_ne (by decide : (77 : ℕ) ≠ 52)]
    rw [dKeep 77 (by decide), hc]
    simp [staged, patchSavedInput, Mem.putWords, Mem.setReg, Function.update, W]
  · intro j hj h51 h52 h77
    simp only [Mem.setReg, Function.update_of_ne h51, Function.update_of_ne h52]
    exact (dKeep j hj).trans ((cKeep j hj h77).trans (bKeep j hj))

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The prepared survivor node still has the old column descriptor.
Its matrices await the parent-prefix repair. -/
structure PreparedDeletion {w : ℕ} (m : Mem w) (L : ProjectionLayout) (oldKeys : Finset ℕ)
    (rows slots : List ℕ) (addr keyAddr query r s posWidth cap mask : ℕ) : Prop where
  patch : DeletionPatchReady m oldKeys rows L.positions query r
  projection : StagedProjectionHeader m L
  positions : PositionRankReady m L.positions posWidth
  keysPtr : m.regs 57 = .ptr keyAddr
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  headerPtr : m.regs 60 = .ptr addr
  slotsWord : m.regs 58 = .word (BitVec.ofNat w (pack s slots))
  keysBlock : SlottedKeyBlock m keyAddr slots rows
  bitmap : m.regs 69 = .word (BitVec.ofNat w mask)
  availability : SlotAvailability cap mask slots
  count : m.regs 65 = .word (BitVec.ofNat w rows.length)
  rowReturn : m.regs 32 ≠ .word 0

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4100000 in
/-- Starting with a loaded node and an existing full key, prepare its
survivor matrices and slot metadata before writing any heap cell. -/
theorem loadedDeletionPreparation_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr query r s posWidth cap mask : ℕ)
    (hV : L.Valid w) (hReady : SlottedLookupReady m L keys slots keyAddr r s query)
    (hPtr : m.regs 8 = .ptr addr) (hQuery : query ∈ keys) (hQueryFit : query < 2 ^ w)
    (hCover : Covers keys.toFinset L.positions) (hWidth : L.positions.length < r)
    (hrw : r ≤ w) (hFit : r * keys.length ≤ w) (hs : 0 < s) (hSlotFit : s * slots.length ≤ w)
    (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hAvail : SlotAvailability cap mask slots)
    (hMask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hPos : PositionRankReady (m.setReg 68 (.word 1)) L.positions posWidth)
    (h83 : m.regs 83 ≠ .word 0) :
    ∃ out, FragmentSequenceTrace junk ω 83 loadedDeletionPreparationStages 211 m out ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin ∧
      (∀ j, 83 ≤ j → j ≠ 86 → out.regs j = m.regs j) ∧
      ∃ (i : ℕ) (hi : i < keys.length), keys[i] = query ∧ ∃ next,
        PreparedDeletion out L keys.toFinset (keys.eraseIdx i) (slots.eraseIdx i) addr keyAddr query r s posWidth cap next := by
  let W := BitVec.ofNat w
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hDigits : ∀ j ∈ slots, j < 2 ^ s := fun j hj => (hAvail.liveFits j hj).trans_le hCapSlot
  let a := run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20
  obtain ⟨aH, aHeap, aNext, aCoin, aCap, aKeep⟩ :=
    captureExistingInsertHeader_correct junk ω m L keys slots addr keyAddr query r s hw hReady hPtr
  have aReady : SlottedLookupReady a.mem L keys slots keyAddr r s query := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hReady.keyBlock.copy aHeap⟩
    · intro j hj
      have hn : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [aKeep _ (by omega)]; exact hReady.project.first j hj
    · intro j hj
      have hn : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [aKeep _ (by omega)]; exact hReady.project.second j hj
    · rw [aKeep _ (by decide)]; exact hReady.project.mask
    · rw [aKeep _ (by decide)]; exact hReady.project.input
    · rw [aKeep _ (by decide)]; exact hReady.project.ret
    · intro j hj
      have hn : j < 5 := by simpa [fixedMatchWords] using hj
      rw [aKeep _ (by omega)]; exact hReady.rows j hj
    · rw [aKeep _ (by decide)]; exact hReady.keyPointer
    · rw [aKeep _ (by decide)]; exact hReady.outerReturn
    · rw [aKeep _ (by decide)]; exact hReady.slotWord
    · rw [aKeep _ (by decide)]; exact hReady.slotWidth
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide)).symm ▸ h83
  let b := run junk nominateFusionDeletion ω ⟨0, a.mem, .running⟩ 85
  obtain ⟨bH, bHeap, bNext, bCoin, bProject, bLookup, bKeep⟩ :=
    nominateFusionDeletion_correct junk ω a.mem L keys slots keyAddr r s query hV aReady hQueryFit
      hCover hWidth hrw hFit hs hSlotFit hDigits
  obtain ⟨i, hi, he, _, bRank⟩ := bLookup.resolve_left (fun h => h.1 hQuery)
  have bRows : WordBundle b.mem 21 (fixedMatchWords keys L.positions r) := by
    intro j hj
    have h5 : j < 5 := by simpa [fixedMatchWords] using hj
    rw [bKeep _ (by omega) (by omega) (by omega)]
    exact aReady.rows j hj
  have b68 : b.mem.regs 68 ≠ .word 0 :=
    (bKeep 68 (by decide) (by decide) (by decide)).symm ▸ aCap.outerReturn
  have b83 : b.mem.regs 83 ≠ .word 0 :=
    (bKeep 83 (by decide) (by decide) (by decide)).symm ▸ a83
  have bKey := aReady.keyBlock.copy bHeap
  have bMask : b.mem.regs 69 = .word (W mask) := by
    rw [bKeep 69 (by decide) (by decide) (by decide), aKeep 69 (by decide)]
    exact hMask
  let c := run junk eraseNodeArrays ω ⟨0, b.mem, .running⟩ 71
  obtain ⟨cH, cHeap, cNext, cCoin, cBranch, cCare, cRemoved, cSlots, cMask, cKey, cAvail, cKeep⟩ :=
    eraseNodeArrays_correct junk ω b.mem keys slots L.positions r s i cap mask keyAddr hi hWidth hs hFit
      hSlotFit hCap hCapSlot bKey hAvail bRows bRank
      ((bKeep 64 (by decide) (by decide) (by decide)).trans aCap.slotsWord)
      ((bKeep 59 (by decide) (by decide) (by decide)).trans aCap.slotWidth) bMask b68 b83
  have c68 : c.mem.regs 68 ≠ .word 0 := (cKeep 68 (by decide) (by decide)).symm ▸ b68
  have c83 : c.mem.regs 83 ≠ .word 0 := (cKeep 83 (by decide) (by decide)).symm ▸ b83
  have cGuard : c.mem.regs 24 = .word (W (guards r keys.length)) := by
    rw [cKeep 24 (by decide) (by decide)]
    simpa [fixedMatchWords, W] using bRows 3 (by simp [fixedMatchWords])
  have cWidth : c.mem.regs 25 = .word (W r) := by
    rw [cKeep 25 (by decide) (by decide)]
    simpa [fixedMatchWords, W] using bRows 4 (by simp [fixedMatchWords])
  let d := run junk refreshErasedRows ω ⟨0, c.mem, .running⟩ 35
  obtain ⟨dH, dHeap, dNext, dCoin, dRep, dGuard, dWidth, dCount, dKeep⟩ :=
    refreshErasedRows_correct junk ω c.mem r keys.length hr (List.length_pos_of_mem hQuery) hrw hFit
      cGuard cWidth c68 c83
  have dBack j (hj : 10 ≤ j) (h38 : j ≠ 38) (h80 : j ≠ 80)
      (hcChange : j ∉ [51, 52, 58, 62, 69, 76, 86]) (hdChange : j ∉ [53, 54, 55, 65]) :
      d.mem.regs j = a.mem.regs j :=
    (dKeep j (by omega) hdChange).trans ((cKeep j (by omega) hcChange).trans (bKeep j hj h38 h80))
  let rows := keys.eraseIdx i
  have hLen : rows.length = keys.length - 1 := List.length_eraseIdx_of_lt hi
  have dProj : StagedProjectionHeader d.mem L := by
    constructor
    · intro j hj
      have h5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [dBack _ (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)]
      exact aCap.first j hj
    · intro j hj
      have h6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [dBack _ (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)]
      exact aCap.second j hj
    · rw [dBack 56 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.mask
  have dPos : PositionRankReady d.mem L.positions posWidth := by
    constructor
    · rw [dBack 70 (by decide) (by decide) (by decide) (by decide) (by decide), aKeep 70 (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.positionsWord
    · rw [dBack 71 (by decide) (by decide) (by decide) (by decide) (by decide), aKeep 71 (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.repeatWord
    · rw [dBack 72 (by decide) (by decide) (by decide) (by decide) (by decide), aKeep 72 (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.guardWord
    · rw [dBack 73 (by decide) (by decide) (by decide) (by decide) (by decide), aKeep 73 (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.fieldWidth
    · rw [dBack 68 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.outerReturn
  have dPatch : DeletionPatchReady d.mem keys.toFinset rows L.positions query r := by
    refine ⟨(dKeep 51 (by decide) (by decide)).trans cBranch, (dKeep 52 (by decide) (by decide)).trans cCare,
      ?_, ?_, dWidth, ?_, ?_⟩
    · rw [hLen]; exact dRep
    · rw [hLen]; exact dGuard
    · rw [dKeep 76 (by decide) (by decide), cRemoved, he]
    · rw [dKeep 80 (by decide) (by decide), cKeep 80 (by decide) (by decide)]
      exact bProject
  have tr : FragmentSequenceTrace junk ω 83 loadedDeletionPreparationStages 211 m d.mem :=
    .consChecked (by decide) (by decide) h83 aH
      (.consChecked (by decide) (by decide) a83 bH
        (.consChecked (by decide) (by decide) b83 cH
          (.consChecked (by decide) (by decide) c83 dH (.nil _))))
  refine ⟨d.mem, tr, dHeap.trans (cHeap.trans (bHeap.trans aHeap)), dNext.trans (cNext.trans (bNext.trans aNext)),
    dCoin.trans (cCoin.trans (bCoin.trans aCoin)), ?_, i, hi, he,
    mask ||| 2 ^ slots[i]'(bKey.length_eq.symm ▸ hi), ?_⟩
  · intro j hj h86
    rw [dBack j (by omega) (by omega) (by omega) (by simp [h86]; omega) (by simp; omega), aKeep j (by omega)]
  · refine ⟨dPatch, dProj, dPos, ?_, ?_, ?_, (dKeep 58 (by decide) (by decide)).trans cSlots, cKey.copy dHeap,
      (dKeep 69 (by decide) (by decide)).trans cMask, cAvail, ?_, ?_⟩
    · rw [dBack 57 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.keyPointer
    · rw [dBack 59 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.slotWidth
    · rw [dBack 60 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.nodePointer
    · rw [hLen]; exact dCount
    · rw [dBack 32 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact aCap.rowReturn

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem pack_eq_zero_iff (r : ℕ) (xs : List ℕ) : pack r xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp [pack, Nat.mul_eq_zero, (Nat.two_pow_pos r).ne', ih, and_comm]

private theorem test_column_digit (value column : ℕ) :
    value &&& 2 ^ column = if value.testBit column then 2 ^ column else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases he : i = column
  · subst i
    cases h : value.testBit column <;> simp [Nat.testBit_and, Nat.testBit_two_pow, h]
  · cases h : value.testBit column <;> simp [Nat.testBit_and, Nat.testBit_two_pow, Ne.symm he, h]

private theorem column_use_iff {r col : ℕ} (hc : col < r) (rows : List ℕ)
    (hRows : ∀ x ∈ rows, x < 2 ^ r) :
    (pack r rows &&& (2 ^ col * ones r rows.length)) = 0 ↔
      ∀ x ∈ rows, x.testBit col = false := by
  let flags := List.replicate rows.length (2 ^ col)
  have hmask : pack r flags = 2 ^ col * ones r rows.length := by
    change pack r (List.replicate rows.length (2 ^ col)) =
      2 ^ col * pack r (List.replicate rows.length 1)
    have he : List.replicate rows.length (2 ^ col) =
        (List.replicate rows.length 1).map (2 ^ col * ·) := by simp
    rw [he, pack_mul_map]
  have hFlag : ∀ x ∈ flags, x < 2 ^ r := fun x hx =>
    (List.mem_replicate.mp hx).2.symm ▸ Nat.pow_lt_pow_right (by decide) hc
  have hZip : rows.zipWith (· &&& ·) flags = rows.map (fun x => x &&& 2 ^ col) := by
    dsimp only [flags]
    clear hmask hFlag hRows
    induction rows with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons]
      rw [ih]
  rw [← hmask, pack_and r (by omega) _ _ (by simp [flags]) hRows hFlag, hZip, pack_eq_zero_iff]
  constructor
  · intro h x hx
    specialize h (x &&& 2 ^ col) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa [test_column_digit, (Nat.two_pow_pos col).ne'] using h
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    simp [test_column_digit, h v hv]

theorem readColumnUse_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (rows : List ℕ) (r col : ℕ) (hCol : col < r) (hr : r ≤ w) (hFit : r * rows.length ≤ w)
    (hRows : ∀ x ∈ rows, x < 2 ^ r)
    (hColumn : m.regs 0 = .word (BitVec.ofNat w col))
    (hCare : m.regs 2 = .word (BitVec.ofNat w (pack r rows)))
    (hRepeat : m.regs 3 = .word (BitVec.ofNat w (ones r rows.length))) :
    let out := run junk readColumnUse ω ⟨0, m, .running⟩ 5
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (out.mem.regs 0 = .word 0 ↔ ∀ x ∈ rows, x.testBit col = false) := by
  intro out
  let W := BitVec.ofNat w
  have hShift : 1#w <<< (W col).toNat = W (2 ^ col) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 col ((hCol.le.trans hr).trans_lt Nat.lt_two_pow_self)
  have hProduct : W (2 ^ col) * W (ones r rows.length) = W (2 ^ col * ones r rows.length) :=
    BitVec.ofNat_mul_ofNat _ _
  have hBound : pack r rows &&& (2 ^ col * ones r rows.length) < 2 ^ w := by
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ ((pack_bound r rows hRows).trans_le (Nat.pow_le_pow_right (by decide) hFit))
  have hZero : W (pack r rows &&& (2 ^ col * ones r rows.length)) = 0#w ↔
      pack r rows &&& (2 ^ col * ones r rows.length) = 0 := by
    constructor
    · intro he
      have he' := congrArg BitVec.toNat he
      dsimp only [W] at he'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound] at he'
      exact he'
    · intro he
      simp [W, he]
  dsimp only [W] at hShift hProduct hZero
  simp [out, run, Function.iterate_succ_apply', step, readColumnUse, BinOp.eval, Mem.setReg,
    Function.update, hColumn, hCare, hRepeat, hShift, hProduct, ← BitVec.ofNat_and, hZero,
    column_use_iff hCol rows hRows, -BitVec.toNat_ofNat, -BitVec.ofNat_pow]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem loadSavedColumnUse_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadSavedColumnUse ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 0 (m.regs 77)).setReg 2 (m.regs 52)).setReg 3 (m.regs 53), .halted⟩ := by
  simp [loadSavedColumnUse, run, Function.iterate_succ_apply', step, Mem.setReg, Function.update]

attribute [local irreducible] run

theorem readSavedColumnUse_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (rows cols : List ℕ) (r col p : ℕ) (hAt : cols[col]? = some p)
    (hWidth : cols.length < r) (hrw : r ≤ w) (hFit : r * rows.length ≤ w)
    (hRows : WordBundle m 51 (fixedMatchWords rows cols r))
    (hIndex : m.regs 77 = .word (BitVec.ofNat w col)) (hRet : m.regs 83 ≠ .word 0) :
    let out := run junk readSavedColumnUse ω ⟨0, m, .running⟩ 10
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (out.mem.regs 0 = .word 0 ↔ ¬ ∃ key ∈ rows.toFinset, Cares rows.toFinset key p) ∧
      (∀ j, 6 ≤ j → out.mem.regs j = m.regs j) := by
  classical
  intro out
  let W := BitVec.ofNat w
  let care := rows.map (fun key => project cols (rowCare rows.toFinset key))
  have hCare : m.regs 52 = .word (W (pack r care)) := by
    simpa [care, fixedMatchWords, W] using hRows 1 (by simp [fixedMatchWords])
  have hRep : m.regs 53 = .word (W (ones r care.length)) := by
    simpa [care, fixedMatchWords, W] using hRows 2 (by simp [fixedMatchWords])
  have hDigits : ∀ x ∈ care, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hWidth.le)
  have hCol : col < r := (List.getElem?_eq_some_iff.mp hAt).1.trans hWidth
  let a := run junk loadSavedColumnUse ω ⟨0, m, .running⟩ 4
  have ha : a = ⟨3, ((m.setReg 0 (m.regs 77)).setReg 2 (m.regs 52)).setReg 3 (m.regs 53), .halted⟩ :=
    loadSavedColumnUse_state junk ω m
  have aKeep j (hj : 6 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega]
  have aRet : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide)).symm ▸ hRet
  let b := run junk readColumnUse ω ⟨0, a.mem, .running⟩ 5
  obtain ⟨bH, bHeap, bNext, bCoin, bUse⟩ :=
    readColumnUse_correct junk ω a.mem care r col hCol hrw (by simpa [care] using hFit) hDigits
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hIndex)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hCare)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hRep)
  have tr : FragmentSequenceTrace junk ω 83 readSavedColumnUseStages 9 m b.mem :=
    .consChecked (by decide) (by decide) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH (.nil _))
  have hOut : out = ⟨(linkSequence 83 0 readSavedColumnUseStages).length, b.mem, .halted⟩ :=
    tr.halt junk ω 83
  have hBit (key : ℕ) :
      (project cols (rowCare rows.toFinset key)).testBit col = false ↔ ¬ Cares rows.toFinset key p := by
    simp [project_bit, hAt, rowCare]
  have hUse : b.mem.regs 0 = .word 0 ↔ ¬ ∃ key ∈ rows.toFinset, Cares rows.toFinset key p := by
    rw [bUse]
    constructor
    · intro hUnused hp
      obtain ⟨key, hk, hTest⟩ := hp
      have hc := hUnused _ (List.mem_map.mpr ⟨key, List.mem_toFinset.mp hk, rfl⟩)
      exact (hBit key).mp hc hTest
    · intro hUnused x hx
      obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hx
      exact (hBit key).mpr (fun hTest => hUnused ⟨key, List.mem_toFinset.mpr hk, hTest⟩)
  rw [hOut]
  refine ⟨rfl, bHeap.trans ?_, bNext.trans ?_, bCoin.trans ?_, hUse, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; rfl
  · rw [ha]; rfl
  · intro j hj
    exact (run_preserves_high junk ω (show writesBelow readColumnUse 6 = true by decide)
      ⟨0, a.mem, .running⟩ 5 j hj).trans (aKeep j hj)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def updatedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Block w :=
  { head with data := Function.update (Function.update (Function.update
    (Function.update (Function.update head.data 20 (m.regs 69)) 21 (m.regs 70))
    22 (m.regs 71)) 23 (m.regs 72)) 24 (m.regs 73) }

private def afterInsertionHeaderStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 24)) with
    heap := Function.update m.heap addr (some (updatedInsertionHeader m head)) }

set_option maxHeartbeats 1800000 in
private theorem storeInsertionHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hown : head.callerOwned = false) (hptr : m.regs 85 = .ptr addr) (hh : m.heap addr = some head) :
    run junk storeInsertionHeader ω ⟨0, m, .running⟩ 11 =
      ⟨10, afterInsertionHeaderStore m head addr, .halted⟩ := by
  have h25 : 25 ≤ 2 ^ w :=
    (show 25 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 25) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h25)]
  simp [run, Function.iterate_succ_apply', step, storeInsertionHeader,
    afterInsertionHeaderStore, updatedInsertionHeader, hown, hptr, hh,
    -BitVec.toNat_ofNat, hNat 20 (by decide), hNat 21 (by decide), hNat 22 (by decide),
    hNat 23 (by decide), hNat 24 (by decide), show 20 < head.size by omega,
    show 21 < head.size by omega, show 22 < head.size by omega, show 23 < head.size by omega,
    show 24 < head.size by omega, Mem.setReg, Function.update]

attribute [local irreducible] run

/-- Writeback reestablishes the entire heap representation for subsequent
queries and insertions, with the same block sizes and coin cursor. -/
theorem storeInsertionHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr r s posWidth cap mask : ℕ) (hw : 5 ≤ w)
    (hsep : keyAddr ≠ addr) (hptr : m.regs 85 = .ptr addr)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hsize : 25 ≤ head.size) (hown : head.callerOwned = false)
    (hcap : ∃ block, m.heap keyAddr = some block ∧ cap ≤ block.size)
    (hfree : SlotAvailability cap mask slots) (hmask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hpos : PositionRankReady m L.positions posWidth) :
    let out := run junk storeInsertionHeader ω ⟨0, m, .running⟩ 11
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ ∃ B,
        InsertionHeapNode out.mem addr keyAddr L keys slots r s posWidth cap mask B ∧
        B.size = head.size ∧ (∀ i, 25 ≤ i → B.data i = head.data i) := by
  intro out
  let B := updatedInsertionHeader m head
  let m' := afterInsertionHeaderStore m head addr
  have hOut : out = ⟨10, m', .halted⟩ :=
    storeInsertionHeader_state junk ω m head addr hw hsize hown hptr hnode.header
  have hHeap : m'.heap addr = some B := by simp [m', afterInsertionHeaderStore, B]
  have hOther (j : ℕ) (hj : j ≠ addr) : m'.heap j = m.heap j := by
    simp [m', afterInsertionHeaderStore, hj]
  have hSizes : blockSizes m' = blockSizes m := by
    funext j
    by_cases he : j = addr
    · subst j
      rw [blockSizes, blockSizes, hHeap, hnode.header]
      rfl
    · simp [blockSizes, hOther j he]
  have hSpace : m'.space = m.space := by
    unfold Mem.space
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = addr
    · subst j
      rw [hHeap, hnode.header]
      rfl
    · rw [hOther j he]
  have hData (j : ℕ) (hj : j < 20) : B.data j = head.data j := by
    simp [B, updatedInsertionHeader, Function.update, show j ≠ 20 by omega, show j ≠ 21 by omega,
      show j ≠ 22 by omega, show j ≠ 23 by omega, show j ≠ 24 by omega]
  rw [hOut]
  refine ⟨rfl, rfl, rfl, hSpace, hSizes, B, ⟨?_, ?_, ?_, hfree⟩, rfl, ?_⟩
  · refine ⟨hHeap, hnode.headerSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [hData _ (by omega)]
      exact hnode.firstWords i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [hData _ (by omega)]
      exact hnode.secondWords i hi
    · intro i hi
      have h5 : i < 5 := by simpa [fixedMatchWords] using hi
      rw [hData _ (by omega)]
      exact hnode.matchingWords i hi
    · exact (hData _ (by decide)).trans hnode.mask
    · exact (hData _ (by decide)).trans hnode.pointer
    · exact (hData _ (by decide)).trans hnode.slotWord
    · exact (hData _ (by decide)).trans hnode.slotWidth
    · refine ⟨?_, hnode.keyBlock.distinct, hnode.keyBlock.wordFit⟩
      rw [hOther _ hsep]
      exact hnode.keyBlock.contents
  · refine ⟨hsize, hown, ?_, ?_, ?_, ?_, ?_⟩
    · simp [B, updatedInsertionHeader, Function.update, hmask]
    · simp [B, updatedInsertionHeader, Function.update, hpos.positionsWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.repeatWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.guardWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.fieldWidth]
  · rw [hOther _ hsep]
    exact hcap
  · intro i hi
    simp [B, updatedInsertionHeader, Function.update, show i ≠ 20 by omega, show i ≠ 21 by omega,
      show i ≠ 22 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega]

/-- Auxiliary writeback touches only the selected header block. -/
theorem storeInsertionHeader_other {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hown : head.callerOwned = false) (hptr : m.regs 85 = .ptr addr) (hh : m.heap addr = some head)
    (i : ℕ) (hi : i ≠ addr) :
    (run junk storeInsertionHeader ω ⟨0, m, .running⟩ 11).mem.heap i = m.heap i := by
  rw [storeInsertionHeader_state junk ω m head addr hw hsize hown hptr hh]
  simp [afterInsertionHeaderStore, hi]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem restoreDeletionPointer_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk restoreDeletionPointer ω ⟨0, m, .running⟩ 2 =
      ⟨1, m.setReg 8 (m.regs 85), .halted⟩ := by
  simp [restoreDeletionPointer, run, Function.iterate_succ_apply', step]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3100000 in
theorem commitErasedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr r s posWidth cap mask : ℕ) (hw : 5 ≤ w) (hSize : 25 ≤ head.size)
    (hHeap : m.heap addr = some head) (hOwn : head.callerOwned = false) (hSep : keyAddr ≠ addr)
    (hKey : SlottedKeyBlock m keyAddr slots keys) (hCap : ∃ B, m.heap keyAddr = some B ∧ cap ≤ B.size)
    (hFree : SlotAvailability cap mask slots) (hPointer : m.regs 85 = .ptr addr)
    (hStage : SlottedHeaderStaging m L keys slots keyAddr r s)
    (hMask : m.regs 69 = .word (BitVec.ofNat w mask)) (hPos : PositionRankReady m L.positions posWidth)
    (h32 : m.regs 32 ≠ .word 0) (h83 : m.regs 83 ≠ .word 0) :
    let out := run junk commitErasedNode ω ⟨0, m, .running⟩ 75
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ B, InsertionHeapNode out.mem addr keyAddr L keys slots r s posWidth cap mask B ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
  intro out
  let a := run junk restoreDeletionPointer ω ⟨0, m, .running⟩ 2
  have ha : a = ⟨1, m.setReg 8 (m.regs 85), .halted⟩ := restoreDeletionPointer_state junk ω m
  have aKeep j (hj : 9 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 8 by omega]
  have aHeap : a.mem.heap = m.heap := by rw [ha]; rfl
  have aNext : a.mem.next = m.next := by rw [ha]; rfl
  have aCoin : a.mem.coin = m.coin := by rw [ha]; rfl
  have aPtr : a.mem.regs 8 = .ptr addr := by rw [ha]; simpa [Mem.setReg, Function.update] using hPointer
  have a32 : a.mem.regs 32 ≠ .word 0 := (aKeep 32 (by decide)).symm ▸ h32
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide)).symm ▸ h83
  have aStage : SlottedHeaderStaging a.mem L keys slots keyAddr r s := by
    constructor
    · intro j hj; rw [aKeep _ (by omega)]; exact hStage.first j hj
    · intro j hj; rw [aKeep _ (by omega)]; exact hStage.second j hj
    · intro j hj; rw [aKeep _ (by omega)]; exact hStage.rows j hj
    · exact (aKeep 56 (by decide)).trans hStage.mask
    · exact (aKeep 57 (by decide)).trans hStage.keysPtr
    · exact (aKeep 58 (by decide)).trans hStage.slotWord
    · exact (aKeep 59 (by decide)).trans hStage.slotWidth
  have aHeader : a.mem.heap addr = some head := (congrFun aHeap addr).trans hHeap
  let b := run junk commitSlottedHeader ω ⟨0, a.mem, .running⟩ 61
  obtain ⟨bH, bNext, bCoin, bSpace, bSizes, B, bNode, bFrame⟩ :=
    commitSlottedNode_correct junk ω a.mem L head keys slots addr keyAddr r s hw (by omega)
      aHeader hOwn hSep (hKey.copy aHeap) aPtr a32 aStage
  obtain ⟨_, _, _, _, bOther, _, _, _, _⟩ :=
    commitSlottedHeader_correct junk ω a.mem head addr hw (by omega) aHeader hOwn aPtr a32
  have bKeep j (hj : 9 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow commitSlottedHeader 9 = true by decide)
      ⟨0, a.mem, .running⟩ 61 j hj).trans (aKeep j hj)
  have b83 : b.mem.regs 83 ≠ .word 0 := (bKeep 83 (by decide)).symm ▸ h83
  have bPtr := (bKeep 85 (by decide)).trans hPointer
  have bPos : PositionRankReady b.mem L.positions posWidth :=
    ⟨(bKeep 70 (by decide)).trans hPos.positionsWord, (bKeep 71 (by decide)).trans hPos.repeatWord,
      (bKeep 72 (by decide)).trans hPos.guardWord, (bKeep 73 (by decide)).trans hPos.fieldWidth,
      (bKeep 68 (by decide)).symm ▸ hPos.ret⟩
  have bCap : ∃ C, b.mem.heap keyAddr = some C ∧ cap ≤ C.size := by
    obtain ⟨C, hC, hSizeC⟩ := hCap
    exact ⟨C, (bOther keyAddr hSep).trans ((congrFun aHeap keyAddr).trans hC), hSizeC⟩
  let c := run junk storeInsertionHeader ω ⟨0, b.mem, .running⟩ 11
  have bSize : 25 ≤ B.size := bFrame.size.symm ▸ hSize
  have bOwn : B.callerOwned = false := bFrame.owner.trans hOwn
  obtain ⟨cH, cNext, cCoin, cSpace, cSizes, C, cNode, cSize, cTail⟩ :=
    storeInsertionHeader_correct junk ω b.mem L B keys slots addr keyAddr r s posWidth cap mask hw
      hSep bPtr bNode bSize bOwn bCap hFree ((bKeep 69 (by decide)).trans hMask) bPos
  have tr : FragmentSequenceTrace junk ω 83 commitErasedNodeStages 74 m c.mem :=
    .consChecked (by decide) (by decide) h83 (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) a83 bH (.consChecked (by decide) (by decide) b83 cH (.nil _)))
  have hOut : out = ⟨(linkSequence 83 0 commitErasedNodeStages).length, c.mem, .halted⟩ :=
    tr.halt junk ω 83
  have aSpace : a.mem.space = m.space := by unfold Mem.space; rw [aNext, aHeap]
  rw [hOut]
  refine ⟨rfl, cNext.trans (bNext.trans aNext), cCoin.trans (bCoin.trans aCoin), cSpace.trans (bSpace.trans aSpace),
    cSizes.trans (bSizes.trans (blockSizes_congr aHeap)), ?_, C, cNode, cSize.trans bFrame.size, ?_⟩
  · intro j hj
    exact (storeInsertionHeader_other junk ω b.mem B addr hw bSize bOwn bPtr bNode.header j hj).trans
      ((bOther j hj).trans (congrFun aHeap j))
  · intro j hj
    exact (cTail j hj).trans (bFrame.data j (by omega))

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Delete a bit and move all higher positions one place down. -/
def removeColumnBit (col x : ℕ) : ℕ :=
  keepBelow col x ^^^ (keepAtOrAbove (col + 1) x >>> 1)

private theorem kept_low_testBit (x cut j : ℕ) :
    (keepBelow cut x).testBit j = (x.testBit j && decide (j < cut)) := by
  simp [keepBelow, Nat.testBit_and, Bool.and_comm]

private theorem kept_high_testBit (x cut j : ℕ) :
    (keepAtOrAbove cut x).testBit j = (x.testBit j && decide (cut ≤ j)) := by
  rw [keepAtOrAbove, Nat.testBit_xor, kept_low_testBit]
  by_cases h : j < cut <;> cases e : x.testBit j <;> simp [h, Nat.not_lt.mp, e]

theorem removeColumnBit_testBit (x col j : ℕ) :
    (removeColumnBit col x).testBit j = if j < col then x.testBit j else x.testBit (j + 1) := by
  rw [removeColumnBit, Nat.testBit_xor, Nat.testBit_shiftRight, kept_low_testBit, kept_high_testBit]
  by_cases h : j < col
  · have hn : ¬ col + 1 ≤ 1 + j := by omega
    simp only [h, hn, if_pos, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.xor_false]
  · have hn : col + 1 ≤ j + 1 := by omega
    simp only [Nat.add_comm 1 j, h, hn, if_false, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.false_xor]

theorem removeColumnBit_project (cols : List ℕ) (f : ℕ → Bool) (col : ℕ) :
    removeColumnBit col (FusionTrie.project cols f) = FusionTrie.project (cols.eraseIdx col) f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [removeColumnBit_testBit]
  simp only [FusionTrie.project_bit, List.getElem?_eraseIdx]
  by_cases h : i < col <;> simp [h]

private theorem repeatedMaskWord (r n x : ℕ) : pack r (List.replicate n x) = x * ones r n := by
  unfold ones
  rw [pack_mul_map]
  simp

private theorem pack_keepBelow (r col : ℕ) (rows : List ℕ) (hr : 0 < r) (hcol : col ≤ r)
    (hrows : ∀ x ∈ rows, x < 2 ^ r) :
    pack r rows &&& ((2 ^ col - 1) * ones r rows.length) = pack r (rows.map (keepBelow col)) := by
  let mask := 2 ^ col - 1
  have hb : mask < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hcol)
  have hz : rows.zipWith (· &&& ·) (List.replicate rows.length mask) = rows.map (keepBelow col) := by
    clear hrows
    induction rows with
    | nil => rfl
    | cons a rows ih =>
      simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]
      rfl
  change pack r rows &&& (mask * ones r rows.length) = _
  rw [← repeatedMaskWord, pack_and r hr _ _ (by simp) hrows
    (fun x hx => (List.mem_replicate.mp hx).2.symm ▸ hb), hz]

/-- Each kept high section is even, so one machine right shift moves
all those sections down without moving bits across row boundaries. -/
theorem pack_removeColumnBit (r col : ℕ) (rows : List ℕ) (hr : 0 < r) (hcol : col < r)
    (hrows : ∀ x ∈ rows, x < 2 ^ r) :
    let packed := pack r rows
    let low := packed &&& ((2 ^ col - 1) * ones r rows.length)
    let high := packed ^^^ (packed &&& ((2 ^ (col + 1) - 1) * ones r rows.length))
    low ^^^ (high >>> 1) = pack r (rows.map (removeColumnBit col)) := by
  intro packed low high
  let upper := rows.map (keepAtOrAbove (col + 1))
  have hLow : low = pack r (rows.map (keepBelow col)) := pack_keepBelow r col rows hr hcol.le hrows
  have hHigh : high = pack r upper := pack_above_cutoff r (col + 1) rows hr hcol hrows
  have hEven : ∀ x ∈ upper, 2 ^ 1 ∣ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    apply Nat.dvd_of_mod_eq_zero
    change keepAtOrAbove (col + 1) y % 2 = 0
    rw [Nat.mod_two_eq_zero_iff_testBit_zero, kept_high_testBit]
    simp
  have hShift : pack r upper >>> 1 = pack r (upper.map (· >>> 1)) := by
    simpa only [Nat.shiftLeft_zero] using pack_band_shr r 1 0 upper hEven
  have hLoFit : ∀ x ∈ rows.map (keepBelow col), x < 2 ^ r := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    unfold keepBelow
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ (hrows y hy)
  have hHiFit : ∀ x ∈ upper.map (· >>> 1), x < 2 ^ r := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    apply (Nat.shiftRight_le _ _).trans_lt
    apply Nat.xor_lt_two_pow (hrows y hy)
    unfold keepBelow
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ (hrows y hy)
  rw [hLow, hHigh, hShift, pack_xor r hr _ _ (by simp [upper]) hLoFit hHiFit]
  simp only [upper, List.map_map, List.zipWith_map, List.zipWith_self, Function.comp_apply]
  rfl

set_option maxHeartbeats 2200000 in
theorem removePackedColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (rows : List ℕ) (r col : ℕ) (hCol : col < r) (hRw : r ≤ w)
    (hFit : r * rows.length ≤ w) (hRows : ∀ x ∈ rows, x < 2 ^ r)
    (hData : m.regs 0 = .word (BitVec.ofNat w (pack r rows)))
    (hIndex : m.regs 1 = .word (BitVec.ofNat w col))
    (hRepeat : m.regs 2 = .word (BitVec.ofNat w (ones r rows.length))) :
    let out := run junk removePackedColumn ω ⟨0, m, .running⟩ 14
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w (pack r (rows.map (removeColumnBit col)))) := by
  intro out
  let W := BitVec.ofNat w
  let packed := pack r rows
  let rep := ones r rows.length
  let lowMask := (2 ^ col - 1) * rep
  let highMask := (2 ^ (col + 1) - 1) * rep
  let high := packed ^^^ (packed &&& highMask)
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hRw
  have hOne : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  have hIndexW : col < 2 ^ w := (hCol.trans_le hRw).trans Nat.lt_two_pow_self
  have hSuccW : col + 1 < 2 ^ w := ((Nat.succ_le_of_lt hCol).trans hRw).trans_lt Nat.lt_two_pow_self
  have hLow : (1#w <<< (W col).toNat) - 1#w = W (2 ^ col - 1) := word_mask w col hw hIndexW
  have hHigh : (1#w <<< (W (col + 1)).toNat) - 1#w = W (2 ^ (col + 1) - 1) :=
    word_mask w (col + 1) hw hSuccW
  have hSucc : W col + 1#w = W (col + 1) := (BitVec.ofNat_add _ _).symm
  have hPacked : packed < 2 ^ w :=
    (pack_bound r rows hRows).trans_le (Nat.pow_le_pow_right (by decide) hFit)
  have hHighFit : high < 2 ^ w := by
    apply Nat.xor_lt_two_pow hPacked
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ hPacked
  have h1 : (1#w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOne]
  have hShift : W high >>> (1 : ℕ) = W (high >>> 1) := by
    simpa only [h1] using word_shr w high 1 hHighFit hOne
  have hFinal : W ((packed &&& lowMask) ^^^ (high >>> 1)) = W (pack r (rows.map (removeColumnBit col))) :=
    congrArg W (pack_removeColumnBit r col rows hr hCol hRows)
  dsimp only [W, high, highMask, lowMask, packed, rep] at hShift hFinal
  dsimp only [W] at hLow hHigh hSucc
  simp [out, run, Function.iterate_succ_apply', step, removePackedColumn, Mem.setReg, Function.update,
    BinOp.eval, hData, hIndex, hRepeat, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, hLow, hHigh, hSucc,
    BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_and, ← BitVec.ofNat_xor, h1, hShift, hFinal]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem loadMatrixColumn_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (src : ℕ) :
    run junk (loadMatrixColumn src) ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 0 (m.regs src)).setReg 1 (m.regs 77)).setReg 2 (m.regs 53), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadMatrixColumn, Mem.setReg, Function.update]

private theorem saveCompactedMatrix_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (dst : ℕ) :
    run junk (saveCompactedMatrix dst) ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg dst (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveCompactedMatrix, Mem.setReg]

attribute [local irreducible] run

private theorem compactSavedMatrix_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (src : ℕ) (hsrc : src ≠ 68) (rows : List ℕ) (r col : ℕ) (hCol : col < r) (hRw : r ≤ w)
    (hFit : r * rows.length ≤ w) (hRows : ∀ x ∈ rows, x < 2 ^ r)
    (hData : m.regs src = .word (BitVec.ofNat w (pack r rows)))
    (hIndex : m.regs 77 = .word (BitVec.ofNat w col))
    (hRepeat : m.regs 53 = .word (BitVec.ofNat w (ones r rows.length))) (hRet : m.regs 68 ≠ .word 0) :
    let out := run junk (compactSavedMatrix src) ω ⟨0, m, .running⟩ 21
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs src = .word (BitVec.ofNat w (pack r (rows.map (removeColumnBit col)))) ∧
      (∀ j, 7 ≤ j → j ≠ src → out.mem.regs j = m.regs j) := by
  intro out
  let a := run junk (loadMatrixColumn src) ω ⟨0, m, .running⟩ 4
  have ha : a = ⟨3, ((m.setReg 0 (m.regs src)).setReg 1 (m.regs 77)).setReg 2 (m.regs 53), .halted⟩ :=
    loadMatrixColumn_state junk ω m src
  have aKeep j (hj : 7 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  have a68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ hRet
  let b := run junk removePackedColumn ω ⟨0, a.mem, .running⟩ 14
  obtain ⟨bH, bHeap, bNext, bCoin, bWord⟩ :=
    removePackedColumn_correct junk ω a.mem rows r col hCol hRw hFit hRows
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hData)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hIndex)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hRepeat)
  have bKeep j (hj : 7 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow removePackedColumn 7 = true by decide)
      ⟨0, a.mem, .running⟩ 14 j hj).trans (aKeep j hj)
  have b68 : b.mem.regs 68 ≠ .word 0 := (bKeep 68 (by decide)).symm ▸ hRet
  let c := run junk (saveCompactedMatrix src) ω ⟨0, b.mem, .running⟩ 2
  have hc : c = ⟨1, b.mem.setReg src (b.mem.regs 0), .halted⟩ := saveCompactedMatrix_state junk ω b.mem src
  have hLoad : checkLinkedFragment (loadMatrixColumn src) 68 = true := by
    simp [checkLinkedFragment, loadMatrixColumn, Instr.inside, Instr.destination, List.range_succ] <;>
      exact decide_eq_true trivial
  have hSave : checkLinkedFragment (saveCompactedMatrix src) 68 = true := by
    simp [checkLinkedFragment, saveCompactedMatrix, Instr.inside, Instr.destination, List.range_succ, hsrc] <;>
      exact decide_eq_true trivial
  have trace : FragmentSequenceTrace junk ω 68 (compactSavedMatrixStages src) 20 m c.mem :=
    .consChecked hLoad (by simp [loadMatrixColumn]) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) a68 bH
        (.consChecked hSave (by simp [saveCompactedMatrix]) b68 (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 68 0 (compactSavedMatrixStages src)).length, c.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans ?_, bNext.trans ?_, bCoin.trans ?_, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; rfl
  · rw [ha]; rfl
  · simpa [Mem.setReg, Function.update] using bWord
  · intro j hj hne
    simpa [Mem.setReg, Function.update, hne] using bKeep j hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem closeSavedRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys cols : List ℕ) (r col : ℕ) (hcol : col < cols.length)
    (hWidth : cols.length < r) (hrw : r ≤ w) (hFit : r * keys.length ≤ w)
    (hRows : WordBundle m 51 (fixedMatchWords keys cols r))
    (hIndex : m.regs 77 = .word (BitVec.ofNat w col)) (h68 : m.regs 68 ≠ .word 0) (h83 : m.regs 83 ≠ .word 0) :
    let out := run junk closeSavedRows ω ⟨0, m, .running⟩ 43
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      WordBundle out.mem 51 (fixedMatchWords keys (cols.eraseIdx col) r) ∧
      (∀ j, 7 ≤ j → j ≠ 51 → j ≠ 52 → out.mem.regs j = m.regs j) := by
  intro out
  let W := BitVec.ofNat w
  let bs := keys.map (fun k => project cols (rowBranch keys.toFinset k))
  let cs := keys.map (fun k => project cols (rowCare keys.toFinset k))
  have hBound (f : ℕ → Bool) : project cols f < 2 ^ r :=
    (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hWidth.le)
  have hB : ∀ x ∈ bs, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hBound _
  have hC : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hBound _
  have hBranch : m.regs 51 = .word (W (pack r bs)) := by
    simpa [fixedMatchWords, W, bs] using hRows 0 (by simp [fixedMatchWords])
  have hCare : m.regs 52 = .word (W (pack r cs)) := by
    simpa [fixedMatchWords, W, cs] using hRows 1 (by simp [fixedMatchWords])
  have hRep : m.regs 53 = .word (W (ones r keys.length)) := by
    simpa [fixedMatchWords, W] using hRows 2 (by simp [fixedMatchWords])
  let a := run junk (compactSavedMatrix 51) ω ⟨0, m, .running⟩ 21
  obtain ⟨aH, aHeap, aNext, aCoin, aBranch, aKeep⟩ :=
    compactSavedMatrix_correct junk ω m 51 (by decide) bs r col (hcol.trans hWidth) hrw
      (by simpa [bs] using hFit) hB hBranch hIndex (by simpa [bs] using hRep) h68
  have a68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide) (by decide)).symm ▸ h68
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide)).symm ▸ h83
  let b := run junk (compactSavedMatrix 52) ω ⟨0, a.mem, .running⟩ 21
  obtain ⟨bH, bHeap, bNext, bCoin, bCare, bKeep⟩ :=
    compactSavedMatrix_correct junk ω a.mem 52 (by decide) cs r col (hcol.trans hWidth) hrw
      (by simpa [cs] using hFit) hC ((aKeep 52 (by decide) (by decide)).trans hCare)
      ((aKeep 77 (by decide) (by decide)).trans hIndex)
      (by rw [aKeep 53 (by decide) (by decide)]; simpa [cs] using hRep) a68
  have tr : FragmentSequenceTrace junk ω 83 closeSavedRowsStages 42 m b.mem :=
    .consChecked (by decide) (by decide) h83 aH (.consChecked (by decide) (by decide) a83 bH (.nil _))
  have hOut : out = ⟨(linkSequence 83 0 closeSavedRowsStages).length, b.mem, .halted⟩ :=
    tr.halt junk ω 83
  have hKeep j (hj : 7 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52) : b.mem.regs j = m.regs j :=
    (bKeep j hj h52).trans (aKeep j hj h51)
  rw [hOut]
  refine ⟨rfl, bHeap.trans aHeap, bNext.trans aNext, bCoin.trans aCoin, ?_, hKeep⟩
  intro i hi
  have hi5 : i < 5 := by simpa [fixedMatchWords] using hi
  interval_cases i
  · rw [show 51 + 0 = 51 by decide, bKeep 51 (by decide) (by decide)]
    simpa [bs, List.map_map, Function.comp_def, removeColumnBit_project, fixedMatchWords] using aBranch
  · simpa [cs, List.map_map, Function.comp_def, removeColumnBit_project, fixedMatchWords] using bCare
  · rw [show 51 + 2 = 53 by decide, hKeep 53 (by decide) (by decide) (by decide)]
    simpa [fixedMatchWords, W] using hRep
  · rw [show 51 + 3 = 54 by decide, hKeep 54 (by decide) (by decide) (by decide)]
    simpa [fixedMatchWords] using hRows 3 (by simp [fixedMatchWords])
  · rw [show 51 + 4 = 55 by decide, hKeep 55 (by decide) (by decide) (by decide)]
    simpa [fixedMatchWords] using hRows 4 (by simp [fixedMatchWords])

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Remove an unused significant position without moving any retained
block or changing any shift parameter. -/
def ProjectionLayout.dropPosition (L : ProjectionLayout) (p : ℕ) : ProjectionLayout :=
  { L with mask := L.mask ^^^ 2 ^ p, positions := L.positions.erase p }

private theorem dropPosition_mask_bit {L : ProjectionLayout} {p : ℕ}
    (hp : L.mask.testBit p = true) (q : ℕ) :
    (L.dropPosition p).mask.testBit q = (decide (q ≠ p) && L.mask.testBit q) := by
  by_cases he : q = p
  · subst q
    simp [ProjectionLayout.dropPosition, Nat.testBit_xor, hp]
  · simp [ProjectionLayout.dropPosition, Nat.testBit_xor, Nat.testBit_two_pow, he, Ne.symm he]

/-- Removing a present column also removes exactly that mask bit from
the finite support. -/
theorem ProjectionLayout.dropPosition_support {L : ProjectionLayout} {p : ℕ}
    (hp : L.mask.testBit p = true) : bitSupport (L.dropPosition p).mask = (bitSupport L.mask).erase p := by
  ext q
  rw [mem_bitSupport, Finset.mem_erase, mem_bitSupport, dropPosition_mask_bit hp, Bool.and_eq_true]
  simp

theorem ProjectionLayout.dropPosition_valid {w : ℕ} {L : ProjectionLayout}
    (hV : L.Valid w) (hComplete : L.Complete) {p : ℕ} (hp : p ∈ L.positions) :
    (L.dropPosition p).Valid w := by
  let R := L.dropPosition p
  have hbit := (hComplete.bits p).mp hp
  have hNodup : L.positions.Nodup := hComplete.sorted.imp (fun he => he.ne)
  have hShrink : R.positions.length ≤ L.positions.length := List.length_erase_le
  have hWithin : p < 2 * L.blockWidth * L.pairs := by
    have h := (Nat.div_lt_iff_lt_mul hV.block_pos).mp (hV.support p hp).1
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hMask : R.mask < 2 ^ (2 * L.blockWidth * L.pairs) :=
    Nat.xor_lt_two_pow hV.mask_fit (Nat.pow_lt_pow_right (by decide) hWithin)
  have hSub (i : ℕ) :
      bitSupport (blockBits L.blockWidth R.mask i <<< L.shift i) ⊆
        bitSupport (blockBits L.blockWidth L.mask i <<< L.shift i) := by
    intro v hv
    obtain ⟨j, hj, ht, hpos⟩ := mem_shifted_block.mp hv
    rw [dropPosition_mask_bit hbit, Bool.and_eq_true] at ht
    exact mem_shifted_block.mpr ⟨j, hj, ht.2, hpos⟩
  refine ⟨hV.block_pos, hV.pairs_pos, hV.input_fit, hMask, hV.shifts_fit, hV.maxShift_lt, hV.carry_bound,
    ?_, ?_, hV.packed_fit, hV.offset_lt, hV.scatter_fit, hV.flags_fit,
    (Nat.mul_le_mul_left _ hShrink).trans hV.width_fit, hShrink.trans hV.count_fit⟩
  · intro q hq
    obtain ⟨hne, hm⟩ := hNodup.mem_erase_iff.mp hq
    have h := hV.support q hm
    exact ⟨h.1, by simp [dropPosition_mask_bit hbit, hne, h.2]⟩
  · intro i hi j hj hne
    exact (hV.disjoint hi hj hne).mono (hSub i) (hSub j)

theorem ProjectionLayout.dropPosition_complete {L : ProjectionLayout}
    (h : L.Complete) {p : ℕ} (hp : p ∈ L.positions) : (L.dropPosition p).Complete := by
  have hNodup : L.positions.Nodup := h.sorted.imp (fun he => he.ne)
  refine ⟨h.sorted.sublist List.erase_sublist, ?_⟩
  intro q
  change q ∈ L.positions.erase p ↔ (L.dropPosition p).mask.testBit q = true
  rw [hNodup.mem_erase_iff, h.bits, dropPosition_mask_bit ((h.bits p).mp hp)]
  simp

/-- The raw list and factor list erase the same index. The multiplication
word for the retained blocks is identical. -/
theorem ProjectionLayout.dropPosition_fields {L : ProjectionLayout} {p col : ℕ}
    (h : L.Complete) (hp : L.positions[col]? = some p) :
    (L.dropPosition p).firstWords = L.firstWords ∧
      (L.dropPosition p).positions = L.positions.eraseIdx col ∧
      reorderFields (L.dropPosition p) = (reorderFields L).eraseIdx col := by
  obtain ⟨hlt, hAt⟩ := List.getElem?_eq_some_iff.mp hp
  have hNodup : L.positions.Nodup := h.sorted.imp (fun he => he.ne)
  have hErase := hNodup.erase_getElem col hlt
  rw [hAt] at hErase
  refine ⟨rfl, hErase, ?_⟩
  change (L.positions.erase p).map (reorderFactor L.blockWidth L.bitOffset L.shift) =
    (L.positions.map (reorderFactor L.blockWidth L.bitOffset L.shift)).eraseIdx col
  rw [hErase, List.eraseIdx_map]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

/-- Dispatch itself costs one step and leaves the memory untouched.
The selected closed fragment has its original trace at the new address. -/
theorem run_dispatchFragments {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre zero nonzero post : Program) (flag t : ℕ) (m : Mem w)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length) :
    let code := pre ++ dispatchFragments pre.length flag zero nonzero ++ post
    let out := run junk code ω ⟨pre.length, m, .running⟩ (1 + t)
    let isZero := m.regs flag = .word 0
    let chosen := if isZero then zero else nonzero
    let addr := pre.length + 1 + (if isZero then 0 else zero.length)
    out = offsetConfig addr (run junk chosen ω ⟨0, m, .running⟩ t) := by
  intro code out isZero chosen addr
  let begin := pre.length + 1
  let jump := begin + zero.length
  let branch : Program := [.bnz flag jump]
  let left := zero.map (Instr.relocated begin)
  let right := nonzero.map (Instr.relocated jump)
  have hcode : code = ((pre ++ branch) ++ left) ++ right ++ post := by
    simp [code, dispatchFragments, begin, jump, branch, left, right, List.append_assoc]
  have hInstr : code[pre.length]? = some (.bnz flag jump) := by
    change (pre ++ dispatchFragments pre.length flag zero nonzero ++ post)[pre.length]? = _
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hStep : run junk code ω ⟨pre.length, m, .running⟩ 1 =
      ⟨if isZero then begin else jump, m, .running⟩ := by
    simp [run, step, hInstr, isZero, begin]
    split <;> rfl
  change run junk code ω ⟨pre.length, m, .running⟩ (1 + t) = _
  rw [run_add_steps, hStep]
  have hBegin : (pre ++ branch).length = begin := by simp [begin, branch]
  have hJump : ((pre ++ branch) ++ left).length = jump := by
    rw [List.length_append, hBegin]
    simp [jump, left]
  by_cases he : isZero
  · have ht := run_closed_relocated junk ω (pre ++ branch) zero (right ++ post)
      ⟨0, m, .running⟩ t hz hlenz
    rw [hcode]
    simpa only [hBegin, left, offsetConfig, Nat.add_zero, if_pos he, chosen, addr, begin, List.append_assoc]
      using ht
  · have ht := run_closed_relocated junk ω ((pre ++ branch) ++ left) nonzero post
      ⟨0, m, .running⟩ t hn hlenn
    rw [hJump] at ht
    rw [hcode]
    simpa only [right, offsetConfig, Nat.add_zero, if_neg he, chosen, addr, jump, begin, List.append_assoc]
      using ht

/-- Attach a conditional continuation to a verified prefix. Both
branches may be checked against the actual state returned by the prefix. -/
theorem FragmentSequenceTrace.dispatchHalt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (ret flag : ℕ) {codes : List Program} {T : ℕ} {m mid : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m mid)
    (pre zero nonzero post : Program) (t : ℕ)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length)
    (hHalt : (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status = .halted) :
    let front := pre ++ linkSequence ret pre.length codes
    let code := front ++ dispatchFragments front.length flag zero nonzero ++ post
    let isZero := mid.regs flag = .word 0
    let addr := front.length + 1 + (if isZero then 0 else zero.length)
    run junk code ω ⟨pre.length, m, .running⟩ (T + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
  intro front code isZero addr
  let switched := dispatchFragments front.length flag zero nonzero
  obtain ⟨s, hs, hsRun⟩ := trace.link junk ω ret pre (switched ++ post)
  have hRun : run junk code ω ⟨pre.length, m, .running⟩ s = ⟨front.length, mid, .running⟩ := by
    simpa only [code, front, switched, List.append_assoc, List.length_append] using hsRun
  have hNext : run junk code ω ⟨front.length, mid, .running⟩ (1 + t) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) :=
    run_dispatchFragments junk ω front zero nonzero post flag t mid hz hn hlenz hlenn
  have hAt : run junk code ω ⟨pre.length, m, .running⟩ (s + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
    rw [run_add_steps, hRun]
    exact hNext
  have hStop : (offsetConfig addr (run junk (if isZero then zero else nonzero)
      ω ⟨0, mid, .running⟩ t)).status ≠ .running := by
    change (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status ≠ .running
    rw [hHalt]
    decide
  rw [show T + (1 + t) = (s + (1 + t)) + (T - s) by omega, run_add_steps, hAt,
    run_stable _ _ _ _ hStop]

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

private theorem zeroProjectionMetadata_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk zeroProjectionMetadata ω ⟨0, m, .running⟩ 20 =
      ⟨4, (((m.setReg 5 (.word 0)).setReg 9 (.word 0)).setReg 10 (.word 0)).setReg 11 (.word 0), .halted⟩ := by
  let z := (((m.setReg 5 (.word 0)).setReg 9 (.word 0)).setReg 10 (.word 0)).setReg 11 (.word 0)
  have hz : run junk zeroProjectionMetadata ω ⟨0, m, .running⟩ 5 = ⟨4, z, .halted⟩ := by
    simp [z, run, Function.iterate_succ_apply', step, zeroProjectionMetadata, Mem.setReg, Function.update]
  rw [show 20 = 5 + 15 by decide, run_add_steps, hz,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]

attribute [local irreducible] run

theorem refreshProjectionMetadataAllowEmpty_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (r n : ℕ) (hr : 1 < r) (hrw : r ≤ w) (hfit : r * n ≤ w)
    (hwidth : m.regs 0 = .word (BitVec.ofNat w r)) (hcount : m.regs 1 = .word (BitVec.ofNat w n)) :
    let W := BitVec.ofNat w
    let out := run junk refreshProjectionMetadataAllowEmpty ω ⟨0, m, .running⟩ 21
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 5 = .word (W (ones r n)) ∧ out.mem.regs 9 = .word (W (collector r n)) ∧
      out.mem.regs 10 = .word (W (r * (n - 1))) ∧ out.mem.regs 11 = .word (W (2 ^ n - 1)) := by
  intro W out
  have hRun := run_dispatchFragments junk ω [] zeroProjectionMetadata refreshProjectionMetadata [] 1 20 m
    (checkLinkedFragment_sound (show checkLinkedFragment zeroProjectionMetadata 68 = true by decide)).1
    (checkLinkedFragment_sound (show checkLinkedFragment refreshProjectionMetadata 68 = true by decide)).1
    (by decide) (by decide)
  dsimp only [List.length_nil, List.nil_append, List.append_nil] at hRun
  change out = _ at hRun
  rw [hRun]
  by_cases he : n = 0
  · subst n
    have hn : m.regs 1 = .word 0 := hcount
    have hZero : run junk (if m.regs 1 = .word 0 then zeroProjectionMetadata else refreshProjectionMetadata)
        ω ⟨0, m, .running⟩ 20 = run junk zeroProjectionMetadata ω ⟨0, m, .running⟩ 20 := by
      rw [if_pos hn]
    rw [hZero, zeroProjectionMetadata_state]
    simp [offsetConfig, Mem.setReg, Function.update, W, collector, ones, pack]
  · have hSize : n < 2 ^ w := by
      have hN : n ≤ r * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ r by omega)
      exact (hN.trans hfit).trans_lt Nat.lt_two_pow_self
    have hn : m.regs 1 ≠ .word 0 := by
      rw [hcount]
      intro h
      apply he
      simpa [Nat.mod_eq_of_lt hSize] using congrArg BitVec.toNat (Val.word.inj h)
    have hNonzero : run junk (if m.regs 1 = .word 0 then zeroProjectionMetadata else refreshProjectionMetadata)
        ω ⟨0, m, .running⟩ 20 = run junk refreshProjectionMetadata ω ⟨0, m, .running⟩ 20 := by
      rw [if_neg hn]
    rw [hNonzero]
    exact refreshProjectionMetadata_correct junk ω m r n hr (Nat.pos_of_ne_zero he) hrw hfit hwidth hcount

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem loadOldProjectionCount_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadProjectionCountConstants ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 0 (m.regs 88)).setReg 1 (m.regs 92), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadProjectionCountConstants, Mem.setReg, Function.update]

private theorem saveReducedProjectionConstants_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveProjectionCountConstants ω ⟨0, m, .running⟩ 5 =
      ⟨4, (((m.setReg 47 (m.regs 5)).setReg 48 (m.regs 9)).setReg 49 (m.regs 10)).setReg
        50 (m.regs 11), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveProjectionCountConstants, Mem.setReg, Function.update]

attribute [local irreducible] run

theorem refreshRemovedProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 1 < r) (hrw : r ≤ w) (hFit : r * n ≤ w)
    (hWidth : m.regs 88 = .word (BitVec.ofNat w r)) (hCount : m.regs 92 = .word (BitVec.ofNat w n))
    (hRet : m.regs 93 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk refreshRemovedProjection ω ⟨0, m, .running⟩ 30
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 47 = .word (W (ones r n)) ∧ out.mem.regs 48 = .word (W (collector r n)) ∧
      out.mem.regs 49 = .word (W (r * (n - 1))) ∧ out.mem.regs 50 = .word (W (2 ^ n - 1)) ∧
      (∀ j, 12 ≤ j → (j < 47 ∨ 50 < j) → out.mem.regs j = m.regs j) := by
  intro W out
  let a := run junk loadProjectionCountConstants ω ⟨0, m, .running⟩ 3
  have ha : a = ⟨2, (m.setReg 0 (m.regs 88)).setReg 1 (m.regs 92), .halted⟩ :=
    loadOldProjectionCount_state junk ω m
  have aKeep j (hj : 12 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have aRet : a.mem.regs 93 ≠ .word 0 := (aKeep 93 (by decide)).symm ▸ hRet
  let b := run junk refreshProjectionMetadataAllowEmpty ω ⟨0, a.mem, .running⟩ 21
  obtain ⟨bH, bHeap, bNext, bCoin, bRepeat, bCollector, bSlide, bMask⟩ :=
    refreshProjectionMetadataAllowEmpty_correct junk ω a.mem r n hr hrw hFit
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hWidth)
      (by rw [ha]; simpa [Mem.setReg, Function.update] using hCount)
  have bKeep j (hj : 12 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow refreshProjectionMetadataAllowEmpty 12 = true by decide)
      ⟨0, a.mem, .running⟩ 21 j hj).trans (aKeep j hj)
  have bRet : b.mem.regs 93 ≠ .word 0 := (bKeep 93 (by decide)).symm ▸ hRet
  let c := run junk saveProjectionCountConstants ω ⟨0, b.mem, .running⟩ 5
  have hc : c = ⟨4, (((b.mem.setReg 47 (b.mem.regs 5)).setReg 48 (b.mem.regs 9)).setReg 49 (b.mem.regs 10)).setReg
      50 (b.mem.regs 11), .halted⟩ := saveReducedProjectionConstants_state junk ω b.mem
  have tr : FragmentSequenceTrace junk ω 93 refreshRemovedProjectionStages 29 m c.mem :=
    .consChecked (by decide) (by decide) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 93 0 refreshRemovedProjectionStages).length, c.mem, .halted⟩ :=
    tr.halt junk ω 93
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans ?_, bNext.trans ?_, bCoin.trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha]; rfl
  · rw [ha]; rfl
  · simpa [Mem.setReg, Function.update] using bRepeat
  · simpa [Mem.setReg, Function.update] using bCollector
  · simpa [Mem.setReg, Function.update] using bSlide
  · simpa [Mem.setReg, Function.update] using bMask
  · intro j hj hOutside
    simpa [Mem.setReg, Function.update, show j ≠ 47 by omega, show j ≠ 48 by omega,
      show j ≠ 49 by omega, show j ≠ 50 by omega] using bKeep j hj

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem clearDroppedSignificance_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (mask p : ℕ) (hp : p < 2 ^ w) (hMask : m.regs 56 = .word (BitVec.ofNat w mask))
    (hPos : m.regs 75 = .word (BitVec.ofNat w p)) :
    run junk clearDroppedSignificance ω ⟨0, m, .running⟩ 4 =
      ⟨3, (m.setReg 0 (.word (BitVec.ofNat w (2 ^ p)))).setReg 56
        (.word (BitVec.ofNat w (mask ^^^ 2 ^ p))), .halted⟩ := by
  have hShift : 1#w <<< (BitVec.ofNat w p).toNat = BitVec.ofNat w (2 ^ p) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 p hp
  simp [run, Function.iterate_succ_apply', step, clearDroppedSignificance, Mem.setReg, Function.update,
    BinOp.eval, hMask, hPos, hShift, ← BitVec.ofNat_xor, -BitVec.toNat_ofNat, -BitVec.ofNat_pow]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
/-- Remove an unused significant position from the runtime descriptor.
The raw position and projection factor are erased at the same index.
All count-dependent masks are rebuilt, including at zero columns. -/
theorem dropProjectionDescriptor_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (p col posWidth : ℕ) (hV : L.Valid w) (hComplete : L.Complete)
    (hp : L.positions[col]? = some p) (hStage : StagedProjectionHeader m L)
    (hPos : PositionRankReady m L.positions posWidth)
    (hColumn : m.regs 77 = .word (BitVec.ofNat w col))
    (hFlags : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hWidth : 0 < posWidth) (hFit : posWidth * L.positions.length ≤ w)
    (hDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth) (hRet : m.regs 93 ≠ .word 0) :
    let R := L.dropPosition p
    let out := run junk dropProjectionDescriptor ω ⟨0, m, .running⟩ 111
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      R.Valid w ∧ R.Complete ∧ StagedProjectionHeader out.mem R ∧
      PositionRankReady out.mem R.positions posWidth ∧
      out.mem.regs 92 = .word (BitVec.ofNat w R.positions.length) := by
  intro R out
  let W := BitVec.ofNat w
  let n := L.positions.length
  obtain ⟨hi, hAt⟩ := List.getElem?_eq_some_iff.mp hp
  have hn : 0 < n := (Nat.zero_le col).trans_lt hi
  have hMem : p ∈ L.positions := List.mem_iff_getElem?.mpr ⟨col, hp⟩
  obtain ⟨hFirst, hPositions, hFactors⟩ := L.dropPosition_fields hComplete hp
  have hLen : R.positions.length = n - 1 := by
    rw [hPositions, List.length_eraseIdx_of_lt hi]
  have hWithin : p < 2 * L.blockWidth * L.pairs := by
    have hh := (Nat.div_lt_iff_lt_mul hV.block_pos).mp (hV.support p hMem).1
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  have hpW : p < 2 ^ w := (hWithin.trans_le hV.input_fit).trans Nat.lt_two_pow_self
  have hPW : posWidth ≤ w := (by simpa using Nat.mul_le_mul_left posWidth (show 1 ≤ n from hn) :
    posWidth ≤ posWidth * n).trans hFit
  have hFW : 1 < L.flagsWidth := by
    have hb := hV.block_pos
    have hc := hV.packed_fit
    have hd := hV.offset_lt
    omega
  have hFWord : m.regs 45 = .word (W (pack L.flagsWidth (reorderFields L))) := by
    have h := L.reorderHead_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [ProjectionLayout.secondWords])] at h
    simpa only [Nat.add_zero, Option.some.inj h] using hStage.second 0 (by simp [ProjectionLayout.secondWords])
  have hFLength : (reorderFields L).length = n := by simp [reorderFields, n]
  have hFDigits : ∀ q ∈ reorderFields L, q < 2 ^ L.flagsWidth := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact reorderFactor_fit hV j
  let a := run junk (countAfterErase 72 73 92) ω ⟨0, m, .running⟩ 15
  obtain ⟨aH, aHeap, aNext, aCoin, aN, aKeep⟩ :=
    countAfterErase_correct junk ω m 72 73 92 posWidth n (by decide) (by decide)
      hWidth hn hPW hFit hPos.guardWord hPos.fieldWidth hPos.ret
  have a68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide) (by decide)).symm ▸ hPos.ret
  have a93 : a.mem.regs 93 ≠ .word 0 := (aKeep 93 (by decide) (by decide)).symm ▸ hRet
  let b := run junk (eraseSavedField 70 77 73 70 75) ω ⟨0, a.mem, .running⟩ 22
  obtain ⟨bH, bHeap, bNext, bCoin, bRaw, bGone, bKeep⟩ :=
    eraseSavedField_correct junk ω a.mem 70 77 73 70 75 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) L.positions posWidth col hi hWidth hFit hDigits
      ((aKeep 70 (by decide) (by decide)).trans hPos.positionsWord)
      ((aKeep 77 (by decide) (by decide)).trans hColumn)
      ((aKeep 73 (by decide) (by decide)).trans hPos.fieldWidth) a68
  have bFrame j (hj : 8 ≤ j) (h70 : j ≠ 70) (h75 : j ≠ 75) (h92 : j ≠ 92) :
      b.mem.regs j = m.regs j :=
    (bKeep j hj h70 h75).trans (aKeep j (by omega) h92)
  have b68 : b.mem.regs 68 ≠ .word 0 := (bFrame 68 (by decide) (by decide) (by decide) (by decide)).symm ▸ hPos.ret
  have b93 : b.mem.regs 93 ≠ .word 0 := (bFrame 93 (by decide) (by decide) (by decide) (by decide)).symm ▸ hRet
  let c := run junk (eraseSavedField 45 77 88 45 90) ω ⟨0, b.mem, .running⟩ 22
  obtain ⟨cH, cHeap, cNext, cCoin, cFactors, _, cKeep⟩ :=
    eraseSavedField_correct junk ω b.mem 45 77 88 45 90 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (reorderFields L) L.flagsWidth col (by rwa [hFLength])
      (Nat.zero_lt_of_lt hFW) (by rw [hFLength]; exact hV.width_fit) hFDigits
      ((bFrame 45 (by decide) (by decide) (by decide) (by decide)).trans hFWord)
      ((bFrame 77 (by decide) (by decide) (by decide) (by decide)).trans hColumn)
      ((bFrame 88 (by decide) (by decide) (by decide) (by decide)).trans hFlags) b68
  have cFrame j (hj : 8 ≤ j) (h45 : j ≠ 45) (h90 : j ≠ 90) (h70 : j ≠ 70) (h75 : j ≠ 75)
      (h92 : j ≠ 92) : c.mem.regs j = m.regs j :=
    (cKeep j hj h45 h90).trans (bFrame j hj h70 h75 h92)
  have cMask : c.mem.regs 56 = .word (W L.mask) :=
    (cFrame 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStage.mask
  have cGone : c.mem.regs 75 = .word (W p) := by
    rw [cKeep 75 (by decide) (by decide) (by decide), bGone, hAt]
  have c93 : c.mem.regs 93 ≠ .word 0 := (cKeep 93 (by decide) (by decide) (by decide)).symm ▸ b93
  let d := run junk clearDroppedSignificance ω ⟨0, c.mem, .running⟩ 4
  have hd : d = ⟨3, (c.mem.setReg 0 (.word (W (2 ^ p)))).setReg 56 (.word (W (L.mask ^^^ 2 ^ p))), .halted⟩ :=
    clearDroppedSignificance_state junk ω c.mem L.mask p hpW cMask cGone
  have dKeep j (hj : 8 ≤ j) (h56 : j ≠ 56) : d.mem.regs j = c.mem.regs j := by
    rw [hd]
    simp [Mem.setReg, Function.update, show j ≠ 0 by omega, h56]
  have d68 : d.mem.regs 68 ≠ .word 0 := by
    rw [dKeep 68 (by decide) (by decide), cKeep 68 (by decide) (by decide) (by decide)]
    exact b68
  have d93 : d.mem.regs 93 ≠ .word 0 := (dKeep 93 (by decide) (by decide)).symm ▸ c93
  have dN : d.mem.regs 92 = .word (W R.positions.length) := by
    rw [dKeep 92 (by decide) (by decide), cKeep 92 (by decide) (by decide) (by decide),
      bKeep 92 (by decide) (by decide) (by decide), hLen]
    exact aN
  have dWidth : d.mem.regs 73 = .word (W posWidth) := by
    rw [dKeep 73 (by decide) (by decide),
      cFrame 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hPos.fieldWidth
  let e := run junk (refreshSavedFieldMasks 73 92 71 72) ω ⟨0, d.mem, .running⟩ 17
  obtain ⟨eH, eHeap, eNext, eCoin, eRep, eGuard, eKeep⟩ :=
    refreshSavedFieldMasks_correct junk ω d.mem 73 92 71 72 posWidth R.positions.length
      (by decide) (by decide) (by decide) (by decide) (by decide) hWidth hPW
      (by rw [hLen]; exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hFit) dWidth dN d68
  have e93 : e.mem.regs 93 ≠ .word 0 := (eKeep 93 (by decide) (by decide) (by decide)).symm ▸ d93
  have eN : e.mem.regs 92 = .word (W R.positions.length) := (eKeep 92 (by decide) (by decide) (by decide)).trans dN
  let f := run junk refreshRemovedProjection ω ⟨0, e.mem, .running⟩ 30
  obtain ⟨fH, fHeap, fNext, fCoin, fRep, fCol, fSlide, fMask, fKeep⟩ :=
    refreshRemovedProjection_correct junk ω e.mem L.flagsWidth R.positions.length hFW hV.flags_fit
      (by rw [hLen]; exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hV.width_fit)
      (by rw [eKeep 88 (by decide) (by decide) (by decide), dKeep 88 (by decide) (by decide),
        cFrame 88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hFlags) eN e93
  have tr : FragmentSequenceTrace junk ω 93 dropProjectionDescriptorStages 110 m f.mem :=
    .consChecked (by decide) (by decide) hRet aH
      (.consChecked (by decide) (by decide) a93 bH
        (.consChecked (by decide) (by decide) b93 cH
          (.consChecked (by decide) (by decide) c93 (congrArg Config.status hd)
            (.consChecked (by decide) (by decide) d93 eH
              (.consChecked (by decide) (by decide) e93 fH (.nil _))))))
  have hOut : out = ⟨(linkSequence 93 0 dropProjectionDescriptorStages).length, f.mem, .halted⟩ :=
    tr.halt junk ω 93
  have dMem : d.mem.heap = c.mem.heap ∧ d.mem.next = c.mem.next ∧ d.mem.coin = c.mem.coin := by
    rw [hd]; exact ⟨rfl, rfl, rfl⟩
  rw [hOut]
  refine ⟨rfl, fHeap.trans (eHeap.trans (dMem.1.trans (cHeap.trans (bHeap.trans aHeap)))),
    fNext.trans (eNext.trans (dMem.2.1.trans (cNext.trans (bNext.trans aNext)))),
    fCoin.trans (eCoin.trans (dMem.2.2.trans (cCoin.trans (bCoin.trans aCoin)))),
    L.dropPosition_valid hV hComplete hMem, L.dropPosition_complete hComplete hMem, ?_, ?_,
    (fKeep 92 (by decide) (by decide)).trans eN⟩
  · constructor
    · rw [hFirst]
      intro j hj
      have h5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [fKeep _ (by omega) (by omega), eKeep _ (by omega) (by omega) (by omega),
        dKeep _ (by omega) (by omega),
        cFrame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hStage.first j hj
    · intro j hj
      have h6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      interval_cases j
      · rw [fKeep 45 (by decide) (by decide), eKeep 45 (by decide) (by decide) (by decide),
          dKeep 45 (by decide) (by decide)]
        have hHead := R.reorderHead_eq
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at hHead
        rw [Option.some.inj hHead, hFactors]
        exact cFactors
      · rw [fKeep 46 (by decide) (by decide), eKeep 46 (by decide) (by decide) (by decide),
          dKeep 46 (by decide) (by decide), cFrame 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hStage.second 1 (by simp [ProjectionLayout.secondWords])
      · exact fRep
      · exact fCol
      · exact fSlide
      · exact fMask
    · rw [fKeep 56 (by decide) (by decide), eKeep 56 (by decide) (by decide) (by decide), hd]
      simp [Mem.setReg, Function.update, W, R, ProjectionLayout.dropPosition]
  · constructor
    · rw [fKeep 70 (by decide) (by decide), eKeep 70 (by decide) (by decide) (by decide),
        dKeep 70 (by decide) (by decide), cKeep 70 (by decide) (by decide) (by decide), hPositions]
      exact bRaw
    · rw [fKeep 71 (by decide) (by decide)]; exact eRep
    · rw [fKeep 72 (by decide) (by decide)]; exact eGuard
    · rw [fKeep 73 (by decide) (by decide), eKeep 73 (by decide) (by decide) (by decide)]; exact dWidth
    · rw [fKeep 68 (by decide) (by decide), eKeep 68 (by decide) (by decide) (by decide)]; exact d68

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def dropDescriptorWrites : List ℕ :=
  List.range 12 ++ [45, 47, 48, 49, 50, 56, 70, 71, 72, 75, 90, 92]

attribute [local irreducible] run

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem commitPrunedDeletion_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (rows slots : List ℕ)
    (addr keyAddr r s posWidth cap mask p col : ℕ) (hw : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hColAt : L.positions[col]? = some p) (hWidth : L.positions.length < r)
    (hrw : r ≤ w) (hFit : r * rows.length ≤ w) (hCover : Covers rows.toFinset L.positions)
    (hUnused : ¬ ∃ key ∈ rows.toFinset, Cares rows.toFinset key p)
    (hSize : 25 ≤ head.size) (hHeap : m.heap addr = some head) (hOwn : head.callerOwned = false)
    (hSep : keyAddr ≠ addr)
    (hKey : SlottedKeyBlock m keyAddr slots rows) (hCap : ∃ B, m.heap keyAddr = some B ∧ cap ≤ B.size)
    (hFree : SlotAvailability cap mask slots) (hPointer : m.regs 85 = .ptr addr)
    (hStage : SlottedHeaderStaging m L rows slots keyAddr r s)
    (hMask : m.regs 69 = .word (BitVec.ofNat w mask)) (hPos : PositionRankReady m L.positions posWidth)
    (hIndex : m.regs 77 = .word (BitVec.ofNat w col)) (hFlags : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hPW : 0 < posWidth) (hPF : posWidth * L.positions.length ≤ w)
    (hDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth)
    (h32 : m.regs 32 ≠ .word 0) (h83 : m.regs 83 ≠ .word 0) (h93 : m.regs 93 ≠ .word 0) :
    let R := L.dropPosition p
    let out := run junk commitPrunedDeletion ω ⟨0, m, .running⟩ 230
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
      ∃ B, InsertionHeapNode out.mem addr keyAddr R rows slots r s posWidth cap mask B ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
  intro R out
  have hCol := (List.getElem?_eq_some_iff.mp hColAt).1
  have hMem : p ∈ L.positions := List.mem_iff_getElem?.mpr ⟨col, hColAt⟩
  let a := run junk closeSavedRows ω ⟨0, m, .running⟩ 43
  obtain ⟨aH, aHeap, aNext, aCoin, aRows, aKeep⟩ :=
    closeSavedRows_correct junk ω m rows L.positions r col hCol hWidth hrw hFit hStage.rows hIndex hPos.ret h83
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide) (by decide)).symm ▸ h83
  have a93 : a.mem.regs 93 ≠ .word 0 := (aKeep 93 (by decide) (by decide) (by decide)).symm ▸ h93
  have aProjection : StagedProjectionHeader a.mem L := by
    constructor
    · intro j hj
      have h5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [aKeep _ (by omega) (by omega) (by omega)]
      exact hStage.first j hj
    · intro j hj
      have h6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [aKeep _ (by omega) (by omega) (by omega)]
      exact hStage.second j hj
    · exact (aKeep 56 (by decide) (by decide) (by decide)).trans hStage.mask
  have aPos : PositionRankReady a.mem L.positions posWidth :=
    ⟨(aKeep 70 (by decide) (by decide) (by decide)).trans hPos.positionsWord,
      (aKeep 71 (by decide) (by decide) (by decide)).trans hPos.repeatWord,
      (aKeep 72 (by decide) (by decide) (by decide)).trans hPos.guardWord,
      (aKeep 73 (by decide) (by decide) (by decide)).trans hPos.fieldWidth,
      (aKeep 68 (by decide) (by decide) (by decide)).symm ▸ hPos.ret⟩
  let b := run junk dropProjectionDescriptor ω ⟨0, a.mem, .running⟩ 111
  obtain ⟨bH, bHeap, bNext, bCoin, bV, bComplete, bProjection, bPos, _⟩ :=
    dropProjectionDescriptor_correct junk ω a.mem L p col posWidth hV hComplete hColAt aProjection aPos
      ((aKeep 77 (by decide) (by decide) (by decide)).trans hIndex)
      ((aKeep 88 (by decide) (by decide) (by decide)).trans hFlags) hPW hPF hDigits a93
  have bKeep j (hj : j ∉ dropDescriptorWrites) : b.mem.regs j = a.mem.regs j :=
    run_preserves_outside junk ω
      (show writesAmong dropProjectionDescriptor dropDescriptorWrites = true by decide) ⟨0, a.mem, .running⟩ 111 j hj
  have bFrame j (hj : 7 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52) (hChanged : j ∉ dropDescriptorWrites) :
      b.mem.regs j = m.regs j := (bKeep j hChanged).trans (aKeep j hj h51 h52)
  have b83 : b.mem.regs 83 ≠ .word 0 := (bKeep 83 (by decide)).symm ▸ a83
  have b32 : b.mem.regs 32 ≠ .word 0 := (bFrame 32 (by decide) (by decide) (by decide) (by decide)).symm ▸ h32
  obtain ⟨_, hPositions, _⟩ := L.dropPosition_fields hComplete hColAt
  have bRows : WordBundle b.mem 51 (fixedMatchWords rows R.positions r) := by
    rw [hPositions]
    intro j hj
    have h5 : j < 5 := by simpa [fixedMatchWords] using hj
    rw [bKeep (51 + j) (by simp [dropDescriptorWrites]; omega)]
    exact aRows j hj
  have bStage : SlottedHeaderStaging b.mem R rows slots keyAddr r s :=
    ⟨bProjection.first, bProjection.second, bRows, bProjection.mask,
      (bFrame 57 (by decide) (by decide) (by decide) (by decide)).trans hStage.keysPtr,
      (bFrame 58 (by decide) (by decide) (by decide) (by decide)).trans hStage.slotWord,
      (bFrame 59 (by decide) (by decide) (by decide) (by decide)).trans hStage.slotWidth⟩
  have bMem : b.mem.heap = m.heap := bHeap.trans aHeap
  have bCap : ∃ C, b.mem.heap keyAddr = some C ∧ cap ≤ C.size := by rw [bMem]; exact hCap
  let c := run junk commitErasedNode ω ⟨0, b.mem, .running⟩ 75
  obtain ⟨cH, cNext, cCoin, cSpace, cSizes, cOther, C, cNode, cSize, cTail⟩ :=
    commitErasedNode_correct junk ω b.mem R head rows slots addr keyAddr r s posWidth cap mask hw hSize
      ((congrFun bMem addr).trans hHeap) hOwn hSep (hKey.copy bMem) bCap hFree
      ((bFrame 85 (by decide) (by decide) (by decide) (by decide)).trans hPointer) bStage
      ((bFrame 69 (by decide) (by decide) (by decide) (by decide)).trans hMask) bPos b32 b83
  have tr : FragmentSequenceTrace junk ω 83 commitPrunedDeletionStages 229 m c.mem :=
    .consChecked (by decide) (by decide) h83 aH
      (.consChecked (by decide) (by decide) a83 bH (.consChecked (by decide) (by decide) b83 cH (.nil _)))
  have hOut : out = ⟨(linkSequence 83 0 commitPrunedDeletionStages).length, c.mem, .halted⟩ :=
    tr.halt junk ω 83
  have bSpace : b.mem.space = m.space := by
    unfold Mem.space
    rw [bNext, aNext, bMem]
  have hUnchangedCovers : Covers rows.toFinset R.positions := by
    intro key hKeyMem q hCare
    have hn : q ≠ p := fun he => hUnused ⟨key, hKeyMem, he ▸ hCare⟩
    exact (List.mem_erase_of_ne hn).mpr (hCover key hKeyMem q hCare)
  rw [hOut]
  exact ⟨rfl, cNext.trans (bNext.trans aNext), cCoin.trans (bCoin.trans aCoin), cSpace.trans bSpace,
    cSizes.trans (blockSizes_congr bMem), (fun j hj => (cOther j hj).trans (congrFun bMem j)),
    bV, bComplete, hUnchangedCovers, C, cNode, cSize, cTail⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6400000 in
open Classical in
theorem finishNonemptyDeletion_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys : Finset ℕ) (rows slots : List ℕ)
    (addr keyAddr query r s posWidth cap mask : ℕ)
    (hw : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hQuery : query ∈ keys) (hSet : rows.toFinset = keys.erase query) (hNonempty : rows ≠ [])
    (hCover : Covers keys L.positions) (hWidth : L.positions.length < r)
    (hrw : r ≤ w) (hFit : r * rows.length ≤ w)
    (hReady : PreparedDeletion m L keys rows slots addr keyAddr query r s posWidth cap mask)
    (hHeadSize : 25 ≤ head.size) (hHead : m.heap addr = some head) (hOwn : head.callerOwned = false)
    (hSep : keyAddr ≠ addr) (hCapacity : ∃ B, m.heap keyAddr = some B ∧ cap ≤ B.size)
    (hPointer : m.regs 85 = .ptr addr)
    (hFlags : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hPosWidth : 0 < posWidth) (hPosFit : posWidth * L.positions.length ≤ w)
    (hPosDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth)
    (h83 : m.regs 83 ≠ .word 0) (h93 : m.regs 93 ≠ .word 0) :
    let out := run junk finishNonemptyDeletion ω ⟨0, m, .running⟩ 287
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ first, Matches (keys.erase query) query first ∧
        let p := branchBit query first
        let R := if ∃ key ∈ rows.toFinset, Cares rows.toFinset key p then L else L.dropPosition p
        R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
        ∃ B, InsertionHeapNode out.mem addr keyAddr R rows slots r s posWidth cap mask B ∧
          B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
  classical
  intro out
  have hKeys : (keys.erase query).Nonempty := by
    rw [← hSet]
    cases rows with
    | nil => contradiction
    | cons k ks => exact ⟨k, by simp⟩
  obtain ⟨first, hMatch⟩ := exists_match _ hKeys query
  let p := branchBit query first
  let col := (L.positions.filter fun q => decide (q < p)).length
  let R := if ∃ key ∈ rows.toFinset, Cares rows.toFinset key p then L else L.dropPosition p
  have hRowMem k (hk : k ∈ rows) : k ∈ keys.erase query := hSet ▸ List.mem_toFinset.mpr hk
  have hSurvivorCover : Covers rows.toFinset L.positions := by
    intro k hk q hc
    rw [hSet] at hk hc
    obtain ⟨other, hOther, hNe, hBit⟩ := hc
    exact hCover k (Finset.mem_of_mem_erase hk) q ⟨other, Finset.mem_of_mem_erase hOther, hNe, hBit⟩
  let a := run junk patchSavedDeletionRows ω ⟨0, m, .running⟩ 46
  obtain ⟨aH, aHeap, aNext, aCoin, aBranch, aCare, aCol, aKeep⟩ :=
    patchSavedDeletionRows_correct junk ω m keys L rows query first r hQuery hMatch hComplete
      hCover hRowMem hWidth hrw hFit hReady.patch h83
  have hAt : L.positions[col]? = some p := (deletion_pivot_projected hQuery hMatch hComplete hCover).1
  have a83 : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide) (by decide) (by decide)).symm ▸ h83
  have aRows : WordBundle a.mem 51 (fixedMatchWords rows L.positions r) := by
    intro i hi
    have h5 : i < 5 := by simpa [fixedMatchWords] using hi
    interval_cases i
    · simpa [fixedMatchWords, hSet] using aBranch
    · simpa [fixedMatchWords, hSet] using aCare
    · rw [show 51 + 2 = 53 by decide, aKeep 53 (by decide) (by decide) (by decide) (by decide)]
      simpa [fixedMatchWords] using hReady.patch.repeatWord
    · rw [show 51 + 3 = 54 by decide, aKeep 54 (by decide) (by decide) (by decide) (by decide)]
      simpa [fixedMatchWords] using hReady.patch.guardWord
    · rw [show 51 + 4 = 55 by decide, aKeep 55 (by decide) (by decide) (by decide) (by decide)]
      simpa [fixedMatchWords] using hReady.patch.width
  let b := run junk readSavedColumnUse ω ⟨0, a.mem, .running⟩ 10
  obtain ⟨bH, bHeap, bNext, bCoin, bUse, bKeep⟩ :=
    readSavedColumnUse_correct junk ω a.mem rows L.positions r col p hAt hWidth hrw hFit aRows aCol a83
  have bBack j (hj : 13 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52) (h77 : j ≠ 77) : b.mem.regs j = m.regs j :=
    (bKeep j (by omega)).trans (aKeep j hj h51 h52 h77)
  have bStage : SlottedHeaderStaging b.mem L rows slots keyAddr r s := by
    constructor
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [bBack (40 + i) (by omega) (by omega) (by omega) (by omega)]
      exact hReady.projection.first i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [bBack (45 + i) (by omega) (by omega) (by omega) (by omega)]
      exact hReady.projection.second i hi
    · intro i hi
      rw [bKeep (51 + i) (by omega)]
      exact aRows i hi
    · exact (bBack 56 (by decide) (by decide) (by decide) (by decide)).trans hReady.projection.mask
    · exact (bBack 57 (by decide) (by decide) (by decide) (by decide)).trans hReady.keysPtr
    · exact (bBack 58 (by decide) (by decide) (by decide) (by decide)).trans hReady.slotsWord
    · exact (bBack 59 (by decide) (by decide) (by decide) (by decide)).trans hReady.slotWidth
  have bPos : PositionRankReady b.mem L.positions posWidth :=
    ⟨(bBack 70 (by decide) (by decide) (by decide) (by decide)).trans hReady.positions.positionsWord,
      (bBack 71 (by decide) (by decide) (by decide) (by decide)).trans hReady.positions.repeatWord,
      (bBack 72 (by decide) (by decide) (by decide) (by decide)).trans hReady.positions.guardWord,
      (bBack 73 (by decide) (by decide) (by decide) (by decide)).trans hReady.positions.fieldWidth,
      (bBack 68 (by decide) (by decide) (by decide) (by decide)).symm ▸ hReady.positions.ret⟩
  have bPtr : b.mem.regs 85 = .ptr addr :=
    (bBack 85 (by decide) (by decide) (by decide) (by decide)).trans hPointer
  have bMask : b.mem.regs 69 = .word (BitVec.ofNat w mask) :=
    (bBack 69 (by decide) (by decide) (by decide) (by decide)).trans hReady.bitmap
  have b32 : b.mem.regs 32 ≠ .word 0 := (bBack 32 (by decide) (by decide) (by decide) (by decide)).symm ▸ hReady.rowReturn
  have b83 : b.mem.regs 83 ≠ .word 0 := (bKeep 83 (by decide)).symm ▸ a83
  have b93 : b.mem.regs 93 ≠ .word 0 := (bBack 93 (by decide) (by decide) (by decide) (by decide)).symm ▸ h93
  have bMem : b.mem.heap = m.heap := bHeap.trans aHeap
  have bHead : b.mem.heap addr = some head := (congrFun bMem addr).trans hHead
  have bCap : ∃ B, b.mem.heap keyAddr = some B ∧ cap ≤ B.size := by rw [bMem]; exact hCapacity
  have bSpace : b.mem.space = m.space := by unfold Mem.space; rw [bNext, aNext, bMem]
  let selected := if b.mem.regs 0 = .word 0 then commitPrunedDeletion else commitErasedNode
  let final := run junk selected ω ⟨0, b.mem, .running⟩ 230
  have finalSpec : final.status = .halted ∧ final.mem.next = m.next ∧ final.mem.coin = m.coin ∧
      final.mem.space = m.space ∧ blockSizes final.mem = blockSizes m ∧
      (∀ j, j ≠ addr → final.mem.heap j = m.heap j) ∧
      R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
      ∃ B, InsertionHeapNode final.mem addr keyAddr R rows slots r s posWidth cap mask B ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
    by_cases hc : ∃ key ∈ rows.toFinset, Cares rows.toFinset key p
    · have hFlag : b.mem.regs 0 ≠ .word 0 := fun h => (bUse.mp h) hc
      have old := commitErasedNode_correct junk ω b.mem L head rows slots addr keyAddr r s posWidth cap mask hw
        hHeadSize bHead hOwn hSep (hReady.keysBlock.copy bMem) bCap hReady.availability bPtr bStage bMask bPos b32 b83
      dsimp only at old
      have hRun : final = run junk commitErasedNode ω ⟨0, b.mem, .running⟩ 75 := by
        dsimp only [final, selected]
        rw [if_neg hFlag, show 230 = 75 + 155 by decide, run_add_steps,
          run_stable _ _ _ _ (by rw [old.1]; decide)]
      obtain ⟨hH, hN, hC, hS, hSizes, hOther, B, hNode, hSize, hTail⟩ := old
      rw [hRun, show R = L from if_pos hc]
      exact ⟨hH, hN.trans (bNext.trans aNext), hC.trans (bCoin.trans aCoin), hS.trans bSpace,
        hSizes.trans (blockSizes_congr bMem), (fun j hj => (hOther j hj).trans (congrFun bMem j)),
        hV, hComplete, hSurvivorCover, B, hNode, hSize, hTail⟩
    · have hFlag : b.mem.regs 0 = .word 0 := bUse.mpr hc
      dsimp only [final, selected]
      rw [if_pos hFlag, show R = L.dropPosition p from if_neg hc]
      obtain ⟨hH, hN, hC, hS, hSizes, hOther, hValid, hFull, hRetained, B, hNode, hSize, hTail⟩ :=
        commitPrunedDeletion_correct junk ω b.mem L head rows slots addr keyAddr r s posWidth cap mask p col
          hw hV hComplete hAt hWidth hrw hFit hSurvivorCover hc hHeadSize bHead hOwn hSep
          (hReady.keysBlock.copy bMem) bCap hReady.availability bPtr bStage bMask bPos
          ((bKeep 77 (by decide)).trans aCol) ((bBack 88 (by decide) (by decide) (by decide) (by decide)).trans hFlags)
          hPosWidth hPosFit hPosDigits b32 b83 b93
      exact ⟨hH, hN.trans (bNext.trans aNext), hC.trans (bCoin.trans aCoin), hS.trans bSpace,
        hSizes.trans (blockSizes_congr bMem), (fun j hj => (hOther j hj).trans (congrFun bMem j)),
        hValid, hFull, hRetained, B, hNode, hSize, hTail⟩
  have tr : FragmentSequenceTrace junk ω 83 nonemptyDeletionRepairStages 56 m b.mem :=
    .consChecked (by decide) (by decide) h83 aH (.consChecked (by decide) (by decide) a83 bH (.nil _))
  have hOut : out = offsetConfig ((linkSequence 83 0 nonemptyDeletionRepairStages).length + 1 +
      (if b.mem.regs 0 = .word 0 then 0 else commitPrunedDeletion.length)) final := by
    change run junk finishNonemptyDeletion ω ⟨0, m, .running⟩ (56 + (1 + 230)) = _
    simpa only [finishNonemptyDeletion, List.length_nil, List.nil_append, List.append_nil, final, selected] using
      tr.dispatchHalt junk ω 83 0 [] commitPrunedDeletion commitErasedNode [] 230
        (checkLinkedFragment_sound (show checkLinkedFragment commitPrunedDeletion 83 = true by decide)).1
        (checkLinkedFragment_sound (show checkLinkedFragment commitErasedNode 83 = true by decide)).1
        (by decide) (by decide) finalSpec.1
  rw [hOut]
  refine ⟨finalSpec.1, finalSpec.2.1, finalSpec.2.2.1, finalSpec.2.2.2.1,
    finalSpec.2.2.2.2.1, finalSpec.2.2.2.2.2.1, first, hMatch, finalSpec.2.2.2.2.2.2⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

theorem mem_liveColumns {keys : Finset ℕ} {bit : ℕ} :
    bit ∈ liveColumns keys ↔ ∃ key ∈ keys, Cares keys key bit := by
  classical
  unfold liveColumns
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Cares]
  constructor
  · rintro ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩
    exact ⟨k, hk, other, hOther, hne, hbit⟩
  · rintro ⟨k, hk, other, hOther, hne, hbit⟩
    exact ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩

/-- There is at most one newly used bit when adding a fresh key. -/
theorem liveColumns_insert_subset {keys : Finset ℕ} {query first : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) :
    liveColumns (insert query keys) ⊆ insert (branchBit query first) (liveColumns keys) := by
  classical
  intro bit hb
  obtain ⟨key, hk, hCare⟩ := mem_liveColumns.mp hb
  rw [Finset.mem_insert]
  rcases Finset.mem_insert.mp hk with rfl | hk
  · rcases (cares_insert_new hmatch hfresh).mp hCare with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_liveColumns.mpr ⟨first, hmatch.1, h⟩)
  · rcases (cares_insert_existing hmatch hfresh hk).mp hCare with h | ⟨h, _⟩
    · exact Or.inr (mem_liveColumns.mpr ⟨key, hk, h⟩)
    · exact Or.inl h

/-- At most one fewer live columns than keys are needed. This supplies
the significant-mask capacity bound for a node without unused columns. -/
theorem liveColumns_card_le (keys : Finset ℕ) : (liveColumns keys).card ≤ keys.card - 1 := by
  classical
  induction keys using Finset.induction_on with
  | empty => simp [liveColumns]
  | @insert query keys hfresh ih =>
    by_cases hkeys : keys.Nonempty
    · obtain ⟨first, hmatch⟩ := exists_match keys hkeys query
      have hNew := Finset.card_le_card (liveColumns_insert_subset hmatch hfresh)
      have hBound := (Finset.card_insert_le (a := branchBit query first) (s := liveColumns keys))
      have hPos : 0 < keys.card := Finset.card_pos.mpr hkeys
      rw [Finset.card_insert_of_notMem hfresh]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hkeys]
      simp [liveColumns]

/-- Deleting a key only changes the live set if its parent column has
no surviving care bit. -/
theorem liveColumns_erase {keys : Finset ℕ} {query first : ℕ}
    (hquery : query ∈ keys) (hmatch : Matches (keys.erase query) query first) :
    let p := branchBit query first
    liveColumns (keys.erase query) =
      if p ∈ liveColumns (keys.erase query) then liveColumns keys else (liveColumns keys).erase p := by
  classical
  intro p
  have hOld : p ∈ liveColumns keys :=
    mem_liveColumns.mpr ⟨query, hquery, (deletion_pivot_lowest hquery hmatch).1⟩
  ext j
  by_cases h : p ∈ liveColumns (keys.erase query)
  · rw [if_pos h]
    by_cases he : j = p
    · subst j
      simp [h, hOld]
    · simpa only [mem_liveColumns] using live_column_erase_iff hquery hmatch he
  · rw [if_neg h, Finset.mem_erase]
    by_cases he : j = p
    · subst j
      simp [h]
    · rw [and_iff_right he]
      simpa only [mem_liveColumns] using live_column_erase_iff hquery hmatch he

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Complete layouts and exact masks recover the coverage invariant
for the packed row representation. -/
theorem ExactColumnMask.covers {L : ProjectionLayout} {keys : Finset ℕ}
    (hMask : ExactColumnMask L keys) (hComplete : L.Complete) : Covers keys L.positions := by
  intro key hk bit hCare
  apply (hComplete.bits bit).mpr
  apply mem_bitSupport.mp
  rw [show bitSupport L.mask = liveColumns keys from hMask]
  exact mem_liveColumns.mpr ⟨key, hk, hCare⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

open Classical in
/-- The keep-or-drop decision made from survivor care bits establishes
the exact live-mask invariant for the next update. -/
theorem ExactColumnMask.delete_conditional {L : ProjectionLayout} {keys : Finset ℕ} {query first : ℕ}
    (h : ExactColumnMask L keys) (hq : query ∈ keys) (hm : Matches (keys.erase query) query first) :
    let p := branchBit query first
    let R := if p ∈ liveColumns (keys.erase query) then L else L.dropPosition p
    ExactColumnMask R (keys.erase query) := by
  intro p R
  have hOld : p ∈ liveColumns keys := mem_liveColumns.mpr ⟨query, hq, (deletion_pivot_lowest hq hm).1⟩
  have hp : L.mask.testBit p = true := mem_bitSupport.mp (h.symm ▸ hOld)
  have hErase : liveColumns (keys.erase query) =
      if p ∈ liveColumns (keys.erase query) then liveColumns keys else (liveColumns keys).erase p :=
    liveColumns_erase hq hm
  unfold ExactColumnMask at h ⊢
  dsimp only [R]
  by_cases hc : p ∈ liveColumns (keys.erase query)
  · rw [if_pos hc, h, hErase, if_pos hc]
  · rw [if_neg hc, L.dropPosition_support hp, h, hErase, if_neg hc]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem deleteLoadedFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ) (addr keyAddr query r s posWidth cap mask : ℕ)
    (hw : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hNode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hReady : SlottedLookupReady m L keys slots keyAddr r s query)
    (hPtr : m.regs 8 = .ptr addr) (hSaved : m.regs 85 = .ptr addr) (hSep : keyAddr ≠ addr)
    (hQuery : query ∈ keys) (hQueryFit : query < 2 ^ w) (hSorted : keys.Pairwise (· < ·))
    (hCover : Covers keys.toFinset L.positions) (hWidth : L.positions.length < r) (hrw : r ≤ w)
    (hFit : r * keys.length ≤ w) (hs : 0 < s) (hSlotFit : s * slots.length ≤ w)
    (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hMask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hPos : PositionRankReady (m.setReg 68 (.word 1)) L.positions posWidth)
    (hFlags : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)) (hPosWidth : 0 < posWidth)
    (hPosFit : posWidth * L.positions.length ≤ w) (hPosDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth)
    (h83 : m.regs 83 ≠ .word 0) (h93 : m.regs 93 ≠ .word 0) :
    let out := run junk deleteLoadedFusionNode ω ⟨0, m, .running⟩ 499
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ (i : ℕ) (hi : i < keys.length), keys[i] = query ∧ ∃ R next B,
        let rows := keys.eraseIdx i
        R.Valid w ∧ R.Complete ∧ R.flagsWidth = L.flagsWidth ∧ Covers rows.toFinset R.positions ∧
        (ExactColumnMask L keys.toFinset → ExactColumnMask R rows.toFinset) ∧
        rows.Pairwise (· < ·) ∧ rows.toFinset = keys.toFinset.erase query ∧
        InsertionHeapNode out.mem addr keyAddr R rows (slots.eraseIdx i) r s posWidth cap next B ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
  classical
  intro out
  obtain ⟨a, aTr, aHeap, aNext, aCoin, aKeep, i, hi, he, next, aReady⟩ :=
    loadedDeletionPreparation_trace junk ω m L keys slots addr keyAddr query r s posWidth cap mask hV hReady hPtr
      hQuery hQueryFit hCover hWidth hrw hFit hs hSlotFit hCap hCapSlot hNode.free hMask hPos h83
  let rows := keys.eraseIdx i
  let newSlots := slots.eraseIdx i
  have aCount : a.regs 65 = .word (BitVec.ofNat w rows.length) := aReady.count
  have hRankRows : rows = keys.erase query := by
    have hNodup : keys.Nodup := hSorted.imp (fun h => h.ne)
    have ha := hNodup.erase_getElem i hi
    rw [he] at ha
    exact ha.symm
  have hSurvivorSet : rows.toFinset = keys.toFinset.erase query := by
    rw [hRankRows]
    ext k
    have hNodup : keys.Nodup := hSorted.imp (fun h => h.ne)
    simp only [List.mem_toFinset, hNodup.mem_erase_iff, Finset.mem_erase]
  have hSurvivorSort : rows.Pairwise (· < ·) := hSorted.sublist (List.eraseIdx_sublist keys i)
  have hFitRows : r * rows.length ≤ w := (Nat.mul_le_mul_left r (List.length_eraseIdx_le keys i)).trans hFit
  have hN : rows.length < 2 ^ w := by
    have hr : 1 ≤ r := by omega
    have hLe : rows.length ≤ r * rows.length := by simpa using Nat.mul_le_mul_right rows.length hr
    exact (hLe.trans hFitRows).trans_lt Nat.lt_two_pow_self
  have aHead : a.heap addr = some head := (congrFun aHeap addr).trans hNode.node.header
  have aCap : ∃ B, a.heap keyAddr = some B ∧ cap ≤ B.size := by rw [aHeap]; exact hNode.keyCapacity
  have aSpace : a.space = m.space := by unfold Mem.space; rw [aNext, aHeap]
  have aPtr : a.regs 85 = .ptr addr := (aKeep 85 (by decide) (by decide)).trans hSaved
  have a83 : a.regs 83 ≠ .word 0 := (aKeep 83 (by decide) (by decide)).symm ▸ h83
  have a93 : a.regs 93 ≠ .word 0 := (aKeep 93 (by decide) (by decide)).symm ▸ h93
  let chosen := if a.regs 65 = .word 0 then commitErasedNode else finishNonemptyDeletion
  let final := run junk chosen ω ⟨0, a, .running⟩ 287
  have finalSpec : final.status = .halted ∧ final.mem.next = m.next ∧ final.mem.coin = m.coin ∧
      final.mem.space = m.space ∧ blockSizes final.mem = blockSizes m ∧
      (∀ j, j ≠ addr → final.mem.heap j = m.heap j) ∧
      ∃ R B, R.Valid w ∧ R.Complete ∧ R.flagsWidth = L.flagsWidth ∧ Covers rows.toFinset R.positions ∧
        (ExactColumnMask L keys.toFinset → ExactColumnMask R rows.toFinset) ∧
        InsertionHeapNode final.mem addr keyAddr R rows newSlots r s posWidth cap next B ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) := by
    by_cases he : rows = []
    · have hE : keys.eraseIdx i = [] := he
      have hFlag : a.regs 65 = .word 0 := by rw [aCount, he]; rfl
      have aRows : WordBundle a 51 (fixedMatchWords rows L.positions r) := by
        intro j hj
        have h5 : j < 5 := by simpa [fixedMatchWords] using hj
        interval_cases j
        · simpa [fixedMatchWords, he, hE] using aReady.patch.branches
        · simpa [fixedMatchWords, he, hE] using aReady.patch.care
        · simpa [fixedMatchWords] using aReady.patch.repeatWord
        · simpa [fixedMatchWords] using aReady.patch.guardWord
        · simpa [fixedMatchWords] using aReady.patch.width
      have aStage : SlottedHeaderStaging a L rows newSlots keyAddr r s :=
        ⟨aReady.projection.first, aReady.projection.second, aRows, aReady.projection.mask, aReady.keysPtr,
          aReady.slotsWord, aReady.slotWidth⟩
      have hEmptyCover : Covers rows.toFinset L.positions := by simp [he, Covers]
      have hExactEmpty (hExact : ExactColumnMask L keys.toFinset) : ExactColumnMask L rows.toFinset := by
        have hSize : rows.length = keys.length - 1 := List.length_eraseIdx_of_lt hi
        rw [he] at hSize
        have hKeysSize : keys.length ≤ 1 := by
          simp at hSize
          omega
        have hCard : keys.toFinset.card ≤ keys.length := List.toFinset_card_le keys
        have hk : keys.toFinset.card ≤ 1 := hCard.trans hKeysSize
        have hCount := liveColumns_card_le keys.toFinset
        have hOld : liveColumns keys.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
        unfold ExactColumnMask at hExact ⊢
        rw [hExact, hOld, he]
        simp [liveColumns]
      have hDone := commitErasedNode_correct junk ω a L head rows newSlots addr keyAddr r s posWidth cap next
        hw hNode.aux.size aHead hNode.aux.owned hSep aReady.keysBlock aCap aReady.availability aPtr aStage
        aReady.bitmap aReady.positions aReady.rowReturn a83
      dsimp only at hDone
      have hRun : final = run junk commitErasedNode ω ⟨0, a, .running⟩ 75 := by
        dsimp only [final, chosen]
        rw [if_pos hFlag, show 287 = 75 + 212 by decide, run_add_steps,
          run_stable _ _ _ _ (by rw [hDone.1]; decide)]
      obtain ⟨hH, hN, hC, hS, hSizes, hOther, B, hNew, hSize, hData⟩ := hDone
      rw [hRun]
      exact ⟨hH, hN.trans aNext, hC.trans aCoin, hS.trans aSpace, hSizes.trans (blockSizes_congr aHeap),
        (fun j hj => (hOther j hj).trans (congrFun aHeap j)), L, B, hV, hComplete, rfl, hEmptyCover, hExactEmpty, hNew, hSize, hData⟩
    · have hFlag : a.regs 65 ≠ .word 0 := by
        intro h
        rw [aCount] at h
        apply he
        apply List.length_eq_zero_iff.mp
        have hv := congrArg BitVec.toNat (Val.word.inj h)
        change (BitVec.ofNat w rows.length).toNat = 0 at hv
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at hv
      dsimp only [final, chosen]
      rw [if_neg hFlag]
      obtain ⟨hH, hN, hC, hS, hSizes, hOther, first, hMatch, hValid, hFull, hNewCover, B, hNew, hSize, hData⟩ :=
        finishNonemptyDeletion_correct junk ω a L head keys.toFinset rows newSlots addr keyAddr query r s posWidth cap next
          hw hV hComplete (List.mem_toFinset.mpr hQuery) hSurvivorSet he hCover hWidth hrw hFitRows aReady
          hNode.aux.size aHead hNode.aux.owned hSep aCap aPtr ((aKeep 88 (by decide) (by decide)).trans hFlags)
          hPosWidth hPosFit hPosDigits a83 a93
      let p := branchBit query first
      let R := if ∃ key ∈ rows.toFinset, Cares rows.toFinset key p then L else L.dropPosition p
      have hSameWidth : R.flagsWidth = L.flagsWidth := by
        dsimp only [R]
        split <;> rfl
      have hExactNext (ho : ExactColumnMask L keys.toFinset) : ExactColumnMask R rows.toFinset := by
        have hq := ExactColumnMask.delete_conditional ho (List.mem_toFinset.mpr hQuery) hMatch
        dsimp only at hq
        rw [← hSurvivorSet] at hq
        simpa only [R, p, mem_liveColumns] using hq
      exact ⟨hH, hN.trans aNext, hC.trans aCoin, hS.trans aSpace, hSizes.trans (blockSizes_congr aHeap),
        (fun j hj => (hOther j hj).trans (congrFun aHeap j)), R, B, hValid, hFull, hSameWidth,
        hNewCover, hExactNext, hNew, hSize, hData⟩
  have hOut : out = offsetConfig ((linkSequence 83 0 loadedDeletionPreparationStages).length + 1 +
      (if a.regs 65 = .word 0 then 0 else commitErasedNode.length)) final := by
    change run junk deleteLoadedFusionNode ω ⟨0, m, .running⟩ (211 + (1 + 287)) = _
    simpa only [deleteLoadedFusionNode, List.length_nil, List.nil_append, List.append_nil, final, chosen] using
      aTr.dispatchHalt junk ω 83 65 [] commitErasedNode finishNonemptyDeletion [] 287
        (checkLinkedFragment_sound (show checkLinkedFragment commitErasedNode 83 = true by decide)).1
        (checkLinkedFragment_sound (show checkLinkedFragment finishNonemptyDeletion 83 = true by decide)).1
        (by decide) (by decide) finalSpec.1
  rw [hOut]
  obtain ⟨hH, hN, hC, hS, hSizes, hOther, R, B, hValid, hFull, hFlags, hCovers, hExact, hNew, hSize, hData⟩ := finalSpec
  exact ⟨hH, hN, hC, hS, hSizes, hOther, i, hi, he, R, next, B, hValid, hFull, hFlags, hCovers,
    hExact, hSurvivorSort, hSurvivorSet, hNew, hSize, hData⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
/-- From a heap pointer and a present key, delete the key and preserve
the query and update representation. Only the node header is written. -/
theorem deleteHeapFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hPresent : x ∈ keys) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions) (hWidth : L.positions.length < r) (hrw : r ≤ w)
    (hRowFit : r * keys.length ≤ w) (hSlotFit : s * slots.length ≤ w) (hsw : 0 < s)
    (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hPosWidth : 0 < posWidth)
    (hPosFit : posWidth * L.positions.length ≤ w) (hPosDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth) :
    let out := run junk deleteHeapFusionNode ω ⟨0, m, .running⟩ 589
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧ ∃ R next B,
        let rows := keys.eraseIdx i
        R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
        (ExactColumnMask L keys.toFinset → ExactColumnMask R rows.toFinset) ∧
        rows.Pairwise (· < ·) ∧ rows.toFinset = keys.toFinset.erase x ∧
        InsertionHeapNode out.mem addr keyAddr R rows (slots.eraseIdx i) r s posWidth cap next B ∧
        ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
  intro out
  let init := ((m.setReg 85 (m.regs 8)).setReg 84 (.word 1)).setReg 93 (.word 1)
  let start := init.setReg 32 (.word 1)
  have initKeep : init.regs 8 = .ptr addr := by simpa [init, Mem.setReg, Function.update] using hptr
  have initQuery : init.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [init, Mem.setReg, Function.update] using hinput
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    have hw : 0 < w := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  have startRet : start.regs 84 ≠ .word 0 := by
    simpa only [start, init, Mem.setReg, Function.update_of_ne (by decide : (84 : ℕ) ≠ 32),
      Function.update_of_ne (by decide : (84 : ℕ) ≠ 93),
      Function.update_self] using hOne
  obtain ⟨a, atr, aQuery, _, aHeap, aNext, aCoin, aKeep⟩ := loadSlottedNode_trace junk ω init L keys slots
    addr keyAddr r s x head hword (hnode.node.copy rfl) initKeep initQuery
  have atr84 : FragmentSequenceTrace junk ω 84 loadSlottedNodeStages 62 start a := by
    apply atr.retarget _ startRet
    intro code hc
    have each : loadSlottedNodeStages.all (fun code => writesBelow code 84) = true := by decide
    exact writesBelow_private (List.all_eq_true.mp each code hc) (by decide)
  have aPtr : a.regs 8 = .ptr addr := (aKeep _ (Or.inl rfl)).trans initKeep
  have aRet : a.regs 84 ≠ .word 0 := by rw [aKeep _ (Or.inr (by decide))]; exact hOne
  have aSave : a.regs 85 = .ptr addr := by
    rw [aKeep _ (Or.inr (by decide))]
    simpa [init, Mem.setReg, Function.update] using hptr
  let b := run junk loadInsertionHeader ω ⟨0, a, .running⟩ 12
  obtain ⟨bH, bHeap, bNext, bCoin, bMask, bPos, b83, bKeep⟩ :=
    loadInsertionHeader_correct junk ω a head L.positions addr posWidth mask hword
      ((congrFun aHeap addr).trans hnode.node.header) aPtr hnode.aux
  have bPtr : b.mem.regs 8 = .ptr addr := (bKeep _ (Or.inl rfl)).trans aPtr
  have bQuery := aQuery.copyRange bHeap (fun i hl hh => bKeep i (Or.inr (Or.inl ⟨hl, hh⟩)))
  have bMem : b.mem.heap = m.heap := bHeap.trans aHeap
  have bRet : b.mem.regs 84 ≠ .word 0 := by rw [bKeep _ (Or.inr (Or.inr (by decide)))]; exact aRet
  have bSave : b.mem.regs 85 = .ptr addr := (bKeep _ (Or.inr (Or.inr (by decide)))).trans aSave
  let c := run junk loadProjectionSelectors ω ⟨0, b.mem, .running⟩ 11
  obtain ⟨cH, cHeap, cNext, cCoin, cWidth, cSelectors, cKeep⟩ :=
    loadProjectionSelectors_correct junk ω b.mem head addr L.flagsWidth width (k ^ 2 / 2) hword
      ((congrFun bMem addr).trans hnode.node.header) bPtr hSelectors
  have cPtr : c.mem.regs 8 = .ptr addr := (cKeep 8 (by decide) (by decide)).trans bPtr
  have cSave : c.mem.regs 85 = .ptr addr := (cKeep 85 (by decide) (by decide)).trans bSave
  have cRet : c.mem.regs 84 ≠ .word 0 := by rw [cKeep 84 (by decide) (by decide)]; exact bRet
  have c83 : c.mem.regs 83 ≠ .word 0 := by rw [cKeep 83 (by decide) (by decide)]; exact b83
  have cQuery := bQuery.copyRange cHeap (fun i hlo hhi => cKeep i (by omega) (by omega))
  have cMem : c.mem.heap = m.heap := cHeap.trans bMem
  have cPos : PositionRankReady (c.mem.setReg 68 (.word 1)) L.positions posWidth := by
    constructor
    · change c.mem.regs 70 = _
      exact (cKeep 70 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (70 : ℕ) ≠ 68)] using bPos.positionsWord)
    · change c.mem.regs 71 = _
      exact (cKeep 71 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (71 : ℕ) ≠ 68)] using bPos.repeatWord)
    · change c.mem.regs 72 = _
      exact (cKeep 72 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (72 : ℕ) ≠ 68)] using bPos.guardWord)
    · change c.mem.regs 73 = _
      exact (cKeep 73 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (73 : ℕ) ≠ 68)] using bPos.fieldWidth)
    · simpa only [Mem.setReg, Function.update_self] using hOne
  have cMask : c.mem.regs 69 = .word (BitVec.ofNat w mask) := (cKeep 69 (by decide) (by decide)).trans bMask
  have cNode : InsertionHeapNode c.mem addr keyAddr L keys slots r s posWidth cap mask head := by
    refine ⟨hnode.node.copy cMem, hnode.aux, ?_, hnode.free⟩
    obtain ⟨B, hB, hSize⟩ := hnode.keyCapacity
    exact ⟨B, (congrFun cMem keyAddr).trans hB, hSize⟩
  have a93 : a.regs 93 ≠ .word 0 := by
    rw [aKeep 93 (Or.inr (by decide))]
    simpa [init, Mem.setReg, Function.update] using hOne
  have b93 : b.mem.regs 93 ≠ .word 0 := by
    rw [bKeep 93 (Or.inr (Or.inr (by decide)))]
    exact a93
  have c93 : c.mem.regs 93 ≠ .word 0 := by
    change (run junk loadProjectionSelectors ω ⟨0, b.mem, .running⟩ 11).mem.regs 93 ≠ .word 0
    rw [run_preserves_outside junk ω
      (show writesAmong loadProjectionSelectors [7, 88, 95, 96, 97, 98] = true by decide) _ 11 93 (by decide)]
    exact b93
  let d := run junk deleteLoadedFusionNode ω ⟨0, c.mem, .running⟩ 499
  obtain ⟨dH, dNext, dCoin, dSpace, dSizes, dOther, i, hi, he, R, next, B, hValid, hFull, hFlags, hCover,
      hExact, hSort, hSet, dNode, dSize, dData⟩ :=
    deleteLoadedFusionNode_correct junk ω c.mem L head keys slots addr keyAddr x r s posWidth cap mask
      hword hV hComplete cNode cQuery cPtr cSave hsep hPresent hx hsort hcover hWidth hrw hRowFit hsw hSlotFit
      hCap hCapSlot cMask cPos cWidth hPosWidth hPosFit hPosDigits c83 c93
  have tail : FragmentSequenceTrace junk ω 84 [loadInsertionHeader, loadProjectionSelectors, deleteLoadedFusionNode]
      522 a d.mem :=
    .consChecked (by decide) (by decide) aRet bH
      (.consChecked (by decide) (by decide) bRet cH
        (.consChecked (by decide) (by decide) cRet dH (.nil _)))
  have trace : FragmentSequenceTrace junk ω 84 heapDeletionStages 584 start d.mem := atr84.append tail
  have hFirst : run junk deleteHeapFusionNode ω ⟨0, m, .running⟩ 4 = ⟨4, start, .running⟩ := by
    simp [run, step, Function.iterate_succ_apply', deleteHeapFusionNode, initialiseHeapDeletion,
      start, init, Mem.setReg]
  have hOut : out = ⟨4 + (linkSequence 84 4 heapDeletionStages).length, d.mem, .halted⟩ := by
    change run junk deleteHeapFusionNode ω ⟨0, m, .running⟩ 589 = _
    rw [show 589 = 4 + 585 by decide, run_add_steps, hFirst]
    exact trace.haltAt junk ω 84 initialiseHeapDeletion
  have cSpace : c.mem.space = m.space := by
    unfold Mem.space
    rw [cNext, bNext, aNext, cMem]
    rfl
  have dSelectors : ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
    rw [hFlags]
    exact hSelectors.copy dSize dData
  rw [hOut]
  exact ⟨rfl, dNext.trans (cNext.trans (bNext.trans aNext)), dCoin.trans (cCoin.trans (bCoin.trans aCoin)),
    dSpace.trans cSpace, dSizes.trans (blockSizes_congr cMem),
    (fun j hj => (dOther j hj).trans (congrFun cMem j)), i, hi, he, R, next, B,
    hValid, hFull, hCover, hExact, hSort, hSet, dNode, dSelectors⟩

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hPresent : x ∈ keys) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions) (hWidth : L.positions.length < r) (hrw : r ≤ w)
    (hRowFit : r * keys.length ≤ w) (hSlotFit : s * slots.length ≤ w) (hsw : 0 < s)
    (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hPosWidth : 0 < posWidth)
    (hPosFit : posWidth * L.positions.length ≤ w) (hPosDigits : ∀ q ∈ L.positions, q < 2 ^ posWidth) :
    let out := run junk deleteHeapFusionNode ω ⟨0, m, .running⟩ 589
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ (i : ℕ) (hi : i < keys.length), keys[i] = x ∧ ∃ R next B,
        let rows := keys.eraseIdx i
        R.Valid w ∧ R.Complete ∧ Covers rows.toFinset R.positions ∧
        (ExactColumnMask L keys.toFinset → ExactColumnMask R rows.toFinset) ∧
        rows.Pairwise (· < ·) ∧ rows.toFinset = keys.toFinset.erase x ∧
        InsertionHeapNode out.mem addr keyAddr R rows (slots.eraseIdx i) r s posWidth cap next B ∧
        ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) :=
  deleteHeapFusionNode_correct junk ω m L head keys slots addr keyAddr x r s posWidth cap mask width k
    hword hV hComplete hnode hSelectors hsep hptr hinput hx hPresent hsort hcover hWidth hrw
    hRowFit hSlotFit hsw hCap hCapSlot hPosWidth hPosFit hPosDigits
