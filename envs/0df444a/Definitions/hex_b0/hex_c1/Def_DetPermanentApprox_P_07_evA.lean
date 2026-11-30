-- Prove2me | Definitions.hex_b0.hex_c1.Def_DetPermanentApprox_P_07_evA
-- name    : DetPermanentApprox_P_07_evA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:18:50.776545+00:00
-- url     : https://prove2.me/theorems/b0c1fa4d-7ace-539e-a6a1-4c807c85bc8e
-- title:
--   Matching enumeration on the real RAM, part 1
-- statement:
--   A recursive family of nested-loop real-RAM programs enumerating matchings of the support graph (rows increasing, columns distinct), with verified specifications: each program adds the weight of every enumerated matching to the matching-sum and vertex-cover cells, with explicit costs and frames.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_a8.hex_3b.Def_DetPermanentApprox_RAM_Macros

-- ===== Sol_BGLUE_ev_base =====
section

/-!
# RAMEVAL base: straight-line blocks, pointer stepping, dyadic values

Generic tools for writing verified programs under the invariant `RegBound okR okP`.
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function

/-! ## Written-value condition of a straight-line instruction -/

/-- The value written by a straight-line instruction satisfies the bound (and divisions are
legal). Loads, stores and pointer copies write values already present in the state. -/
def wok (okR : ℝ → Prop) (okP : ℤ → Prop) : RAMInstr → St → Prop
  | .const _ c, _ => okR c
  | .add _ i j, s => okR (s.regs i + s.regs j)
  | .sub _ i j, s => okR (s.regs i - s.regs j)
  | .mul _ i j, s => okR (s.regs i * s.regs j)
  | .div _ i j, s => okR (s.regs i / s.regs j) ∧ s.regs j ≠ 0
  | .pset _ c, _ => okP c
  | .pinc q, s => okP (s.ptrs q + 1)
  | .pdec q, s => okP (s.ptrs q - 1)
  | _, _ => True

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem regBound_opEff {i : RAMInstr} {σ : St} (h : RegBound okR okP σ)
    (hw : wok okR okP i σ) : RegBound okR okP (opEff i σ) := by
  cases i with
  | const d c => exact h.setReg hw
  | add d a b => exact h.setReg hw
  | sub d a b => exact h.setReg hw
  | mul d a b => exact h.setReg hw
  | div d a b => exact h.setReg hw.1
  | load d q => exact h.setReg (h.2.1 _)
  | store q a => exact h.setMem (h.1 _)
  | pset q c => exact h.setPtr hw
  | pcopy q q' => exact h.setPtr (h.2.2 _)
  | pinc q => exact h.setPtr hw
  | pdec q => exact h.setPtr hw
  | jle _ _ => exact h
  | pjle _ _ _ => exact h
  | accept => exact h
  | reject => exact h

theorem exec_opw {i : RAMInstr} {σ : St} (hs : IsStraight i) (h : RegBound okR okP σ)
    (hw : wok okR okP i σ) : Exec (RegBound okR okP) (.op i) σ (opEff i σ) 1 := by
  refine .op hs h (regBound_opEff h hw) ?_
  cases i <;> simp_all [DivOK, wok]

/-! ## Straight-line blocks -/

/-- A block of straight-line instructions. -/
def blk (l : List RAMInstr) : Stmt := seqs (l.map op)

/-- Result of running a block. -/
noncomputable def runB : List RAMInstr → St → St
  | [], σ => σ
  | i :: l, σ => runB l (opEff i σ)

/-- Every instruction is straight and writes good values. -/
def BOK (okR : ℝ → Prop) (okP : ℤ → Prop) : List RAMInstr → St → Prop
  | [], _ => True
  | i :: l, σ => IsStraight i ∧ wok okR okP i σ ∧ BOK okR okP l (opEff i σ)

theorem exec_blk : ∀ (l : List RAMInstr) {σ : St}, RegBound okR okP σ → BOK okR okP l σ →
    Exec (RegBound okR okP) (blk l) σ (runB l σ) l.length
  | [], σ, h, _ => .skip h
  | i :: l, σ, h, ⟨hs, hw, hl⟩ => by
    have e1 := exec_opw hs h hw
    have e2 := exec_blk l (regBound_opEff h hw) hl
    have := Exec.seq e1 e2
    rw [Nat.add_comm] at this
    exact this

@[simp] theorem runB_nil (σ : St) : runB [] σ = σ := rfl
@[simp] theorem runB_cons (i : RAMInstr) (l : List RAMInstr) (σ : St) :
    runB (i :: l) σ = runB l (opEff i σ) := rfl
@[simp] theorem BOK_nil (σ : St) : BOK okR okP [] σ = True := rfl
@[simp] theorem BOK_cons (i : RAMInstr) (l : List RAMInstr) (σ : St) :
    BOK okR okP (i :: l) σ = (IsStraight i ∧ wok okR okP i σ ∧ BOK okR okP l (opEff i σ)) := rfl

@[simp] theorem isStraight_const' (d : ℕ) (c : ℝ) : IsStraight (.const d c) ↔ True := Iff.rfl
@[simp] theorem isStraight_add' (d i j : ℕ) : IsStraight (.add d i j) ↔ True := Iff.rfl
@[simp] theorem isStraight_sub' (d i j : ℕ) : IsStraight (.sub d i j) ↔ True := Iff.rfl
@[simp] theorem isStraight_mul' (d i j : ℕ) : IsStraight (.mul d i j) ↔ True := Iff.rfl
@[simp] theorem isStraight_div' (d i j : ℕ) : IsStraight (.div d i j) ↔ True := Iff.rfl
@[simp] theorem isStraight_load' (d q : ℕ) : IsStraight (.load d q) ↔ True := Iff.rfl
@[simp] theorem isStraight_store' (q i : ℕ) : IsStraight (.store q i) ↔ True := Iff.rfl
@[simp] theorem isStraight_pset' (q : ℕ) (c : ℤ) : IsStraight (.pset q c) ↔ True := Iff.rfl
@[simp] theorem isStraight_pcopy' (q q' : ℕ) : IsStraight (.pcopy q q') ↔ True := Iff.rfl
@[simp] theorem isStraight_pinc' (q : ℕ) : IsStraight (.pinc q) ↔ True := Iff.rfl
@[simp] theorem isStraight_pdec' (q : ℕ) : IsStraight (.pdec q) ↔ True := Iff.rfl

@[simp] theorem wok_const (d : ℕ) (c : ℝ) (σ : St) : wok okR okP (.const d c) σ = okR c := rfl
@[simp] theorem wok_add (d i j : ℕ) (σ : St) :
    wok okR okP (.add d i j) σ = okR (σ.regs i + σ.regs j) := rfl
@[simp] theorem wok_sub (d i j : ℕ) (σ : St) :
    wok okR okP (.sub d i j) σ = okR (σ.regs i - σ.regs j) := rfl
@[simp] theorem wok_mul (d i j : ℕ) (σ : St) :
    wok okR okP (.mul d i j) σ = okR (σ.regs i * σ.regs j) := rfl
@[simp] theorem wok_load (d q : ℕ) (σ : St) : wok okR okP (.load d q) σ = True := rfl
@[simp] theorem wok_store (q i : ℕ) (σ : St) : wok okR okP (.store q i) σ = True := rfl
@[simp] theorem wok_pset (q : ℕ) (c : ℤ) (σ : St) : wok okR okP (.pset q c) σ = okP c := rfl
@[simp] theorem wok_pcopy (q q' : ℕ) (σ : St) : wok okR okP (.pcopy q q') σ = True := rfl
@[simp] theorem wok_pinc (q : ℕ) (σ : St) : wok okR okP (.pinc q) σ = okP (σ.ptrs q + 1) := rfl
@[simp] theorem wok_pdec (q : ℕ) (σ : St) : wok okR okP (.pdec q) σ = okP (σ.ptrs q - 1) := rfl

/-! ## Pointer stepping -/

/-- Decrement pointer `q` by `k` (cost `k`). -/
def pdecs (q k : ℕ) : Stmt := blk (List.replicate k (.pdec q))

theorem runB_pdecs (q : ℕ) : ∀ (k : ℕ) (σ : St),
    runB (List.replicate k (.pdec q)) σ = ⟨σ.regs, update σ.ptrs q (σ.ptrs q - k), σ.mem⟩
  | 0, σ => by cases σ; simp
  | k + 1, σ => by
    rw [List.replicate_succ, runB_cons, runB_pdecs q k]
    simp only [opEff_pdec, update_self, update_idem]
    congr 2; push_cast; ring

theorem BOK_pdecs (q : ℕ) : ∀ (k : ℕ) (σ : St), (∀ i ≤ k, okP (σ.ptrs q - i)) →
    BOK okR okP (List.replicate k (.pdec q)) σ
  | 0, σ, _ => trivial
  | k + 1, σ, h => by
    refine ⟨trivial, by simpa using h 1 (by omega), BOK_pdecs q k _ fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    simp only [opEff_pdec, update_self]
    convert this using 1; push_cast; ring

theorem exec_pdecs {q k : ℕ} {σ : St} (h : RegBound okR okP σ)
    (hP : ∀ i ≤ k, okP (σ.ptrs q - i)) :
    Exec (RegBound okR okP) (pdecs q k) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q - k), σ.mem⟩ k := by
  have := exec_blk (List.replicate k (.pdec q)) h (BOK_pdecs q k σ hP)
  rw [runB_pdecs] at this
  simpa [pdecs] using this

end

/-! ## Interleaved arrays -/

/-- Address of element `i` of work array number `k` (stride 64). -/
def addr (k : ℕ) (i : ℤ) : ℤ := -(2 + (k : ℤ)) - 64 * i

theorem addr_succ (k : ℕ) (i : ℤ) : addr k i - 64 = addr k (i + 1) := by
  simp only [addr]; ring

theorem addr_sub (k : ℕ) (i : ℤ) (c : ℕ) : addr k i - 64 * c = addr k (i + c) := by
  simp only [addr]; ring

theorem addr_inj {k k' : ℕ} {i i' : ℤ} (hk : k < 64) (hk' : k' < 64) :
    addr k i = addr k' i' ↔ k = k' ∧ i = i' := by
  simp only [addr]; constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem addr_neg (k : ℕ) {i : ℤ} (hi : 0 ≤ i) : addr k i < 0 := by
  simp only [addr]; omega

/-! ## Dyadic values -/

/-- `v · 2^e` is an integer. -/
def IsDy (e : ℕ) (v : ℝ) : Prop := ∃ k : ℤ, v * 2 ^ e = k

theorem IsDy.zero (e : ℕ) : IsDy e 0 := ⟨0, by simp⟩
theorem IsDy.intCast (e : ℕ) (k : ℤ) : IsDy e k := ⟨k * 2 ^ e, by push_cast; ring⟩
theorem IsDy.natCast (e : ℕ) (k : ℕ) : IsDy e k := by exact_mod_cast IsDy.intCast e k
theorem IsDy.one (e : ℕ) : IsDy e 1 := by exact_mod_cast IsDy.intCast e 1

theorem IsDy.mono {e e' : ℕ} {v : ℝ} (h : IsDy e v) (he : e ≤ e') : IsDy e' v := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * 2 ^ (e' - e), ?_⟩
  have : (2 : ℝ) ^ e' = 2 ^ e * 2 ^ (e' - e) := by rw [← pow_add]; congr 1; omega
  rw [this, ← mul_assoc, hk]; push_cast; ring

theorem IsDy.add {e : ℕ} {v w : ℝ} (hv : IsDy e v) (hw : IsDy e w) : IsDy e (v + w) := by
  obtain ⟨a, ha⟩ := hv; obtain ⟨b, hb⟩ := hw
  exact ⟨a + b, by push_cast; rw [← ha, ← hb]; ring⟩

theorem IsDy.mul {e e' : ℕ} {v w : ℝ} (hv : IsDy e v) (hw : IsDy e' w) : IsDy (e + e') (v * w) := by
  obtain ⟨a, ha⟩ := hv; obtain ⟨b, hb⟩ := hw
  exact ⟨a * b, by push_cast; rw [← ha, ← hb, pow_add]; ring⟩

theorem IsDy.sum {ι : Type*} {e : ℕ} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, IsDy e (f i)) :
    IsDy e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDy.zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem IsDy.pow {e : ℕ} {v : ℝ} (h : IsDy e v) : ∀ k : ℕ, IsDy (k * e) (v ^ k)
  | 0 => by simpa using IsDy.one 0
  | k + 1 => by
    have := (IsDy.pow h k).mul h
    rw [pow_succ]; convert this using 1; ring

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_leaf =====
section

/-!
# RAMEVAL: register layout, accumulation (leaf) and distinctness guard
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM

/-! ## Register layout

Pointer registers: `preg pb l f = pb + 12 l + f`, level `l`, field `f < 12`:
`f = 0` row index `I`, `1` column index `Cc`, `2` matrix address `A`, `3` row DM address `DR`,
`4` column DM address `DC`, `5` counter `T`; level-0 globals: `6` holds `n`, `7` the base column
DM address `DCB`, `8` scratch `Q`, `9 10 11` scratch for the outer loops.
Real registers: `rb` scratch `TMP`, `rb + 1 + l` the product `P l` of level `l`. -/

def preg (pb l f : ℕ) : ℕ := pb + 12 * l + f
def rP (rb l : ℕ) : ℕ := rb + 1 + l

/-! ## Accumulation: `mem[p] += regs R` for a list of pointer registers -/

/-- `mem[ptrs p] += regs R` using scratch `T`. -/
def addAt (T R p : ℕ) : Stmt := blk [.load T p, .add T T R, .store p T]

/-- Accumulate at every pointer of the list. -/
def addAll (T R : ℕ) (ps : List ℕ) : Stmt := seqs (ps.map (addAt T R))

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem addAll_spec (T R : ℕ) (hTR : T ≠ R) : ∀ (ps : List ℕ) (σ : St),
    RegBound okR okP σ →
    (∀ a, ∀ c : ℕ, 1 ≤ c → c ≤ (ps.map σ.ptrs).count a → okR (σ.mem a + c * σ.regs R)) →
    ∃ σ', Exec (RegBound okR okP) (addAll T R ps) σ σ' (3 * ps.length) ∧
      σ'.mem = (fun a => σ.mem a + ((ps.map σ.ptrs).count a : ℝ) * σ.regs R) ∧
      σ'.ptrs = σ.ptrs ∧ (∀ r, r ≠ T → σ'.regs r = σ.regs r)
  | [], σ, h, _ => ⟨σ, .skip h, by simp, rfl, fun _ _ => rfl⟩
  | p :: ps, σ, h, hgood => by
    set a0 := σ.ptrs p
    have hv : okR (σ.mem a0 + σ.regs R) := by
      have := hgood a0 1 le_rfl (by simp [a0])
      simpa using this
    have hb : BOK okR okP [.load T p, .add T T R, .store p T] σ := by
      simp only [BOK_cons, BOK_nil, isStraight_load', isStraight_add', isStraight_store',
        wok_load, wok_add, wok_store, opEff_load, update_self, update_of_ne (Ne.symm hTR),
        true_and, and_true]
      exact hv
    have e1 := exec_blk _ h hb
    set σ1 := runB [.load T p, .add T T R, .store p T] σ
    have hσ1 : σ1 = ⟨update σ.regs T (σ.mem a0 + σ.regs R), σ.ptrs,
        update σ.mem a0 (σ.mem a0 + σ.regs R)⟩ := by
      simp [σ1, runB, update_of_ne (Ne.symm hTR), a0]
    have hR1 : σ1.regs R = σ.regs R := by rw [hσ1]; simp [update_of_ne (Ne.symm hTR)]
    have hp1 : σ1.ptrs = σ.ptrs := by rw [hσ1]
    have hm1 : ∀ a, σ1.mem a = σ.mem a + (if a = a0 then 1 else 0) * σ.regs R := by
      intro a; rw [hσ1]; by_cases ha : a = a0
      · subst ha; simp
      · simp [ha]
    obtain ⟨σ', e2, hm, hp, hr⟩ := addAll_spec T R hTR ps σ1 e1.finish (by
      intro a c hc1 hc
      rw [hm1, hR1, add_assoc, ← add_mul]
      have := hgood a (c + if a = a0 then 1 else 0) (by omega) (by
        rw [hp1] at hc
        simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc ⊢
        split_ifs at hc ⊢ <;> simp_all <;> omega)
      convert this using 2; push_cast; ring)
    refine ⟨σ', ?_, ?_, by rw [hp, hp1], ?_⟩
    · have := Exec.seq e1 e2
      refine this.of_eq rfl ?_
      show 0 + 1 + 1 + 1 + 3 * ps.length = 3 * (ps.length + 1)
      ring
    · funext a
      rw [hm]
      show σ1.mem a + _ * σ1.regs R = _
      rw [hm1, hR1, hp1]
      simp only [List.map_cons, List.count_cons, beq_iff_eq]
      by_cases ha : a = a0
      · rw [if_pos ha, if_pos (by rw [ha])]; push_cast; ring
      · rw [if_neg ha, if_neg (fun h' => ha h'.symm)]; push_cast; ring
    · intro r hr'; rw [hr r hr', hσ1]; simp [update_of_ne hr']

end

/-! ## Distinctness guard -/

/-- `guardG pb k l s`: run `s` iff `ptrs (Cc k)` differs from `ptrs (Cc l')` for all
`1 ≤ l' ≤ l`. -/
def guardG (pb k : ℕ) : ℕ → Stmt → Stmt
  | 0, s => s
  | l + 1, s => ifple (preg pb (l + 1) 1) (preg pb k 1)
      (ifple (preg pb k 1) (preg pb (l + 1) 1) skip (guardG pb k l s)) (guardG pb k l s)

theorem guardG_fresh {G : St → Prop} (pb k : ℕ) (s : Stmt) {σ σ' : St} {t : ℕ}
    (hs : Exec G s σ σ' t) : ∀ l, (∀ l', 1 ≤ l' → l' ≤ l → σ.ptrs (preg pb l' 1) ≠
      σ.ptrs (preg pb k 1)) → ∃ t', Exec G (guardG pb k l s) σ σ' t' ∧ t' ≤ t + 3 * l
  | 0, _ => ⟨t, hs, by simp⟩
  | l + 1, h => by
    obtain ⟨t', e, ht'⟩ := guardG_fresh pb k s hs l fun l' h1 h2 => h l' h1 (by omega)
    have hne := h (l + 1) (by omega) le_rfl
    by_cases h1 : σ.ptrs (preg pb (l + 1) 1) ≤ σ.ptrs (preg pb k 1)
    · have h2 : ¬ σ.ptrs (preg pb k 1) ≤ σ.ptrs (preg pb (l + 1) 1) := by omega
      exact ⟨_, .ifpleT h1 (.ifpleF h2 e), by omega⟩
    · exact ⟨_, .ifpleF h1 e, by omega⟩

theorem guardG_stale {G : St → Prop} (pb k : ℕ) (s : Stmt) {σ : St} (hG : G σ) :
    ∀ l, (∃ l', 1 ≤ l' ∧ l' ≤ l ∧ σ.ptrs (preg pb l' 1) = σ.ptrs (preg pb k 1)) →
      ∃ t', Exec G (guardG pb k l s) σ σ t' ∧ t' ≤ 3 * l
  | 0, ⟨l', h1, h2, _⟩ => by omega
  | l + 1, ⟨l', h1, h2, h3⟩ => by
    by_cases hl : l' = l + 1
    · subst hl
      exact ⟨2, .ifpleT (le_of_eq h3) (.ifpleT (ge_of_eq h3) (.skip hG)), by omega⟩
    · obtain ⟨t', e, ht'⟩ := guardG_stale pb k s hG l ⟨l', h1, by omega, h3⟩
      by_cases h1 : σ.ptrs (preg pb (l + 1) 1) ≤ σ.ptrs (preg pb k 1)
      · by_cases h2 : σ.ptrs (preg pb k 1) ≤ σ.ptrs (preg pb (l + 1) 1)
        · exact ⟨_, .ifpleT h1 (.ifpleT h2 (.skip hG)), by omega⟩
        · exact ⟨_, .ifpleT h1 (.ifpleF h2 e), by omega⟩
      · exact ⟨_, .ifpleF h1 e, by omega⟩

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_tree =====
section

/-!
# RAMEVAL: the enumeration tree program and its functional model `contrib`

The tree for depth `j` enumerates sequences `(i₁,c₁),…,(i_j,c_j)` with `i₁ < ⋯ < i_j`,
pairwise distinct columns, and `0 < C iₗ cₗ`; at each leaf the product `∏ w iₗ cₗ` is added
to `M` (address `addr kM o`) and to the DM cells of the covered vertices
(`addr kDM (z * m + o)`, rows `z = i`, columns `z = n + c`).

`gen κ d`: the subtree below a node at level `κ` with `d` levels to go. Level `k = κ + 1`
uses pointer registers `preg pb k f` and the product register `rP rb k`.
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Leaf: add `P κ` at `M` and at the DM cells of levels `1..κ`. -/
def leafS (pb rb kM o κ : ℕ) : Stmt :=
  seq (op (.pset (preg pb 0 8) (addr kM o)))
    (addAll rb (rP rb κ) (preg pb 0 8 ::
      (List.range κ).flatMap (fun l => [preg pb (l + 1) 3, preg pb (l + 1) 4])))

/-- Body of the column loop at level `k = κ + 1`. -/
def colBody (pb rb m κ : ℕ) (child : Stmt) : Stmt :=
  seqs [guardG pb (κ + 1) κ (seq (op (.load rb (preg pb (κ + 1) 2)))
      (ifle rb skip (seq (blk [.pdec (preg pb (κ + 1) 2), .load rb (preg pb (κ + 1) 2),
        .pinc (preg pb (κ + 1) 2), .mul (rP rb (κ + 1)) (rP rb κ) rb]) child))),
    pdecs (preg pb (κ + 1) 2) 64, pdecs (preg pb (κ + 1) 4) (64 * m),
    op (.pinc (preg pb (κ + 1) 1))]

/-- Body of the row loop at level `k = κ + 1`. -/
def rowBody (pb rb m κ : ℕ) (child : Stmt) : Stmt :=
  seqs [blk [.pset (preg pb (κ + 1) 1) 0, .pcopy (preg pb (κ + 1) 4) (preg pb 0 7)],
    whilePgt (preg pb 0 6) (preg pb (κ + 1) 1) (colBody pb rb m κ child),
    op (.pinc (preg pb (κ + 1) 0)), pdecs (preg pb (κ + 1) 3) (64 * m)]

/-- Initialisation of level `k = κ + 1`. -/
def initK (pb m κ : ℕ) : Stmt :=
  seqs [blk [.pcopy (preg pb (κ + 1) 0) (preg pb κ 0), .pinc (preg pb (κ + 1) 0),
      .pcopy (preg pb (κ + 1) 2) (preg pb κ 2), .pcopy (preg pb (κ + 1) 5) (preg pb κ 1),
      .pcopy (preg pb (κ + 1) 3) (preg pb κ 3)],
    pdecs (preg pb (κ + 1) 3) (64 * m),
    whilePgt (preg pb 0 6) (preg pb (κ + 1) 5)
      (seq (pdecs (preg pb (κ + 1) 2) 64) (op (.pinc (preg pb (κ + 1) 5))))]

/-- The tree program. -/
def gen (pb rb kM m o : ℕ) : ℕ → ℕ → Stmt
  | κ, 0 => leafS pb rb kM o κ
  | κ, d + 1 => seq (initK pb m κ)
      (whilePgt (preg pb 0 6) (preg pb (κ + 1) 0) (rowBody pb rb m κ (gen pb rb kM m o (κ + 1) d)))

/-! ## Functional model -/

section model
variable (n m o kM kDM : ℕ) (Cf wf : ℕ → ℕ → ℝ)

/-- Addresses accumulated at a leaf below the prefix `(ii l, cc l)_{1 ≤ l ≤ κ}`. -/
def leafList (κ : ℕ) (ii cc : ℕ → ℤ) : List ℤ :=
  addr kM o :: (List.range κ).flatMap
    (fun l => [addr kDM (ii (l + 1) * m + o), addr kDM ((n + cc (l + 1)) * m + o)])

/-- Column `c` is not used at levels `1..κ`. -/
def Fresh (κ : ℕ) (cc : ℕ → ℤ) (c : ℕ) : Prop := ∀ l, 1 ≤ l → l ≤ κ → cc l ≠ c

open Classical in
/-- Contribution of the subtree to memory cell `a`, per unit of the node product. -/
noncomputable def contrib : ℕ → ℕ → (ℕ → ℤ) → (ℕ → ℤ) → ℤ → ℝ
  | 0, κ, ii, cc, a => ((leafList n m o kM kDM κ ii cc).count a : ℝ)
  | d + 1, κ, ii, cc, a => ∑ i ∈ Finset.Ico (ii κ + 1).toNat n, ∑ c ∈ Finset.range n,
      if Fresh κ cc c ∧ 0 < Cf i c then
        wf i c * contrib d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a else 0

/-- The cells that the tree may modify. -/
def Rset : Set ℤ :=
  {a | a = addr kM o ∨ ∃ z : ℤ, 0 ≤ z ∧ z < 2 * n ∧ a = addr kDM (z * m + o)}

variable {n m o kM kDM Cf wf}

theorem contrib_nonneg (hw : ∀ i c, i < n → c < n → 0 ≤ wf i c) :
    ∀ d κ ii cc a, 0 ≤ contrib n m o kM kDM Cf wf d κ ii cc a
  | 0, κ, ii, cc, a => by simp [contrib]
  | d + 1, κ, ii, cc, a => by
    simp only [contrib]
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun c hc => ?_
    split_ifs
    · exact mul_nonneg (hw i c (Finset.mem_Ico.1 hi).2 (Finset.mem_range.1 hc))
        (contrib_nonneg hw d _ _ _ a)
    · exact le_rfl

theorem contrib_dy {Ew : ℕ} (hw : ∀ i c, i < n → c < n → IsDy Ew (wf i c)) :
    ∀ d κ ii cc a, IsDy (d * Ew) (contrib n m o kM kDM Cf wf d κ ii cc a)
  | 0, κ, ii, cc, a => by simpa [contrib] using IsDy.natCast 0 _
  | d + 1, κ, ii, cc, a => by
    simp only [contrib]
    refine IsDy.sum _ fun i hi => IsDy.sum _ fun c hc => ?_
    split_ifs
    · have := (hw i c (Finset.mem_Ico.1 hi).2 (Finset.mem_range.1 hc)).mul
        (contrib_dy hw d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a)
      convert this using 1; ring
    · exact IsDy.zero _

/-- The subtree only touches `Rset`. -/
theorem contrib_support : ∀ d κ (ii cc : ℕ → ℤ) a,
    (∀ l, 1 ≤ l → l ≤ κ → 0 ≤ ii l ∧ ii l < n ∧ 0 ≤ cc l ∧ cc l < n) →
    contrib n m o kM kDM Cf wf d κ ii cc a ≠ 0 → a ∈ Rset n m o kM kDM
  | 0, κ, ii, cc, a, hr, h => by
    simp only [contrib, ne_eq, Nat.cast_eq_zero, List.count_eq_zero, not_not] at h
    simp only [leafList, List.mem_cons, List.mem_flatMap, List.mem_range] at h
    rcases h with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · obtain ⟨h1, h2, h3, h4⟩ := hr (l + 1) (by omega) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inr ⟨ii (l + 1), h1, by omega, h⟩
      · exact Or.inr ⟨n + cc (l + 1), by omega, by omega, h⟩
  | d + 1, κ, ii, cc, a, hr, h => by
    simp only [contrib] at h
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨c, hc, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hf
    · refine contrib_support d (κ + 1) _ _ a ?_ (right_ne_zero_of_mul h)
      intro l h1 h2
      by_cases hl : l = κ + 1
      · subst hl; simp only [update_self]
        have := Finset.mem_Ico.1 hi; have := Finset.mem_range.1 hc; omega
      · simp only [update_of_ne hl]; exact hr l h1 (by omega)
    · exact absurd rfl h

end model

/-! ## Cost -/

/-- Cost bound of `gen κ d` (independent of `κ ≤ m`). -/
def costG (n m : ℕ) : ℕ → ℕ
  | 0 => 6 * m + 4
  | d + 1 => 64 * m + 67 * n + 8 + n * (n * (costG n m d + 67 * m + 74) + 64 * m + 6)

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_spec =====
section

/-!
# RAMEVAL: specification of the tree program — environment, preconditions, leaf case
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Pointer magnitude bound used by the evaluation program. -/
def PB (n m : ℕ) : ℤ := 64 * ((n : ℤ) + m + 2) ^ 2 + 200

/-- Constant hypotheses of the tree specification. -/
structure Env (okR : ℝ → Prop) (okP : ℤ → Prop) (n m o kC kM kDM : ℕ) (wf : ℕ → ℕ → ℝ)
    (E Ew : ℕ) (wmax Vmax : ℝ) : Prop where
  hR : ∀ v, 0 ≤ v → v ≤ Vmax → IsDy E v → okR v
  hP : ∀ z : ℤ, |z| ≤ PB n m → okP z
  hw : ∀ i c, i < n → c < n → 0 ≤ wf i c ∧ wf i c ≤ wmax ∧ IsDy Ew (wf i c)
  hwmax : 1 ≤ wmax
  hV : wmax ^ m ≤ Vmax
  hE : m * Ew ≤ E
  ho : o < m
  hkC : kC + 1 < 64
  hkM : kM < 64
  hkDM : kDM < 64
  hM1 : kM ≠ kC
  hM2 : kM ≠ kC + 1
  hD1 : kDM ≠ kC
  hD2 : kDM ≠ kC + 1

/-- State precondition of `gen κ d`. -/
structure Pre (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kDM m o n : ℕ)
    (Cf wf : ℕ → ℕ → ℝ) (Ew : ℕ) (wmax : ℝ)
    (κ : ℕ) (ii cc : ℕ → ℤ) (π : ℝ) (σ : St) : Prop where
  hrb : RegBound okR okP σ
  N : σ.ptrs (preg pb 0 6) = n
  DCB : σ.ptrs (preg pb 0 7) = addr kDM (n * m + o)
  lev : ∀ l ≤ κ, σ.ptrs (preg pb l 0) = ii l ∧ σ.ptrs (preg pb l 1) = cc l ∧
    σ.ptrs (preg pb l 2) = addr kC (ii l * n + cc l) ∧ σ.ptrs (preg pb l 3) = addr kDM (ii l * m + o)
  dc : ∀ l, 1 ≤ l → l ≤ κ → σ.ptrs (preg pb l 4) = addr kDM ((n + cc l) * m + o)
  rng : ∀ l ≤ κ, -1 ≤ ii l ∧ ii l < n ∧ 0 ≤ cc l ∧ cc l ≤ n
  rng1 : ∀ l, 1 ≤ l → l ≤ κ → 0 ≤ ii l ∧ ii l < n ∧ 0 ≤ cc l ∧ cc l < n
  P : σ.regs (rP rb κ) = π
  π0 : 0 ≤ π
  π1 : π ≤ wmax ^ κ
  πd : IsDy (κ * Ew) π
  Cmem : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c
  wmem : ∀ i c, i < n → c < n → σ.mem (addr (kC + 1) (i * n + c)) = wf i c

/-- Specification of `gen · d`. -/
def GenSpec (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kM kDM m o n : ℕ)
    (Cf wf : ℕ → ℕ → ℝ) (E Ew : ℕ) (wmax Vmax : ℝ) (d : ℕ) : Prop :=
  ∀ κ ii cc π σ, κ + d ≤ m → Pre okR okP pb rb kC kDM m o n Cf wf Ew wmax κ ii cc π σ →
    (∀ a ∈ Rset n m o kM kDM, 0 ≤ σ.mem a ∧ IsDy E (σ.mem a) ∧
      σ.mem a + π * contrib n m o kM kDM Cf wf d κ ii cc a ≤ Vmax) →
    ∃ σ' t, Exec (RegBound okR okP) (gen pb rb kM m o κ d) σ σ' t ∧ t ≤ costG n m d ∧
      σ'.mem = (fun a => σ.mem a + π * contrib n m o kM kDM Cf wf d κ ii cc a) ∧
      (∀ p, p ≠ preg pb 0 8 → (p < pb + 12 * (κ + 1) ∨ pb + 12 * (κ + d + 1) ≤ p) →
        σ'.ptrs p = σ.ptrs p) ∧
      (∀ r, r ≠ rb → (r < rb + 2 + κ ∨ rb + 2 + κ + d ≤ r) → σ'.regs r = σ.regs r)


section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kM kDM m o n : ℕ}
  {Cf wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ}

theorem Env.okP_addr (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) {k : ℕ} (hk : k < 64)
    (idx s : ℤ) (h1 : -(n : ℤ) - m ≤ idx) (h2 : idx ≤ n * n + 2 * n * m + 2 * m + n)
    (hs : 0 ≤ s) (hs' : s ≤ 64 * m + 64) : okP (addr k idx - s) := by
  apply env.hP
  simp only [addr, PB]
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  have hk' : (k : ℤ) < 64 := by exact_mod_cast hk
  rw [abs_le]; constructor <;> nlinarith

theorem Env.okP_cnt (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) (z : ℤ)
    (h1 : -1 ≤ z) (h2 : z ≤ n + 1) : okP z := by
  apply env.hP
  simp only [PB]
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-! ## Leaf case -/

theorem genSpec_zero (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) :
    GenSpec okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax 0 := by
  intro κ ii cc π σ hκ pre hmem
  have hQ : okP (addr kM o) := by
    have := env.okP_addr env.hkM o 0 (by omega) (by have := env.ho; nlinarith) le_rfl (by omega)
    simpa using this
  have e1 := exec_opw (isStraight_pset (preg pb 0 8) (addr kM o)) pre.hrb (by simpa using hQ)
  set σ1 := opEff (.pset (preg pb 0 8) (addr kM o)) σ
  set L := preg pb 0 8 :: (List.range κ).flatMap (fun l => [preg pb (l + 1) 3, preg pb (l + 1) 4])
  have hL : L.map σ1.ptrs = leafList n m o kM kDM κ ii cc := by
    simp only [L, List.map_cons, leafList, List.map_flatMap, σ1, opEff_pset, update_self]
    congr 1
    refine List.flatMap_congr fun l hl => ?_
    have hl' := List.mem_range.1 hl
    obtain ⟨-, -, -, h3⟩ := pre.lev (l + 1) (by omega)
    have h4 := pre.dc (l + 1) (by omega) (by omega)
    simp only [List.map_cons, List.map_nil]
    rw [update_of_ne (by simp only [preg]; omega), update_of_ne (by simp only [preg]; omega), h3, h4]
  have hπ1 : σ1.regs (rP rb κ) = π := pre.P
  obtain ⟨σ', e2, hm, hp, hr⟩ := addAll_spec (okR := okR) (okP := okP) rb (rP rb κ)
    (by simp only [rP]; omega) L σ1 e1.finish (by
      intro a c hc1 hc
      rw [hL] at hc
      rw [hπ1]
      have hcount : 0 < (leafList n m o kM kDM κ ii cc).count a := by omega
      have haR : a ∈ Rset n m o kM kDM := by
        apply contrib_support (Cf := Cf) (wf := wf) 0 κ ii cc a pre.rng1
        simp only [contrib]; exact_mod_cast hcount.ne'
      obtain ⟨h0, hdy, hle⟩ := hmem a haR
      simp only [contrib] at hle
      have hm1 : σ1.mem a = σ.mem a := rfl
      rw [hm1]
      apply env.hR
      · have := pre.π0; positivity
      · calc σ.mem a + c * π ≤ σ.mem a + π * ((leafList n m o kM kDM κ ii cc).count a : ℝ) := by
              have : (c : ℝ) ≤ (leafList n m o kM kDM κ ii cc).count a := by exact_mod_cast hc
              nlinarith [pre.π0]
          _ ≤ Vmax := hle
      · refine hdy.add ?_
        have h1 : κ * Ew ≤ m * Ew := Nat.mul_le_mul_right _ (by omega)
        have h2 := env.hE
        exact ((IsDy.natCast 0 c).mul pre.πd).mono (by omega))
  refine ⟨σ', 1 + 3 * L.length, .seq e1 e2, ?_, ?_, ?_, ?_⟩
  · simp only [costG, L, List.length_cons, List.length_flatMap, List.length_cons, List.length_nil]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    omega
  · rw [hm, hL, hπ1]; funext a; simp only [contrib]
    show σ.mem a + _ = _; ring
  · intro p hp8 _; rw [hp]; simp only [σ1, opEff_pset]; rw [update_of_ne hp8]
  · intro r _ _; rw [hr r ‹_›]; rfl

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_init =====
section

/-!
# RAMEVAL: summands of `contrib`, frames, and the level initialisation `initK`
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

section model
variable (n m o kM kDM : ℕ) (Cf wf : ℕ → ℕ → ℝ)

open Classical in
/-- Summand of `contrib (d+1)`. -/
noncomputable def term (d κ : ℕ) (ii cc : ℕ → ℤ) (i c : ℕ) (a : ℤ) : ℝ :=
  if Fresh κ cc c ∧ 0 < Cf i c then
    wf i c * contrib n m o kM kDM Cf wf d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a
  else 0

theorem contrib_succ (d κ : ℕ) (ii cc : ℕ → ℤ) (a : ℤ) :
    contrib n m o kM kDM Cf wf (d + 1) κ ii cc a = ∑ i ∈ Finset.Ico (ii κ + 1).toNat n,
      ∑ c ∈ Finset.range n, term n m o kM kDM Cf wf d κ ii cc i c a := by
  simp only [contrib, term]

variable {n m o kM kDM Cf wf}

theorem term_pos {d κ : ℕ} {ii cc : ℕ → ℤ} {i c : ℕ} (h : Fresh κ cc c) (hC : 0 < Cf i c) (a : ℤ) :
    term n m o kM kDM Cf wf d κ ii cc i c a =
      wf i c * contrib n m o kM kDM Cf wf d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a := by
  simp only [term]; rw [if_pos ⟨h, hC⟩]

theorem term_neg {d κ : ℕ} {ii cc : ℕ → ℤ} {i c : ℕ} (h : ¬ (Fresh κ cc c ∧ 0 < Cf i c)) (a : ℤ) :
    term n m o kM kDM Cf wf d κ ii cc i c a = 0 := by
  simp only [term]; rw [if_neg h]

theorem term_nonneg (hw : ∀ i c, i < n → c < n → 0 ≤ wf i c) {d κ : ℕ} {ii cc : ℕ → ℤ} {i c : ℕ}
    (hi : i < n) (hc : c < n) (a : ℤ) : 0 ≤ term n m o kM kDM Cf wf d κ ii cc i c a := by
  simp only [term]
  split_ifs
  · exact mul_nonneg (hw i c hi hc) (contrib_nonneg hw _ _ _ _ a)
  · exact le_rfl

theorem term_support {d κ : ℕ} {ii cc : ℕ → ℤ} {i c : ℕ} (hi : i < n) (hc : c < n)
    (hr : ∀ l, 1 ≤ l → l ≤ κ → 0 ≤ ii l ∧ ii l < n ∧ 0 ≤ cc l ∧ cc l < n) {a : ℤ}
    (h : term n m o kM kDM Cf wf d κ ii cc i c a ≠ 0) : a ∈ Rset n m o kM kDM := by
  simp only [term] at h
  split_ifs at h
  · refine contrib_support (Cf := Cf) (wf := wf) d (κ + 1) _ _ a ?_ (right_ne_zero_of_mul h)
    intro l h1 h2
    by_cases hl : l = κ + 1
    · subst hl; simp only [update_self]; omega
    · simp only [update_of_ne hl]; exact hr l h1 (by omega)
  · exact absurd rfl h

/-- Partial sums of the double sum are bounded by the total. -/
theorem partial_le_total {f : ℕ → ℕ → ℝ} {i0 i c : ℕ} (hf : ∀ i c, i < n → c < n → 0 ≤ f i c)
    (h0 : i0 ≤ i) (hi : i < n) (hc : c < n) :
    (∑ i' ∈ Finset.Ico i0 i, ∑ c' ∈ Finset.range n, f i' c') + ∑ c' ∈ Finset.range (c + 1), f i c'
      ≤ ∑ i' ∈ Finset.Ico i0 n, ∑ c' ∈ Finset.range n, f i' c' := by
  rw [← Finset.sum_Ico_consecutive _ h0 hi.le, Finset.sum_eq_sum_Ico_succ_bot hi]
  have h1 : ∑ c' ∈ Finset.range (c + 1), f i c' ≤ ∑ c' ∈ Finset.range n, f i c' :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : c + 1 ≤ n))
      fun x hx _ => hf i x hi (Finset.mem_range.1 hx)
  have h2 : 0 ≤ ∑ i' ∈ Finset.Ico (i + 1) n, ∑ c' ∈ Finset.range n, f i' c' :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      hf x y (Finset.mem_Ico.1 hx).2 (Finset.mem_range.1 hy)
  linarith

theorem partial_nonneg {f : ℕ → ℕ → ℝ} {i0 i c : ℕ} (hf : ∀ i c, i < n → c < n → 0 ≤ f i c)
    (hi : i ≤ n) (hc : c ≤ n) (hci : c ≠ 0 → i < n) :
    0 ≤ (∑ i' ∈ Finset.Ico i0 i, ∑ c' ∈ Finset.range n, f i' c') +
      ∑ c' ∈ Finset.range c, f i c' := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      hf x y (by have := Finset.mem_Ico.1 hx; omega) (Finset.mem_range.1 hy)
  · exact Finset.sum_nonneg fun y hy => hf i y (hci (by have := Finset.mem_range.1 hy; omega))
      (by have := Finset.mem_range.1 hy; omega)

end model

/-! ## Frames -/

/-- Frame of `gen κ d`: pointer registers of levels `≤ κ` (except the scratch `Q`) and above
`κ + d`, and real registers other than `TMP` and the products of levels `κ+1..κ+d`. -/
def Fr (pb rb κ d : ℕ) (σ y : St) : Prop :=
  (∀ p, p ≠ preg pb 0 8 → (p < pb + 12 * (κ + 1) ∨ pb + 12 * (κ + d + 1) ≤ p) →
    y.ptrs p = σ.ptrs p) ∧
  (∀ r, r ≠ rb → (r < rb + 2 + κ ∨ rb + 2 + κ + d ≤ r) → y.regs r = σ.regs r)

theorem Fr.refl (pb rb κ d : ℕ) (σ : St) : Fr pb rb κ d σ σ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Fr.trans {pb rb κ d : ℕ} {σ y z : St} (h1 : Fr pb rb κ d σ y) (h2 : Fr pb rb κ d y z) :
    Fr pb rb κ d σ z :=
  ⟨fun p h h' => (h2.1 p h h').trans (h1.1 p h h'), fun r h h' => (h2.2 r h h').trans (h1.2 r h h')⟩

/-- The child's frame implies the parent's. -/
theorem Fr.child {pb rb κ d : ℕ} {σ y : St} (h : Fr pb rb (κ + 1) d σ y) : Fr pb rb κ (d + 1) σ y :=
  ⟨fun p h1 h2 => h.1 p h1 (by omega), fun r h1 h2 => h.2 r h1 (by omega)⟩

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_adv =====
section

/-!
# RAMEVAL: pointer-advance loop and `initK`
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- `while ptrs qT < ptrs qN: (qA -= s; qT += 1)`. -/
def advance (qN qT qA s : ℕ) : Stmt := whilePgt qN qT (seq (pdecs qA s) (op (.pinc qT)))

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem advance_spec {qN qT qA s : ℕ} (h1 : qN ≠ qT) (h2 : qN ≠ qA) (h3 : qT ≠ qA) {σ : St}
    (hσ : RegBound okR okP σ) (N0 : ℕ) (hgap : σ.ptrs qN = σ.ptrs qT + N0)
    (hokA : ∀ u : ℕ, u ≤ N0 * s → okP (σ.ptrs qA - u))
    (hokT : ∀ u : ℕ, u ≤ N0 → okP (σ.ptrs qT + u)) :
    ∃ y t, Exec (RegBound okR okP) (advance qN qT qA s) σ y t ∧ t ≤ N0 * (s + 3) + 1 ∧
      y.regs = σ.regs ∧ y.mem = σ.mem ∧
      y.ptrs = update (update σ.ptrs qA (σ.ptrs qA - (N0 * s : ℕ))) qT (σ.ptrs qT + N0) := by
  let I : ℕ → St → Prop := fun j x => x.regs = σ.regs ∧ x.mem = σ.mem ∧
    x.ptrs = update (update σ.ptrs qA (σ.ptrs qA - (j * s : ℕ))) qT (σ.ptrs qT + j) ∧
    RegBound okR okP x
  have := whilePgt_count (G := RegBound okR okP) (q := qN) (q' := qT)
    (body := seq (pdecs qA s) (op (.pinc qT))) N0 (s + 1) I
    (by
      rintro j hj x ⟨hr, hm, hp, hb⟩
      have hxN : x.ptrs qN = σ.ptrs qN := by rw [hp, update_of_ne h1, update_of_ne h2]
      have hxT : x.ptrs qT = σ.ptrs qT + j := by rw [hp, update_self]
      have hxA : x.ptrs qA = σ.ptrs qA - (j * s : ℕ) := by
        rw [hp, update_of_ne (Ne.symm h3), update_self]
      refine ⟨by rw [hxN, hxT, hgap]; push_cast; omega, ?_⟩
      have e1 := exec_pdecs (q := qA) (k := s) hb (fun u hu => by
        rw [hxA]
        have := hokA (j * s + u) (by nlinarith)
        convert this using 1; push_cast; ring)
      set x1 : St := ⟨x.regs, update x.ptrs qA (x.ptrs qA - s), x.mem⟩
      have hb1 : RegBound okR okP x1 := e1.finish
      have e2 := exec_opw (isStraight_pinc qT) hb1 (by
        simp only [wok_pinc, x1]; rw [update_of_ne h3, hxT]
        have := hokT (j + 1) (by omega); convert this using 1; push_cast; ring)
      refine ⟨_, s + 1, .seq e1 e2, ⟨by simp [x1, hr], by simp [x1, hm], ?_, regBound_opEff hb1
        (by simp only [wok_pinc, x1]; rw [update_of_ne h3, hxT]
            have := hokT (j + 1) (by omega); convert this using 1; push_cast; ring)⟩, le_rfl⟩
      simp only [opEff_pinc, x1]
      rw [update_of_ne h3, hxT, hxA, hp]
      funext p
      by_cases hpT : p = qT
      · subst hpT; simp; ring
      · by_cases hpA : p = qA
        · subst hpA; simp [update_of_ne h3, update_of_ne (Ne.symm h3)]; push_cast; ring
        · simp [update_of_ne hpT, update_of_ne hpA])
    (by
      rintro x ⟨hr, hm, hp, hb⟩
      refine ⟨?_, hb⟩
      rw [hp, update_of_ne h1, update_of_ne h2, update_self, hgap])
    σ ⟨rfl, rfl, by simp, hσ⟩
  obtain ⟨y, t, e, ⟨hr, hm, hp, -⟩, ht⟩ := this
  exact ⟨y, t, e, by nlinarith, hr, hm, hp⟩

variable {pb rb kC kM kDM m o n : ℕ} {wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ}

theorem initK_spec (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) {κ : ℕ} {ii cc : ℕ → ℤ}
    {σ : St} (hσ : RegBound okR okP σ) (hN : σ.ptrs (preg pb 0 6) = n)
    (hI : σ.ptrs (preg pb κ 0) = ii κ) (hC : σ.ptrs (preg pb κ 1) = cc κ)
    (hA : σ.ptrs (preg pb κ 2) = addr kC (ii κ * n + cc κ))
    (hDR : σ.ptrs (preg pb κ 3) = addr kDM (ii κ * m + o))
    (hr : -1 ≤ ii κ ∧ ii κ < n ∧ 0 ≤ cc κ ∧ cc κ ≤ n) :
    ∃ σA t, Exec (RegBound okR okP) (initK pb m κ) σ σA t ∧ t ≤ 64 * m + 67 * n + 6 ∧
      σA.regs = σ.regs ∧ σA.mem = σ.mem ∧
      σA.ptrs (preg pb (κ + 1) 0) = ii κ + 1 ∧
      σA.ptrs (preg pb (κ + 1) 2) = addr kC ((ii κ + 1) * n) ∧
      σA.ptrs (preg pb (κ + 1) 3) = addr kDM ((ii κ + 1) * m + o) ∧
      (∀ p, p ≠ preg pb (κ + 1) 0 → p ≠ preg pb (κ + 1) 2 → p ≠ preg pb (κ + 1) 3 →
        p ≠ preg pb (κ + 1) 5 → σA.ptrs p = σ.ptrs p) ∧ RegBound okR okP σA := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
  have hkC := env.hkC; have hkDM := env.hkDM; have ho := env.ho
  have hn0 : (0 : ℤ) ≤ n := by positivity
  set L := [RAMInstr.pcopy (preg pb (κ + 1) 0) (preg pb κ 0), .pinc (preg pb (κ + 1) 0),
      .pcopy (preg pb (κ + 1) 2) (preg pb κ 2), .pcopy (preg pb (κ + 1) 5) (preg pb κ 1),
      .pcopy (preg pb (κ + 1) 3) (preg pb κ 3)]
  have hB : BOK okR okP L σ := by
    simp only [L, BOK_cons, BOK_nil, isStraight_pcopy', isStraight_pinc', wok_pcopy, wok_pinc,
      opEff_pcopy, true_and, and_true]
    (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hI]; exact env.okP_cnt _ (by omega) (by omega)
  have e1 := exec_blk L hσ hB
  set s1 := runB L σ
  have hs1 : s1.regs = σ.regs ∧ s1.mem = σ.mem ∧ s1.ptrs (preg pb (κ + 1) 0) = ii κ + 1 ∧
      s1.ptrs (preg pb (κ + 1) 2) = σ.ptrs (preg pb κ 2) ∧
      s1.ptrs (preg pb (κ + 1) 5) = cc κ ∧ s1.ptrs (preg pb (κ + 1) 3) = σ.ptrs (preg pb κ 3) ∧
      (∀ p, p ≠ preg pb (κ + 1) 0 → p ≠ preg pb (κ + 1) 2 → p ≠ preg pb (κ + 1) 3 →
        p ≠ preg pb (κ + 1) 5 → s1.ptrs p = σ.ptrs p) := by
    simp only [s1, L, runB_cons, runB_nil, opEff_pcopy, opEff_pinc]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hI]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hC]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
    · intro p h0 h2 h3 h5
      rw [update_of_ne h3, update_of_ne h5, update_of_ne h2, update_of_ne h0, update_of_ne h0]
  obtain ⟨hs1r, hs1m, hs1I, hs1A, hs1T, hs1D, hs1p⟩ := hs1
  have e2 := exec_pdecs (q := preg pb (κ + 1) 3) (k := 64 * m) e1.finish (fun u hu => by
    rw [hs1D, hDR]
    exact env.okP_addr hkDM _ _ (by nlinarith) (by nlinarith) (by omega) (by push_cast; omega))
  set s2 : St := ⟨s1.regs, update s1.ptrs (preg pb (κ + 1) 3) (s1.ptrs (preg pb (κ + 1) 3) - (64 * m : ℕ)),
    s1.mem⟩
  have hs2 := e2.finish
  obtain ⟨cn, hcn⟩ : ∃ cn : ℕ, (cn : ℤ) = n - cc κ := ⟨(n - cc κ).toNat, by omega⟩
  obtain ⟨y, t3, e3, ht3, hy1, hy2, hy3⟩ := advance_spec (okR := okR) (okP := okP)
    (qN := preg pb 0 6) (qT := preg pb (κ + 1) 5) (qA := preg pb (κ + 1) 2) (s := 64)
    (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    hs2 cn (by
      simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1T, hs1p _ (by simp only [preg]; omega) (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega), hN]; omega)
    (fun u hu => by
      simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1A, hA]
      have hu' : (u : ℤ) ≤ cn * 64 := by exact_mod_cast hu
      have : addr kC (ii κ * n + cc κ) - u = addr kC (ii κ * n + cc κ) - 0 - u := by ring
      rw [show addr kC (ii κ * n + cc κ) - (u : ℤ) = addr kC (ii κ * n + cc κ + u / 64) - (u % 64 : ℤ)
        by simp only [addr]; omega]
      apply env.okP_addr (by omega)
      · have : (0 : ℤ) ≤ u / 64 := by positivity
        nlinarith
      · have : (u : ℤ) / 64 ≤ cn := by omega
        nlinarith
      · omega
      · omega)
    (fun u hu => by
      simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1T]; exact env.okP_cnt _ (by omega) (by omega))
  refine ⟨y, 5 + (64 * m + (t3 + 0)), .seq e1 (.seq e2 (.seq e3 (.skip e3.finish))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, e3.finish⟩
  · have : cn ≤ n := by omega
    have : cn * (64 + 3) ≤ n * 67 := Nat.mul_le_mul_right _ this
    omega
  · rw [hy1]; exact hs1r
  · rw [hy2]; exact hs1m
  · rw [hy3]; simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hs1I
  · rw [hy3]; simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1A, hA]; simp only [addr]; push_cast; rw [hcn]; ring
  · rw [hy3]; simp only [s2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1D, hDR]; simp only [addr]; push_cast; ring
  · intro p h0 h2 h3 h5
    rw [hy3]; simp only [s2]; rw [update_of_ne h5, update_of_ne h2, update_of_ne h3]
    exact hs1p p h0 h2 h3 h5

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_col =====
section

/-!
# RAMEVAL: one iteration of the column loop
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Context of the inductive step `gen κ (d+1)`. -/
structure Ctx (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kM kDM m o n : ℕ)
    (Cf wf : ℕ → ℕ → ℝ) (E Ew : ℕ) (wmax Vmax : ℝ) (d κ : ℕ) (ii cc : ℕ → ℤ) (π : ℝ)
    (σ : St) : Prop where
  env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax
  ih : GenSpec okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d
  hκ : κ + (d + 1) ≤ m
  pre : Pre okR okP pb rb kC kDM m o n Cf wf Ew wmax κ ii cc π σ
  hmem : ∀ a ∈ Rset n m o kM kDM, 0 ≤ σ.mem a ∧ IsDy E (σ.mem a) ∧
    σ.mem a + π * contrib n m o kM kDM Cf wf (d + 1) κ ii cc a ≤ Vmax

/-- Pointers of level `κ+1` at row `i`, column `c`. -/
def PtrAt (pb kC kDM m o n κ i c : ℕ) (y : St) : Prop :=
  y.ptrs (preg pb (κ + 1) 0) = i ∧ y.ptrs (preg pb (κ + 1) 1) = c ∧
  y.ptrs (preg pb (κ + 1) 2) = addr kC (i * n + c) ∧
  y.ptrs (preg pb (κ + 1) 3) = addr kDM (i * m + o) ∧
  y.ptrs (preg pb (κ + 1) 4) = addr kDM ((n + c) * m + o)

/-- Partial sum of the summands before row `i`, column `c`. -/
noncomputable def Spart (n m o kM kDM : ℕ) (Cf wf : ℕ → ℕ → ℝ) (d κ : ℕ) (ii cc : ℕ → ℤ)
    (i c : ℕ) (a : ℤ) : ℝ :=
  (∑ i' ∈ Finset.Ico (ii κ + 1).toNat i, ∑ c' ∈ Finset.range n,
    term n m o kM kDM Cf wf d κ ii cc i' c' a) +
  ∑ c' ∈ Finset.range c, term n m o kM kDM Cf wf d κ ii cc i c' a

/-- Column-loop invariant. -/
def Kinv (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kM kDM m o n : ℕ) (Cf wf : ℕ → ℕ → ℝ)
    (d κ : ℕ) (ii cc : ℕ → ℤ) (π : ℝ) (σ : St) (i c : ℕ) (y : St) : Prop :=
  Fr pb rb κ (d + 1) σ y ∧ RegBound okR okP y ∧ PtrAt pb kC kDM m o n κ i c y ∧
  y.mem = fun a => σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i c a

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kM kDM m o n : ℕ}
  {Cf wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ} {d κ : ℕ} {ii cc : ℕ → ℤ} {π : ℝ} {σ : St}

/-- Pointer registers of levels `≤ κ` and globals are those of `σ`. -/
theorem Fr.low {d : ℕ} {y : St} (h : Fr pb rb κ d σ y) (l f : ℕ) (hl : l ≤ κ) (hf : f < 12)
    (hq : ¬ (l = 0 ∧ f = 8)) : y.ptrs (preg pb l f) = σ.ptrs (preg pb l f) :=
  h.1 _ (by simp only [preg]; omega) (by simp only [preg]; omega)

theorem Spart_succ (i c : ℕ) (a : ℤ) :
    Spart n m o kM kDM Cf wf d κ ii cc i (c + 1) a =
      Spart n m o kM kDM Cf wf d κ ii cc i c a + term n m o kM kDM Cf wf d κ ii cc i c a := by
  simp only [Spart, Finset.sum_range_succ]; ring

theorem Spart_row (i : ℕ) (hi : (ii κ + 1).toNat ≤ i) (a : ℤ) :
    Spart n m o kM kDM Cf wf d κ ii cc i n a = Spart n m o kM kDM Cf wf d κ ii cc (i + 1) 0 a := by
  simp only [Spart, Finset.sum_range_zero, add_zero]
  rw [Finset.sum_Ico_succ_top hi]

/-- The partial sums vanish outside `Rset`. -/
theorem Spart_zero (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (hi : i ≤ n) (hc : c ≤ n) (hci : c ≠ 0 → i < n) {a : ℤ}
    (ha : a ∉ Rset n m o kM kDM) : Spart n m o kM kDM Cf wf d κ ii cc i c a = 0 := by
  have ht : ∀ i' c', i' < n → c' < n → term n m o kM kDM Cf wf d κ ii cc i' c' a = 0 :=
    fun i' c' h1 h2 => by_contra fun h => ha (term_support h1 h2 X.pre.rng1 h)
  simp only [Spart]
  rw [Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      ht x y (by have := Finset.mem_Ico.1 hx; omega) (Finset.mem_range.1 hy),
    Finset.sum_eq_zero fun y hy => ht i y (hci (by have := Finset.mem_range.1 hy; omega))
      (by have := Finset.mem_range.1 hy; omega)]
  simp

theorem Spart_nonneg (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (hi : i ≤ n) (hc : c ≤ n) (hci : c ≠ 0 → i < n) (a : ℤ) :
    0 ≤ Spart n m o kM kDM Cf wf d κ ii cc i c a :=
  partial_nonneg (fun i c hi hc => term_nonneg (fun i c hi hc => (X.env.hw i c hi hc).1) hi hc a)
    hi hc hci

theorem Spart_le (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (h0 : (ii κ + 1).toNat ≤ i) (hi : i < n) (hc : c < n) (a : ℤ) :
    Spart n m o kM kDM Cf wf d κ ii cc i (c + 1) a ≤
      contrib n m o kM kDM Cf wf (d + 1) κ ii cc a := by
  rw [contrib_succ]
  exact partial_le_total (fun i c hi hc => term_nonneg (fun i c hi hc => (X.env.hw i c hi hc).1)
    hi hc a) h0 hi hc

theorem Spart_dy (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (hi : i ≤ n) (hc : c ≤ n) (hci : c ≠ 0 → i < n) (a : ℤ) :
    IsDy ((d + 1) * Ew) (Spart n m o kM kDM Cf wf d κ ii cc i c a) := by
  have ht : ∀ i' c', i' < n → c' < n →
      IsDy ((d + 1) * Ew) (term n m o kM kDM Cf wf d κ ii cc i' c' a) := by
    intro i' c' h1 h2
    simp only [term]
    split_ifs with h
    · have := (X.env.hw i' c' h1 h2).2.2.mul (contrib_dy (Cf := Cf) (n := n) (m := m)
          (o := o) (kM := kM) (kDM := kDM) (fun i c hi hc => (X.env.hw i c hi hc).2.2) d (κ + 1)
          (update ii (κ + 1) i') (update cc (κ + 1) c') a)
      convert this using 1; ring
    · exact IsDy.zero _
  simp only [Spart]
  exact (IsDy.sum _ fun x hx => IsDy.sum _ fun y hy => ht x y
      (by have := Finset.mem_Ico.1 hx; omega) (Finset.mem_range.1 hy)).add
    (IsDy.sum _ fun y hy => ht i y (hci (by have := Finset.mem_range.1 hy; omega))
      (by have := Finset.mem_range.1 hy; omega))

/-- A state change touching only level-`κ+1` pointer registers is within the frame. -/
theorem Fr.level {D : ℕ} {z y : St} (hD : 1 ≤ D) (hr : y.regs = z.regs)
    (hp : ∀ p, (p < pb + 12 * (κ + 1) ∨ pb + 12 * (κ + 2) ≤ p) → y.ptrs p = z.ptrs p) :
    Fr pb rb κ D z y :=
  ⟨fun p _ h => hp p (by omega), fun r _ _ => by rw [hr]⟩

/-- The tail of the column body: advance `A`, `DC` and the column index. -/
theorem col_tail (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (hi : i < n) (hc : c < n) {z : St} (hF : Fr pb rb κ (d + 1) σ z)
    (hb : RegBound okR okP z) (hp : PtrAt pb kC kDM m o n κ i c z) :
    ∃ y, Exec (RegBound okR okP) (seqs [pdecs (preg pb (κ + 1) 2) 64,
      pdecs (preg pb (κ + 1) 4) (64 * m), op (.pinc (preg pb (κ + 1) 1))]) z y
      (64 + (64 * m + (1 + 0))) ∧
      Fr pb rb κ (d + 1) σ y ∧ RegBound okR okP y ∧ PtrAt pb kC kDM m o n κ i (c + 1) y ∧
      y.mem = z.mem := by
  obtain ⟨hI, hC, hA, hDR, hDC⟩ := hp
  have env := X.env
  have hkC := env.hkC; have hkDM := env.hkDM; have ho := env.ho
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hi' : (i : ℤ) < n := by exact_mod_cast hi
  have hc' : (c : ℤ) < n := by exact_mod_cast hc
  have e1 := exec_pdecs (q := preg pb (κ + 1) 2) (k := 64) hb (fun u hu => by
    rw [hA]
    exact env.okP_addr (by omega) _ _ (by nlinarith) (by nlinarith) (by positivity)
      (by push_cast; omega))
  set z1 : St := ⟨z.regs, update z.ptrs (preg pb (κ + 1) 2) (z.ptrs (preg pb (κ + 1) 2) - (64 : ℕ)),
    z.mem⟩
  have e2 := exec_pdecs (q := preg pb (κ + 1) 4) (k := 64 * m) e1.finish (fun u hu => by
    simp only [z1]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hDC]
    exact env.okP_addr hkDM _ _ (by nlinarith) (by nlinarith) (by positivity)
      (by push_cast; omega))
  set z2 : St := ⟨z1.regs, update z1.ptrs (preg pb (κ + 1) 4) (z1.ptrs (preg pb (κ + 1) 4) - (64 * m : ℕ)),
    z1.mem⟩
  have e3 := exec_opw (isStraight_pinc (preg pb (κ + 1) 1)) e2.finish (by
    simp only [wok_pinc, z2, z1]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hC]; exact env.okP_cnt _ (by omega) (by omega))
  refine ⟨_, .seq e1 (.seq e2 (.seq e3 (.skip e3.finish))), ?_, e3.finish, ?_, rfl⟩
  · refine hF.trans (Fr.level (by omega) rfl fun p hp => ?_)
    simp only [opEff_pinc, z2, z1]
    rw [update_of_ne (by simp only [preg]; omega), update_of_ne (by simp only [preg]; omega),
      update_of_ne (by simp only [preg]; omega)]
  · simp only [PtrAt, opEff_pinc, z2, z1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hI]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hC]; push_cast; ring
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hA]; simp only [addr]; push_cast; ring
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hDR]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hDC]; simp only [addr]; push_cast; ring

theorem not_mem_Rset_C (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    (idx : ℤ) : addr kC idx ∉ Rset n m o kM kDM ∧ addr (kC + 1) idx ∉ Rset n m o kM kDM := by
  have env := X.env
  have h1 := env.hkC; have h2 := env.hkM; have h3 := env.hkDM
  have h4 := env.hM1; have h5 := env.hM2; have h6 := env.hD1; have h7 := env.hD2
  constructor <;> rintro (h | ⟨z, -, -, h⟩) <;>
    first
    | exact absurd ((addr_inj (by omega) (by omega)).1 h).1 (by omega)

/-- Memory of the C and w arrays is untouched by the partial sums. -/
theorem mem_C_w (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (hi : i ≤ n) (hc : c ≤ n) (hci : c ≠ 0 → i < n) {y : St}
    (hy : y.mem = fun a => σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i c a) (idx : ℤ) :
    y.mem (addr kC idx) = σ.mem (addr kC idx) ∧ y.mem (addr (kC + 1) idx) = σ.mem (addr (kC + 1) idx) := by
  rw [hy]
  obtain ⟨h1, h2⟩ := not_mem_Rset_C X idx
  simp only [Spart_zero X hi hc hci h1, Spart_zero X hi hc hci h2, mul_zero, add_zero, and_self]

/-- The guarded part of the column body. -/
theorem col_guard (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (h0 : (ii κ + 1).toNat ≤ i) (hi : i < n) (hc : c < n) {y : St}
    (hK : Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i c y) :
    ∃ z t, Exec (RegBound okR okP) (guardG pb (κ + 1) κ (seq (op (.load rb (preg pb (κ + 1) 2)))
      (ifle rb skip (seq (blk [.pdec (preg pb (κ + 1) 2), .load rb (preg pb (κ + 1) 2),
        .pinc (preg pb (κ + 1) 2), .mul (rP rb (κ + 1)) (rP rb κ) rb])
        (gen pb rb kM m o (κ + 1) d))))) y z t ∧ t ≤ costG n m d + 3 * m + 7 ∧
      Fr pb rb κ (d + 1) σ z ∧ RegBound okR okP z ∧ PtrAt pb kC kDM m o n κ i c z ∧
      z.mem = fun a => σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i (c + 1) a := by
  obtain ⟨hF, hb, hp, hm⟩ := hK
  have hp' := hp
  obtain ⟨hI, hC, hA, hDR, hDC⟩ := hp
  have env := X.env
  have pre := X.pre
  have hκm := X.hκ
  have hkC := env.hkC; have hkDM := env.hkDM; have ho := env.ho
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hi' : (i : ℤ) < n := by exact_mod_cast hi
  have hc' : (c : ℤ) < n := by exact_mod_cast hc
  have hCw := mem_C_w X hi.le hc.le (fun _ => hi) hm
  -- level ≤ κ column pointers
  have hcol : ∀ l, l ≤ κ → y.ptrs (preg pb l 1) = cc l := fun l hl => by
    rw [hF.low l 1 hl (by omega) (by omega)]; exact (pre.lev l hl).2.1
  by_cases hfr : Fresh κ cc c
  swap
  · -- stale column: nothing happens
    have hex : ∃ l', 1 ≤ l' ∧ l' ≤ κ ∧ y.ptrs (preg pb l' 1) = y.ptrs (preg pb (κ + 1) 1) := by
      simp only [Fresh, not_forall, not_not] at hfr
      obtain ⟨l, h1, h2, h3⟩ := hfr
      exact ⟨l, h1, h2, by rw [hcol l h2, hC, h3]⟩
    obtain ⟨t, e, ht⟩ := guardG_stale pb (κ + 1) _ hb κ hex
    refine ⟨y, t, e, by omega, hF, hb, hp', ?_⟩
    rw [hm]; funext a; rw [Spart_succ, term_neg (fun h => hfr h.1)]; ring
  -- fresh column
  have hfresh : ∀ l', 1 ≤ l' → l' ≤ κ → y.ptrs (preg pb l' 1) ≠ y.ptrs (preg pb (κ + 1) 1) :=
    fun l' h1 h2 => by rw [hcol l' h2, hC]; exact hfr l' h1 h2
  have eL := exec_opw (isStraight_load rb (preg pb (κ + 1) 2)) hb (by simp)
  set yL := opEff (.load rb (preg pb (κ + 1) 2)) y
  have hyL : yL.regs rb = Cf i c := by
    simp only [yL, opEff_load, update_self, hA]
    rw [hCw (i * n + c) |>.1]; exact_mod_cast pre.Cmem i c hi hc
  have hbL : RegBound okR okP yL := eL.finish
  have hFL : Fr pb rb κ (d + 1) σ yL :=
    hF.trans ⟨fun p _ _ => rfl, fun r hr _ => by simp [yL, update_of_ne hr]⟩
  by_cases hpos : 0 < Cf i c
  swap
  · have eI : Exec (RegBound okR okP) (ifle rb skip (seq (blk [.pdec (preg pb (κ + 1) 2), .load rb (preg pb (κ + 1) 2),
        .pinc (preg pb (κ + 1) 2), .mul (rP rb (κ + 1)) (rP rb κ) rb])
        (gen pb rb kM m o (κ + 1) d))) yL yL (0 + 1) :=
      .ifleT (by rw [hyL]; exact_mod_cast not_lt.1 hpos) (.skip hbL)
    obtain ⟨t, e, ht⟩ := guardG_fresh pb (κ + 1) _ (Exec.seq eL eI) κ hfresh
    refine ⟨yL, t, e, by omega, hFL, hbL, hp', ?_⟩
    simp only [yL, opEff_load]; rw [hm]; funext a
    rw [Spart_succ, term_neg (fun h => hpos h.2)]; ring
  -- positive entry: compute the product and recurse
  have hw := env.hw i c hi hc
  have hπ : yL.regs (rP rb κ) = π := by
    simp only [yL, opEff_load]; rw [update_of_ne (by simp only [rP]; omega)]
    rw [hF.2 _ (by simp only [rP]; omega) (by simp only [rP]; omega)]; exact pre.P
  have hwv : yL.mem (addr kC (i * n + c) - 1) = wf i c := by
    have : addr kC (i * n + c) - 1 = addr (kC + 1) (i * n + c) := by simp only [addr]; push_cast; ring
    simp only [yL, opEff_load]; rw [this, (hCw _).2]; exact_mod_cast pre.wmem i c hi hc
  have hpw0 : 0 ≤ π * wf i c := mul_nonneg pre.π0 hw.1
  have hpw1 : π * wf i c ≤ wmax ^ (κ + 1) := by
    rw [pow_succ]; exact mul_le_mul pre.π1 hw.2.1 hw.1 (pow_nonneg (by linarith [env.hwmax]) _)
  have hpwd : IsDy ((κ + 1) * Ew) (π * wf i c) := by
    have := pre.πd.mul hw.2.2; convert this using 1; ring
  have hκE : (κ + 1) * Ew ≤ E := le_trans (Nat.mul_le_mul_right _ (by omega)) env.hE
  have hpwV : π * wf i c ≤ Vmax := by
    refine hpw1.trans (le_trans (pow_le_pow_right₀ env.hwmax (by omega)) env.hV)
  set L4 := [RAMInstr.pdec (preg pb (κ + 1) 2), .load rb (preg pb (κ + 1) 2),
    .pinc (preg pb (κ + 1) 2), .mul (rP rb (κ + 1)) (rP rb κ) rb]
  have hAL : yL.ptrs (preg pb (κ + 1) 2) = addr kC (i * n + c) := hA
  have hB4 : BOK okR okP L4 yL := by
    simp only [L4, BOK_cons, BOK_nil, isStraight_pdec', isStraight_load', isStraight_pinc',
      isStraight_mul', wok_pdec, wok_load, wok_pinc, wok_mul, opEff_pdec, opEff_load, opEff_pinc,
      true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [hAL]
      exact env.okP_addr (by omega) _ _ (by nlinarith) (by nlinarith) (by norm_num) (by omega)
    · simp only [update_self, sub_add_cancel, hAL]
      have := env.okP_addr (k := kC) (by omega) (i * n + c) 0 (by nlinarith) (by nlinarith) le_rfl
        (by omega)
      simpa using this
    · rw [update_of_ne (by simp only [rP]; omega), update_self, update_self, hπ, hAL, hwv]
      exact env.hR _ hpw0 hpwV (hpwd.mono hκE)
  have e4 := exec_blk L4 hbL hB4
  set y2 := runB L4 yL
  have hy2m : y2.mem = y.mem := rfl
  have hy2p : y2.ptrs = y.ptrs := by
    simp only [y2, L4, runB_cons, runB_nil, opEff_pdec, opEff_load, opEff_pinc, opEff_mul, yL]
    simp only [update_self, update_idem, sub_add_cancel, update_eq_self]
  have hy2P : y2.regs (rP rb (κ + 1)) = π * wf i c := by
    simp only [y2, L4, runB_cons, runB_nil, opEff_pdec, opEff_load, opEff_pinc, opEff_mul]
    rw [update_self, update_of_ne (by simp only [rP]; omega), update_self, update_self, hπ, hAL, hwv]
  have hy2r : ∀ r, r ≠ rb → r ≠ rP rb (κ + 1) → y2.regs r = y.regs r := by
    intro r h1 h2
    simp only [y2, L4, runB_cons, runB_nil, opEff_pdec, opEff_load, opEff_pinc, opEff_mul, yL]
    rw [update_of_ne h2, update_of_ne h1, update_of_ne h1]
  have hb2 : RegBound okR okP y2 := e4.finish
  have hF2 : Fr pb rb κ (d + 1) σ y2 := hF.trans ⟨fun p _ _ => by rw [hy2p],
    fun r h1 h2 => hy2r r h1 (by simp only [rP]; omega)⟩
  -- precondition of the child
  have hlow : ∀ l f, l ≤ κ → f < 12 → ¬ (l = 0 ∧ f = 8) → y2.ptrs (preg pb l f) = σ.ptrs (preg pb l f) :=
    fun l f hl hf hq => by rw [hy2p]; exact hF.low l f hl hf hq
  have pre2 : Pre okR okP pb rb kC kDM m o n Cf wf Ew wmax (κ + 1) (update ii (κ + 1) i)
      (update cc (κ + 1) c) (π * wf i c) y2 := by
    refine ⟨hb2, ?_, ?_, ?_, ?_, ?_, ?_, hy2P, hpw0, hpw1, hpwd, ?_, ?_⟩
    · rw [hlow 0 6 (by omega) (by omega) (by omega)]; exact pre.N
    · rw [hlow 0 7 (by omega) (by omega) (by omega)]; exact pre.DCB
    · intro l hl
      by_cases hlk : l = κ + 1
      · subst hlk; simp only [update_self]; rw [hy2p]; exact ⟨hI, hC, hA, hDR⟩
      · have hl' : l ≤ κ := by omega
        simp only [update_of_ne hlk]
        rw [hlow l 0 hl' (by omega) (by omega), hlow l 1 hl' (by omega) (by omega),
          hlow l 2 hl' (by omega) (by omega), hlow l 3 hl' (by omega) (by omega)]
        exact pre.lev l hl'
    · intro l h1 hl
      by_cases hlk : l = κ + 1
      · subst hlk; simp only [update_self]; rw [hy2p]; exact hDC
      · have hl' : l ≤ κ := by omega
        simp only [update_of_ne hlk]
        rw [hlow l 4 hl' (by omega) (by omega)]; exact pre.dc l h1 hl'
    · intro l hl
      by_cases hlk : l = κ + 1
      · subst hlk; simp only [update_self]; omega
      · simp only [update_of_ne hlk]; exact pre.rng l (by omega)
    · intro l h1 hl
      by_cases hlk : l = κ + 1
      · subst hlk; simp only [update_self]; omega
      · simp only [update_of_ne hlk]; exact pre.rng1 l h1 (by omega)
    · intro i' c' hi'' hc''; rw [hy2m, (mem_C_w X hi.le hc.le (fun _ => hi) hm _).1]
      exact pre.Cmem i' c' hi'' hc''
    · intro i' c' hi'' hc''; rw [hy2m, (mem_C_w X hi.le hc.le (fun _ => hi) hm _).2]
      exact pre.wmem i' c' hi'' hc''
  have hmem2 : ∀ a ∈ Rset n m o kM kDM, 0 ≤ y2.mem a ∧ IsDy E (y2.mem a) ∧
      y2.mem a + π * wf i c * contrib n m o kM kDM Cf wf d (κ + 1) (update ii (κ + 1) i)
        (update cc (κ + 1) c) a ≤ Vmax := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := X.hmem a ha
    have hS0 := Spart_nonneg X (i := i) (c := c) hi.le hc.le (fun _ => hi) a
    have hS1 := Spart_le X h0 hi hc a
    have hSd := Spart_dy X (i := i) (c := c) hi.le hc.le (fun _ => hi) a
    rw [hy2m, hm]
    refine ⟨add_nonneg h1 (mul_nonneg pre.π0 hS0), h2.add ((pre.πd.mul hSd).mono ?_), ?_⟩
    · have : κ * Ew + (d + 1) * Ew = (κ + d + 1) * Ew := by ring
      rw [this]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) env.hE
    · have := Spart_succ (n := n) (m := m) (o := o) (kM := kM) (kDM := kDM) (Cf := Cf) (wf := wf)
        (d := d) (κ := κ) (ii := ii) (cc := cc) i c a
      rw [term_pos hfr hpos] at this
      calc σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i c a + π * wf i c *
            contrib n m o kM kDM Cf wf d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a
          = σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i (c + 1) a := by rw [this]; ring
        _ ≤ σ.mem a + π * contrib n m o kM kDM Cf wf (d + 1) κ ii cc a := by
          have := mul_le_mul_of_nonneg_left hS1 pre.π0; linarith
        _ ≤ Vmax := h3
  obtain ⟨z, tc, ec, htc, hzm, hzp, hzr⟩ := X.ih (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c)
    (π * wf i c) y2 (by omega) pre2 hmem2
  have eI : Exec (RegBound okR okP) (ifle rb skip (seq (blk [.pdec (preg pb (κ + 1) 2), .load rb (preg pb (κ + 1) 2),
        .pinc (preg pb (κ + 1) 2), .mul (rP rb (κ + 1)) (rP rb κ) rb])
        (gen pb rb kM m o (κ + 1) d))) yL z (4 + tc + 2) :=
    .ifleF (by rw [hyL]; exact_mod_cast not_le.2 hpos) (.seq e4 ec)
  obtain ⟨t, e, ht⟩ := guardG_fresh pb (κ + 1) _ (Exec.seq eL eI) κ hfresh
  have hFz : Fr pb rb κ (d + 1) y2 z := Fr.child ⟨hzp, hzr⟩
  refine ⟨z, t, e, by omega, hF2.trans hFz, ec.finish, ?_, ?_⟩
  · have hz : ∀ f, f < 12 → f ≠ 8 → z.ptrs (preg pb (κ + 1) f) = y.ptrs (preg pb (κ + 1) f) :=
      fun f hf _ => by rw [hzp _ (by simp only [preg]; omega) (by simp only [preg]; omega), hy2p]
    exact ⟨by rw [hz 0 (by omega) (by omega)]; exact hI, by rw [hz 1 (by omega) (by omega)]; exact hC,
      by rw [hz 2 (by omega) (by omega)]; exact hA, by rw [hz 3 (by omega) (by omega)]; exact hDR,
      by rw [hz 4 (by omega) (by omega)]; exact hDC⟩
  · rw [hzm, hy2m, hm]; funext a
    rw [Spart_succ, term_pos hfr hpos]; ring

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_loops =====
section

/-!
# RAMEVAL: column loop, row loop, and the specification of the tree program
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Row-loop invariant. -/
def Rinv (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kM kDM m o n : ℕ) (Cf wf : ℕ → ℕ → ℝ)
    (d κ : ℕ) (ii cc : ℕ → ℤ) (π : ℝ) (σ : St) (i : ℕ) (x : St) : Prop :=
  Fr pb rb κ (d + 1) σ x ∧ RegBound okR okP x ∧ x.ptrs (preg pb (κ + 1) 0) = i ∧
  x.ptrs (preg pb (κ + 1) 2) = addr kC (i * n) ∧ x.ptrs (preg pb (κ + 1) 3) = addr kDM (i * m + o) ∧
  x.mem = fun a => σ.mem a + π * Spart n m o kM kDM Cf wf d κ ii cc i 0 a

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kM kDM m o n : ℕ}
  {Cf wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ} {d κ : ℕ} {ii cc : ℕ → ℤ} {π : ℝ} {σ : St}

theorem colBody_spec (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i c : ℕ} (h0 : (ii κ + 1).toNat ≤ i) (hi : i < n) (hc : c < n) {y : St}
    (hK : Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i c y) :
    ∃ y' t, Exec (RegBound okR okP) (colBody pb rb m κ (gen pb rb kM m o (κ + 1) d)) y y' t ∧
      t ≤ costG n m d + 67 * m + 72 ∧
      Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i (c + 1) y' := by
  obtain ⟨z, t, e, ht, hF, hb, hp, hm⟩ := col_guard X h0 hi hc hK
  obtain ⟨y', e2, hF', hb', hp', hm'⟩ := col_tail X hi hc hF hb hp
  exact ⟨y', _, .seq e e2, by omega, hF', hb', hp', by rw [hm', hm]⟩

theorem colLoop_spec (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i : ℕ} (h0 : (ii κ + 1).toNat ≤ i) (hi : i < n) {y : St}
    (hK : Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i 0 y) :
    ∃ y' t, Exec (RegBound okR okP) (whilePgt (preg pb 0 6) (preg pb (κ + 1) 1)
      (colBody pb rb m κ (gen pb rb kM m o (κ + 1) d))) y y' t ∧
      t ≤ n * (costG n m d + 67 * m + 74) + 1 ∧
      Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i n y' := by
  have hN : ∀ x, Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i 0 x ∨ True →
      True := fun _ _ => trivial
  have hNv : ∀ c x, Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i c x →
      x.ptrs (preg pb 0 6) = n := fun c x h => by
    rw [h.1.low 0 6 (by omega) (by omega) (by omega)]; exact X.pre.N
  obtain ⟨y', t, e, hK', ht⟩ := whilePgt_count (G := RegBound okR okP) (q := preg pb 0 6)
    (q' := preg pb (κ + 1) 1) (body := colBody pb rb m κ (gen pb rb kM m o (κ + 1) d)) n
    (costG n m d + 67 * m + 72) (fun c x => Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i c x)
    (by
      intro c hc x hx
      refine ⟨by rw [hNv c x hx, hx.2.2.1.2.1]; push_cast; omega, ?_⟩
      obtain ⟨y', t, e, ht, hK'⟩ := colBody_spec X h0 hi hc hx
      exact ⟨y', t, e, hK', ht⟩)
    (fun x hx => ⟨by rw [hNv n x hx, hx.2.2.1.2.1], hx.2.1⟩) y hK
  exact ⟨y', t, e, by nlinarith, hK'⟩

theorem rowBody_spec (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {i : ℕ} (h0 : (ii κ + 1).toNat ≤ i) (hi : i < n) {x : St}
    (hR : Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i x) :
    ∃ x' t, Exec (RegBound okR okP) (rowBody pb rb m κ (gen pb rb kM m o (κ + 1) d)) x x' t ∧
      t ≤ n * (costG n m d + 67 * m + 74) + 64 * m + 4 ∧
      Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ (i + 1) x' := by
  obtain ⟨hF, hb, hI, hA, hDR, hm⟩ := hR
  have env := X.env
  have hkC := env.hkC; have hkDM := env.hkDM; have ho := env.ho
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hi' : (i : ℤ) < n := by exact_mod_cast hi
  have hDCB : x.ptrs (preg pb 0 7) = addr kDM (n * m + o) := by
    rw [hF.low 0 7 (by omega) (by omega) (by omega)]; exact X.pre.DCB
  set L := [RAMInstr.pset (preg pb (κ + 1) 1) 0, .pcopy (preg pb (κ + 1) 4) (preg pb 0 7)]
  have hB : BOK okR okP L x := by
    simp only [L, BOK_cons, BOK_nil, isStraight_pset', isStraight_pcopy', wok_pset, wok_pcopy,
      true_and, and_true]
    exact env.okP_cnt 0 (by omega) (by omega)
  have e1 := exec_blk L hb hB
  set x1 := runB L x
  have hx1 : x1.regs = x.regs ∧ x1.mem = x.mem ∧
      (∀ p, p ≠ preg pb (κ + 1) 1 → p ≠ preg pb (κ + 1) 4 → x1.ptrs p = x.ptrs p) ∧
      x1.ptrs (preg pb (κ + 1) 1) = 0 ∧ x1.ptrs (preg pb (κ + 1) 4) = addr kDM (n * m + o) := by
    simp only [x1, L, runB_cons, runB_nil, opEff_pset, opEff_pcopy]
    refine ⟨trivial, trivial, fun p h1 h4 => ?_, ?_, ?_⟩
    · rw [update_of_ne h4, update_of_ne h1]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hDCB
  obtain ⟨hx1r, hx1m, hx1p, hx1C, hx1D⟩ := hx1
  have hK0 : Kinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i 0 x1 := by
    refine ⟨hF.trans (Fr.level (by omega) hx1r fun p hp => hx1p p (by simp only [preg]; omega)
        (by simp only [preg]; omega)), e1.finish, ?_, by rw [hx1m]; exact hm⟩
    refine ⟨?_, by rw [hx1C]; simp, ?_, ?_, ?_⟩
    · rw [hx1p _ (by simp only [preg]; omega) (by simp only [preg]; omega)]; exact hI
    · rw [hx1p _ (by simp only [preg]; omega) (by simp only [preg]; omega), hA]; simp
    · rw [hx1p _ (by simp only [preg]; omega) (by simp only [preg]; omega)]; exact hDR
    · rw [hx1D]; simp
  obtain ⟨y, t2, e2, ht2, hK⟩ := colLoop_spec X h0 hi hK0
  obtain ⟨hFy, hby, ⟨hyI, hyC, hyA, hyDR, hyDC⟩, hym⟩ := hK
  have e3 := exec_opw (isStraight_pinc (preg pb (κ + 1) 0)) hby (by
    simp only [wok_pinc]; rw [hyI]; exact env.okP_cnt _ (by omega) (by omega))
  set y3 := opEff (.pinc (preg pb (κ + 1) 0)) y
  have e4 := exec_pdecs (q := preg pb (κ + 1) 3) (k := 64 * m) e3.finish (fun u hu => by
    simp only [y3, opEff_pinc]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hyDR]
    exact env.okP_addr hkDM _ _ (by nlinarith) (by nlinarith) (by positivity) (by push_cast; omega))
  refine ⟨_, 2 + (t2 + (1 + (64 * m + 0))), .seq e1 (.seq e2 (.seq e3 (.seq e4 (.skip e4.finish)))),
    by omega, ?_, e4.finish, ?_, ?_, ?_, ?_⟩
  · refine hFy.trans (Fr.level (by omega) rfl fun p hp => ?_)
    simp only [y3, opEff_pinc]
    rw [update_of_ne (by simp only [preg]; omega), update_of_ne (by simp only [preg]; omega)]
  · simp only [y3, opEff_pinc]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hyI]; push_cast; ring
  · simp only [y3, opEff_pinc]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hyA]; simp only [addr]; push_cast; ring
  · simp only [y3, opEff_pinc]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hyDR]; simp only [addr]; push_cast; ring
  · show y.mem = _
    rw [hym]; funext a; rw [Spart_row (n := n) i h0 a]

theorem rowLoop_spec (X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ)
    {x : St} (hR : Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ (ii κ + 1).toNat x) :
    ∃ y t, Exec (RegBound okR okP) (whilePgt (preg pb 0 6) (preg pb (κ + 1) 0)
      (rowBody pb rb m κ (gen pb rb kM m o (κ + 1) d))) x y t ∧
      t ≤ n * (n * (costG n m d + 67 * m + 74) + 64 * m + 6) + 1 ∧
      Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ n y := by
  set i0 := (ii κ + 1).toNat
  have hr := X.pre.rng κ le_rfl
  have hi0 : i0 ≤ n := by simp only [i0]; omega
  have hNv : ∀ i y, Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ i y →
      y.ptrs (preg pb 0 6) = n := fun i y h => by
    rw [h.1.low 0 6 (by omega) (by omega) (by omega)]; exact X.pre.N
  obtain ⟨y, t, e, hR', ht⟩ := whilePgt_count (G := RegBound okR okP) (q := preg pb 0 6)
    (q' := preg pb (κ + 1) 0) (body := rowBody pb rb m κ (gen pb rb kM m o (κ + 1) d)) (n - i0)
    (n * (costG n m d + 67 * m + 74) + 64 * m + 4)
    (fun r x => Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ (i0 + r) x)
    (by
      intro r hr x hx
      refine ⟨by rw [hNv _ x hx, hx.2.2.1]; push_cast; omega, ?_⟩
      obtain ⟨x', t, e, ht, hR'⟩ := rowBody_spec X (i := i0 + r) (by omega) (by omega) hx
      exact ⟨x', t, e, by rwa [← add_assoc], ht⟩)
    (fun x hx => ⟨by rw [hNv _ x hx, hx.2.2.1]; push_cast; omega, hx.2.1⟩) x (by simpa using hR)
  refine ⟨y, t, e, ?_, by rwa [show i0 + (n - i0) = n by omega] at hR'⟩
  have : (n - i0) * (n * (costG n m d + 67 * m + 74) + 64 * m + 4 + 2) ≤
      n * (n * (costG n m d + 67 * m + 74) + 64 * m + 6) := Nat.mul_le_mul (by omega) le_rfl
  omega

theorem genSpec_succ (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax)
    (ih : GenSpec okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d) :
    GenSpec okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax (d + 1) := by
  intro κ ii cc π σ hκ pre hmem
  have X : Ctx okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d κ ii cc π σ :=
    ⟨env, ih, hκ, pre, hmem⟩
  obtain ⟨hIκ, hCκ, hAκ, hDRκ⟩ := pre.lev κ le_rfl
  obtain ⟨σA, t1, e1, ht1, hAr, hAm, hAI, hAA, hAD, hAp, hAb⟩ :=
    initK_spec (pb := pb) env pre.hrb pre.N hIκ hCκ hAκ hDRκ (pre.rng κ le_rfl)
  have hr := pre.rng κ le_rfl
  have hcast : (((ii κ + 1).toNat : ℕ) : ℤ) = ii κ + 1 := by omega
  have hR0 : Rinv okR okP pb rb kC kM kDM m o n Cf wf d κ ii cc π σ (ii κ + 1).toNat σA := by
    refine ⟨Fr.level (by omega) hAr fun p hp => hAp p (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega),
      hAb, by rw [hAI, hcast], by rw [hAA, hcast], by rw [hAD, hcast], ?_⟩
    rw [hAm]; funext a; simp [Spart]
  obtain ⟨y, t2, e2, ht2, hF, hb, -, -, -, hym⟩ := rowLoop_spec X hR0
  refine ⟨y, t1 + t2, .seq e1 e2, ?_, ?_, hF.1, hF.2⟩
  · simp only [costG]; omega
  · rw [hym]; funext a; rw [contrib_succ]; simp [Spart]

theorem genSpec (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) :
    ∀ d, GenSpec okR okP pb rb kC kM kDM m o n Cf wf E Ew wmax Vmax d
  | 0 => genSpec_zero env
  | d + 1 => genSpec_succ env (genSpec env d)

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_fill =====
section

/-!
# RAMEVAL: the zero-fill loop and an upper bound on `contrib`
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- `while ptrs qT < ptrs qN do (mem[ptrs qA] := regs R; qT += 1; qA -= s)`. -/
def fillL (qN qT qA R s : ℕ) : Stmt :=
  whilePgt qN qT (seq (blk [.store qA R, .pinc qT]) (pdecs qA s))

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem fill_spec {qN qT qA R s : ℕ} (h1 : qN ≠ qT) (h2 : qN ≠ qA) (h3 : qT ≠ qA) {σ : St}
    (hσ : RegBound okR okP σ) (n : ℕ) (hN : σ.ptrs qN = n) (hT : σ.ptrs qT = 0)
    (hokA : ∀ u : ℕ, u ≤ n * s → okP (σ.ptrs qA - u))
    (hokT : ∀ u : ℕ, u ≤ n → okP u) :
    ∃ y t, Exec (RegBound okR okP) (fillL qN qT qA R s) σ y t ∧ t ≤ n * (s + 4) + 1 ∧
      y.regs = σ.regs ∧
      y.ptrs = update (update σ.ptrs qA (σ.ptrs qA - (n * s : ℕ))) qT n ∧
      (∀ z < n, y.mem (σ.ptrs qA - (z * s : ℕ)) = σ.regs R) ∧
      (∀ a, (¬ ∃ z < n, a = σ.ptrs qA - (z * s : ℕ)) → y.mem a = σ.mem a) := by
  set A0 := σ.ptrs qA
  let I : ℕ → St → Prop := fun j x => x.regs = σ.regs ∧
    x.ptrs = update (update σ.ptrs qA (A0 - (j * s : ℕ))) qT j ∧ RegBound okR okP x ∧
    (∀ z < j, x.mem (A0 - (z * s : ℕ)) = σ.regs R) ∧
    (∀ a, (¬ ∃ z < j, a = A0 - (z * s : ℕ)) → x.mem a = σ.mem a)
  have := whilePgt_count (G := RegBound okR okP) (q := qN) (q' := qT)
    (body := seq (blk [.store qA R, .pinc qT]) (pdecs qA s)) n (s + 2) I
    (by
      rintro j hj x ⟨hr, hp, hb, hw, ho⟩
      have hxN : x.ptrs qN = n := by rw [hp, update_of_ne h1, update_of_ne h2, hN]
      have hxT : x.ptrs qT = j := by rw [hp, update_self]
      have hxA : x.ptrs qA = A0 - (j * s : ℕ) := by
        rw [hp, update_of_ne (Ne.symm h3), update_self]
      refine ⟨by rw [hxN, hxT]; omega, ?_⟩
      have hB : BOK okR okP [.store qA R, .pinc qT] x := by
        simp only [BOK_cons, BOK_nil, isStraight_store', isStraight_pinc', wok_store, wok_pinc,
          opEff_store, true_and, and_true]
        rw [hxT]; exact_mod_cast hokT (j + 1) (by omega)
      have e1 := exec_blk _ hb hB
      set x1 := runB [.store qA R, .pinc qT] x
      have hx1 : x1.regs = x.regs ∧ x1.ptrs = update x.ptrs qT (j + 1) ∧
          x1.mem = update x.mem (A0 - (j * s : ℕ)) (σ.regs R) := by
        refine ⟨rfl, ?_, ?_⟩
        · simp only [x1, runB_cons, runB_nil, opEff_store, opEff_pinc, hxT]
        · simp only [x1, runB_cons, runB_nil, opEff_store, opEff_pinc, hxA, hr]
      obtain ⟨hx1r, hx1p, hx1m⟩ := hx1
      have e2 := exec_pdecs (q := qA) (k := s) e1.finish (fun u hu => by
        rw [hx1p, update_of_ne (Ne.symm h3), hxA]
        have := hokA (j * s + u) (by nlinarith)
        convert this using 1; push_cast; ring)
      refine ⟨_, _, .seq e1 e2, ⟨?_, ?_, e2.finish, ?_, ?_⟩, by simp only [List.length_cons, List.length_nil]; omega⟩
      · show x1.regs = _; rw [hx1r, hr]
      · show update x1.ptrs qA (x1.ptrs qA - s) = _
        rw [hx1p, hp]; funext p
        by_cases hA : p = qA
        · rw [hA]; simp only [update_self, update_of_ne (Ne.symm h3)]; push_cast; ring
        · by_cases hT : p = qT
          · rw [hT]; simp only [update_self, update_of_ne h3]; push_cast; ring
          · simp only [update_of_ne hA, update_of_ne hT]
      · intro z hz
        show x1.mem _ = _
        rw [hx1m]
        by_cases hzj : A0 - (z * s : ℕ) = A0 - (j * s : ℕ)
        · rw [hzj, update_self]
        · rw [update_of_ne hzj]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hz with h | h
          · exact hw z h
          · subst h; exact absurd rfl hzj
      · intro a ha
        show x1.mem _ = _
        rw [hx1m, update_of_ne (fun h => ha ⟨j, by omega, h⟩)]
        exact ho a (fun ⟨z, hz, h⟩ => ha ⟨z, by omega, h⟩))
    (by
      rintro x ⟨hr, hp, hb, -, -⟩
      refine ⟨?_, hb⟩
      rw [hp, update_of_ne h1, update_of_ne h2, hN, update_self])
    σ ⟨rfl, by
      funext p; simp only [Function.update_apply]
      split_ifs <;> subst_vars <;> simp_all [A0], hσ,
      fun z hz => absurd hz (by omega), fun a _ => rfl⟩
  obtain ⟨y, t, e, ⟨hr, hp, -, hw, ho⟩, ht⟩ := this
  exact ⟨y, t, e, by nlinarith, hr, hp, hw, ho⟩

end

section bound
variable {n m o kM kDM : ℕ} {Cf wf : ℕ → ℕ → ℝ} {wmax : ℝ}

theorem leafList_length (κ : ℕ) (ii cc : ℕ → ℤ) :
    (leafList n m o kM kDM κ ii cc).length = 2 * κ + 1 := by
  simp only [leafList, List.length_cons, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

open Classical in
/-- Crude upper bound for the functional model. -/
theorem contrib_le (hw : ∀ i c, i < n → c < n → 0 ≤ wf i c ∧ wf i c ≤ wmax) (hw1 : 1 ≤ wmax) :
    ∀ d κ ii cc a, contrib n m o kM kDM Cf wf d κ ii cc a ≤
      (((n : ℝ) + 1) ^ 2 * wmax) ^ d * (2 * (κ + d) + 1)
  | 0, κ, ii, cc, a => by
    simp only [contrib, pow_zero, one_mul]
    have := List.count_le_length (a := a) (l := leafList n m o kM kDM κ ii cc)
    rw [leafList_length] at this
    have : ((leafList n m o kM kDM κ ii cc).count a : ℝ) ≤ ((2 * κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; linarith
  | d + 1, κ, ii, cc, a => by
    set X : ℝ := (((n : ℝ) + 1) ^ 2 * wmax) ^ d * (2 * ((κ + 1 : ℕ) + d) + 1)
    have hX0 : 0 ≤ X := by positivity
    have hwX : 0 ≤ wmax * X := by positivity
    simp only [contrib]
    calc ∑ i ∈ Finset.Ico (ii κ + 1).toNat n, ∑ c ∈ Finset.range n,
          (if Fresh κ cc c ∧ 0 < Cf i c then
            wf i c * contrib n m o kM kDM Cf wf d (κ + 1) (update ii (κ + 1) i)
              (update cc (κ + 1) c) a else 0)
        ≤ ∑ i ∈ Finset.Ico (ii κ + 1).toNat n, ∑ c ∈ Finset.range n, wmax * X := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun c hc => ?_
          have hi' := (Finset.mem_Ico.1 hi).2
          have hc' := Finset.mem_range.1 hc
          split_ifs
          · have h1 := contrib_le hw hw1 d (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) a
            have h2 := contrib_nonneg (n := n) (m := m) (o := o) (kM := kM) (kDM := kDM)
              (Cf := Cf) (wf := wf) (fun i c hi hc => (hw i c hi hc).1) d (κ + 1)
              (update ii (κ + 1) i) (update cc (κ + 1) c) a
            obtain ⟨h3, h4⟩ := hw i c hi' hc'
            exact mul_le_mul h4 h1 h2 (by linarith)
          · exact hwX
      _ = ((Finset.Ico (ii κ + 1).toNat n).card : ℝ) * (n * (wmax * X)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n * (wmax * X)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Ico (ii κ + 1).toNat n).card ≤ n := by simp
          exact_mod_cast this
      _ ≤ (((n : ℝ) + 1) ^ 2 * wmax) ^ (d + 1) * (2 * (κ + (d + 1 : ℕ)) + 1) := by
          have hn : (n : ℝ) * n ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          rw [pow_succ]
          have : X = (((n : ℝ) + 1) ^ 2 * wmax) ^ d * (2 * (κ + (d + 1 : ℕ)) + 1) := by
            simp only [X]; push_cast; ring
          have hR : (((n : ℝ) + 1) ^ 2 * wmax) ^ d * (((n : ℝ) + 1) ^ 2 * wmax) *
              (2 * (κ + (d + 1 : ℕ)) + 1) = ((n : ℝ) + 1) ^ 2 * (wmax * X) := by rw [this]; ring
          rw [hR]
          calc (n : ℝ) * (n * (wmax * X)) = (n * n) * (wmax * X) := by ring
            _ ≤ ((n : ℝ) + 1) ^ 2 * (wmax * X) := mul_le_mul_of_nonneg_right hn hwX

end bound

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_stage =====
section

/-!
# RAMEVAL: one stage `j = o + 1` — zero the output cells, set up level 0, run `gen 0 (o+1)`

Level-0 pointer fields used here: `0` (row `-1`), `1` (column `n`), `2`, `3`, `6` (`n`),
`7` (`DCB`), `8` (`Q`), `9` (fill counter), `10` (fill pointer).
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Stage `j = o + 1`: computes `M_j` at `addr kM o` and `DM_j(z)` at `addr kDM (z*m+o)`. -/
def stage (pb rb kC kM kDM m o : ℕ) : Stmt :=
  seqs [blk [.const rb 0, .pset (preg pb 0 8) (addr kM o), .store (preg pb 0 8) rb,
      .pset (preg pb 0 10) (addr kDM o), .pset (preg pb 0 9) 0],
    fillL (preg pb 0 6) (preg pb 0 9) (preg pb 0 10) rb (64 * m),
    blk [.pcopy (preg pb 0 7) (preg pb 0 10), .pset (preg pb 0 9) 0],
    fillL (preg pb 0 6) (preg pb 0 9) (preg pb 0 10) rb (64 * m),
    blk [.pset (preg pb 0 0) (-1), .pcopy (preg pb 0 1) (preg pb 0 6),
      .pset (preg pb 0 2) (addr kC 0), .pset (preg pb 0 3) (addr kDM (-(m : ℤ) + o)),
      .const (rP rb 0) 1],
    gen pb rb kM m o 0 (o + 1)]

/-- Level-0 row prefix `ii 0 = -1`. -/
def ii0 : ℕ → ℤ := fun _ => -1
/-- Level-0 column prefix `cc 0 = n`. -/
def cc0 (n : ℕ) : ℕ → ℤ := fun _ => n

/-- Cost bound of one stage. -/
def costS (n m o : ℕ) : ℕ := costG n m (o + 1) + 2 * (n * (64 * m + 4) + 1) + 12

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kM kDM m o n : ℕ}
  {Cf wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ}

theorem addr_step (k : ℕ) (o : ℤ) (z s : ℕ) (m : ℕ) (hs : s = 64 * m) (A : ℤ) (hA : A = addr k o) :
    A - ((z * s : ℕ) : ℤ) = addr k (z * m + o) := by
  subst hs hA; simp only [addr]; push_cast; ring

theorem stage_spec (env : Env okR okP n m o kC kM kDM wf E Ew wmax Vmax) (hMD : kM ≠ kDM)
    (hV2 : (((n : ℝ) + 1) ^ 2 * wmax) ^ m * (2 * m + 1) ≤ Vmax)
    {σ : St} (hσ : RegBound okR okP σ) (hN : σ.ptrs (preg pb 0 6) = n)
    (hC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hW : ∀ i c, i < n → c < n → σ.mem (addr (kC + 1) (i * n + c)) = wf i c) :
    ∃ y t, Exec (RegBound okR okP) (stage pb rb kC kM kDM m o) σ y t ∧ t ≤ costS n m o ∧
      RegBound okR okP y ∧
      (∀ a ∈ Rset n m o kM kDM,
        y.mem a = contrib n m o kM kDM Cf wf (o + 1) 0 ii0 (cc0 n) a) ∧
      (∀ a, a ∉ Rset n m o kM kDM → y.mem a = σ.mem a) ∧
      (∀ p, (p < pb ∨ pb + 12 * (m + 1) ≤ p ∨ p = preg pb 0 6) → y.ptrs p = σ.ptrs p) ∧
      (∀ r, (r < rb ∨ rb + m + 2 ≤ r) → y.regs r = σ.regs r) := by
  have hkC := env.hkC; have hkM := env.hkM; have hkDM := env.hkDM; have ho := env.ho
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hV0 : 1 ≤ Vmax := le_trans (one_le_pow₀ env.hwmax) env.hV
  have hR0 : okR 0 := env.hR 0 le_rfl (by linarith) (IsDy.zero _)
  have hR1 : okR 1 := env.hR 1 zero_le_one hV0 (IsDy.one _)
  have hP0 : okP 0 := env.okP_cnt 0 (by omega) (by omega)
  have hPM : okP (addr kM o) := by
    simpa using env.okP_addr hkM o 0 (by omega) (by nlinarith) le_rfl (by omega)
  have hPD : okP (addr kDM o) := by
    simpa using env.okP_addr hkDM o 0 (by omega) (by nlinarith) le_rfl (by omega)
  -- block 1
  set L1 := [RAMInstr.const rb 0, .pset (preg pb 0 8) (addr kM o), .store (preg pb 0 8) rb,
      .pset (preg pb 0 10) (addr kDM o), .pset (preg pb 0 9) 0]
  have hB1 : BOK okR okP L1 σ := by
    simp only [L1, BOK_cons, BOK_nil, isStraight_const', isStraight_pset', isStraight_store',
      wok_const, wok_pset, wok_store, true_and, and_true]
    exact ⟨hR0, hPM, hPD, hP0⟩
  have e1 := exec_blk L1 hσ hB1
  set s1 := runB L1 σ
  have hs1r : s1.regs = update σ.regs rb 0 := by simp only [s1, L1, runB_cons, runB_nil,
    opEff_const, opEff_pset, opEff_store]
  have hs1p : s1.ptrs = update (update (update σ.ptrs (preg pb 0 8) (addr kM o)) (preg pb 0 10)
      (addr kDM o)) (preg pb 0 9) 0 := by
    simp only [s1, L1, runB_cons, runB_nil, opEff_const, opEff_pset, opEff_store]
  have hs1m : s1.mem = update σ.mem (addr kM o) 0 := by
    simp only [s1, L1, runB_cons, runB_nil, opEff_const, opEff_pset, opEff_store, update_self]
  have hs1rb : s1.regs rb = 0 := by rw [hs1r, update_self]
  -- fill 1
  have hokA1 : ∀ u : ℕ, u ≤ n * (64 * m) → okP (addr kDM o - u) := by
    intro u hu
    have hu' : (u : ℤ) ≤ 64 * (n * m) := by
      have := (by exact_mod_cast hu : (u : ℤ) ≤ ((n * (64 * m) : ℕ) : ℤ)); push_cast at this; linarith
    rw [show addr kDM o - (u : ℤ) = addr kDM (o + u / 64) - (u % 64 : ℤ) by simp only [addr]; omega]
    apply env.okP_addr hkDM
    · have : (0 : ℤ) ≤ u / 64 := by positivity
      omega
    · have : (u : ℤ) / 64 ≤ n * m := by omega
      nlinarith
    · omega
    · omega
  obtain ⟨s2, t2, e2, ht2, hs2r, hs2p, hs2z, hs2o⟩ := fill_spec (okR := okR) (okP := okP)
    (qN := preg pb 0 6) (qT := preg pb 0 9) (qA := preg pb 0 10) (R := rb) (s := 64 * m)
    (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    e1.finish n (by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hN) (by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]))
    (fun u hu => by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hokA1 u hu)
    (fun u hu => env.okP_cnt _ (by omega) (by push_cast; omega))
  have hs1A : s1.ptrs (preg pb 0 10) = addr kDM o := by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
  rw [hs1A, hs1rb] at hs2z
  rw [hs1A] at hs2o
  -- block 3
  set L3 := [RAMInstr.pcopy (preg pb 0 7) (preg pb 0 10), .pset (preg pb 0 9) 0]
  have hB3 : BOK okR okP L3 s2 := by
    simp only [L3, BOK_cons, BOK_nil, isStraight_pcopy', isStraight_pset', wok_pcopy, wok_pset,
      true_and, and_true]
    exact hP0
  have e3 := exec_blk L3 e2.finish hB3
  set s3 := runB L3 s2
  have hs3r : s3.regs = s2.regs := by simp only [s3, L3, runB_cons, runB_nil, opEff_pcopy, opEff_pset]
  have hs3m : s3.mem = s2.mem := by simp only [s3, L3, runB_cons, runB_nil, opEff_pcopy, opEff_pset]
  have hs3p : s3.ptrs = update (update s2.ptrs (preg pb 0 7) (s2.ptrs (preg pb 0 10)))
      (preg pb 0 9) 0 := by simp only [s3, L3, runB_cons, runB_nil, opEff_pcopy, opEff_pset]
  have hs2A : s2.ptrs (preg pb 0 10) = addr kDM (n * m + o) := by
    rw [hs2p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1A]; exact addr_step kDM o n (64 * m) m rfl _ rfl
  -- fill 2
  obtain ⟨s4, t4, e4, ht4, hs4r, hs4p, hs4z, hs4o⟩ := fill_spec (okR := okR) (okP := okP)
    (qN := preg pb 0 6) (qT := preg pb 0 9) (qA := preg pb 0 10) (R := rb) (s := 64 * m)
    (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    e3.finish n (by rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs2p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hN) (by rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]))
    (fun u hu => by
      rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs2A]
      have hu' : (u : ℤ) ≤ 64 * (n * m) := by
        have := (by exact_mod_cast hu : (u : ℤ) ≤ ((n * (64 * m) : ℕ) : ℤ)); push_cast at this; linarith
      rw [show addr kDM (n * m + o) - (u : ℤ) = addr kDM (n * m + o + u / 64) - (u % 64 : ℤ) by
        simp only [addr]; omega]
      apply env.okP_addr hkDM
      · have : (0 : ℤ) ≤ u / 64 := by positivity
        have : (0 : ℤ) ≤ n * m := by positivity
        omega
      · have : (u : ℤ) / 64 ≤ n * m := by omega
        nlinarith
      · omega
      · omega)
    (fun u hu => env.okP_cnt _ (by omega) (by push_cast; omega))
  have hs3A : s3.ptrs (preg pb 0 10) = addr kDM (n * m + o) := by rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hs2A
  have hs3rb : s3.regs rb = 0 := by rw [hs3r, hs2r, hs1rb]
  rw [hs3A, hs3rb] at hs4z
  rw [hs3A] at hs4o
  -- block 5
  have hPC : okP (addr kC 0) := by
    simpa using env.okP_addr (k := kC) (by omega) 0 0 (by omega) (by positivity) le_rfl (by omega)
  have hPD' : okP (addr kDM (-(m : ℤ) + o)) := by
    simpa using env.okP_addr hkDM (-(m : ℤ) + o) 0 (by omega) (by nlinarith) le_rfl (by omega)
  set L5 := [RAMInstr.pset (preg pb 0 0) (-1), .pcopy (preg pb 0 1) (preg pb 0 6),
      .pset (preg pb 0 2) (addr kC 0), .pset (preg pb 0 3) (addr kDM (-(m : ℤ) + o)),
      .const (rP rb 0) 1]
  have hB5 : BOK okR okP L5 s4 := by
    simp only [L5, BOK_cons, BOK_nil, isStraight_const', isStraight_pset', isStraight_pcopy',
      wok_const, wok_pset, wok_pcopy, true_and, and_true]
    exact ⟨env.okP_cnt _ (by omega) (by omega), hPC, hPD', hR1⟩
  have e5 := exec_blk L5 e4.finish hB5
  set s5 := runB L5 s4
  have hs5r : s5.regs = update s4.regs (rP rb 0) 1 := by
    simp only [s5, L5, runB_cons, runB_nil, opEff_const, opEff_pset, opEff_pcopy]
  have hs5m : s5.mem = s4.mem := by
    simp only [s5, L5, runB_cons, runB_nil, opEff_const, opEff_pset, opEff_pcopy]
  have hs5p : s5.ptrs = update (update (update (update s4.ptrs (preg pb 0 0) (-1)) (preg pb 0 1)
      (s4.ptrs (preg pb 0 6))) (preg pb 0 2) (addr kC 0)) (preg pb 0 3) (addr kDM (-(m : ℤ) + o)) := by
    simp only [s5, L5, runB_cons, runB_nil, opEff_const, opEff_pset, opEff_pcopy]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
  -- pointer bookkeeping up to s5
  have hfr : ∀ p, p ≠ preg pb 0 0 → p ≠ preg pb 0 1 → p ≠ preg pb 0 2 → p ≠ preg pb 0 3 →
      p ≠ preg pb 0 7 → p ≠ preg pb 0 8 → p ≠ preg pb 0 9 → p ≠ preg pb 0 10 →
      s5.ptrs p = σ.ptrs p := by
    intro p h0 h1 h2 h3 h7 h8 h9 h10
    rw [hs5p, update_of_ne h3, update_of_ne h2, update_of_ne h1, update_of_ne h0, hs4p,
      update_of_ne h9, update_of_ne h10, hs3p, update_of_ne h9, update_of_ne h7, hs2p,
      update_of_ne h9, update_of_ne h10, hs1p, update_of_ne h9, update_of_ne h10, update_of_ne h8]
  have hs5N : s5.ptrs (preg pb 0 6) = n := by
    rw [hfr _ (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
      (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
      (by simp only [preg]; omega) (by simp only [preg]; omega)]; exact hN
  have hs4N : s4.ptrs (preg pb 0 6) = n := by
    rw [hs4p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs2p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hN
  have hs5D : s5.ptrs (preg pb 0 7) = addr kDM (n * m + o) := by
    rw [hs5p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs4p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs3p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hs2A
  -- memory up to s5
  have hRz : ∀ a ∈ Rset n m o kM kDM, s5.mem a = 0 := by
    intro a ha
    rw [hs5m]
    by_cases h2 : ∃ z < n, a = addr kDM (n * m + o) - ((z * (64 * m) : ℕ) : ℤ)
    · obtain ⟨z, hz, rfl⟩ := h2; exact hs4z z hz
    rw [hs4o a h2, hs3m]
    by_cases h1 : ∃ z < n, a = addr kDM o - ((z * (64 * m) : ℕ) : ℤ)
    · obtain ⟨z, hz, rfl⟩ := h1; exact hs2z z hz
    rw [hs2o a h1, hs1m]
    rcases ha with rfl | ⟨z, hz0, hz1, rfl⟩
    · exact update_self _ _ _
    · exfalso
      by_cases hzn : z < n
      · exact h1 ⟨z.toNat, by omega, by
          rw [addr_step kDM o z.toNat (64 * m) m rfl _ rfl]; congr 1; rw [Int.toNat_of_nonneg hz0]⟩
      · exact h2 ⟨(z - n).toNat, by omega, by
          rw [addr_step kDM ((n : ℤ) * m + o) (z - n).toNat (64 * m) m rfl _ rfl]
          rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring⟩
  have hRo : ∀ a, a ∉ Rset n m o kM kDM → s5.mem a = σ.mem a := by
    intro a ha
    rw [hs5m]
    rw [hs4o a (by
      rintro ⟨z, hz, rfl⟩
      apply ha; right
      refine ⟨n + z, by omega, by omega, ?_⟩
      rw [addr_step kDM ((n : ℤ) * m + o) z (64 * m) m rfl _ rfl]; congr 1; ring), hs3m]
    rw [hs2o a (by
      rintro ⟨z, hz, rfl⟩
      apply ha; right
      exact ⟨z, by omega, by omega, addr_step kDM o z (64 * m) m rfl _ rfl⟩), hs1m]
    exact update_of_ne (fun h => ha (Or.inl h)) _ _
  have hnotR : ∀ k idx, k ≠ kM → k ≠ kDM → k < 64 → addr k idx ∉ Rset n m o kM kDM := by
    intro k idx h1 h2 hk ha
    rcases ha with h | ⟨z, -, -, h⟩
    · exact h1 ((addr_inj hk hkM).1 h).1
    · exact h2 ((addr_inj hk hkDM).1 h).1
  -- precondition of `gen 0 (o+1)`
  have pre : Pre okR okP pb rb kC kDM m o n Cf wf Ew wmax 0 ii0 (cc0 n) 1 s5 := by
    refine ⟨e5.finish, hs5N, hs5D, ?_, fun l h1 h2 => by omega, ?_, fun l h1 h2 => by omega, ?_,
      zero_le_one, by simp, by simpa using IsDy.one 0, ?_, ?_⟩
    · intro l hl
      obtain rfl : l = 0 := by omega
      simp only [ii0, cc0]
      refine ⟨by rw [hs5p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]), by rw [hs5p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hs4N, ?_, ?_⟩
      · rw [hs5p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); congr 1; ring
      · rw [hs5p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); congr 1; ring
    · intro l hl; obtain rfl : l = 0 := by omega
      simp only [ii0, cc0]; omega
    · rw [hs5r, update_self]
    · intro i c hi hc
      rw [hRo _ (hnotR kC _ env.hM1.symm env.hD1.symm (by omega))]; exact hC i c hi hc
    · intro i c hi hc
      rw [hRo _ (hnotR (kC + 1) _ env.hM2.symm env.hD2.symm hkC)]; exact hW i c hi hc
  have hwb : ∀ i c, i < n → c < n → 0 ≤ wf i c ∧ wf i c ≤ wmax :=
    fun i c hi hc => ⟨(env.hw i c hi hc).1, (env.hw i c hi hc).2.1⟩
  have hcle : ∀ a, contrib n m o kM kDM Cf wf (o + 1) 0 ii0 (cc0 n) a ≤ Vmax := by
    intro a
    refine le_trans (contrib_le hwb env.hwmax _ _ _ _ a) (le_trans ?_ hV2)
    have hb1 : 1 ≤ ((n : ℝ) + 1) ^ 2 * wmax := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [env.hwmax]
    have hp : (((n : ℝ) + 1) ^ 2 * wmax) ^ (o + 1) ≤ (((n : ℝ) + 1) ^ 2 * wmax) ^ m :=
      pow_le_pow_right₀ hb1 (by omega)
    have hk : (2 * (((0 : ℕ) : ℝ) + ((o + 1 : ℕ) : ℝ)) + 1) ≤ 2 * (m : ℝ) + 1 := by
      have : ((o + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : o + 1 ≤ m)
      push_cast at this ⊢; linarith
    exact mul_le_mul hp hk (by positivity) (by positivity)
  obtain ⟨y, t6, e6, ht6, hym, hyp, hyr⟩ := genSpec (pb := pb) (rb := rb) (Cf := Cf) env (o + 1)
    0 ii0 (cc0 n) 1 s5 (by omega) pre (fun a ha => by
      rw [hRz a ha]
      refine ⟨le_rfl, IsDy.zero _, ?_⟩
      rw [zero_add, one_mul]; exact hcle a)
  have hcz : ∀ a, a ∉ Rset n m o kM kDM → contrib n m o kM kDM Cf wf (o + 1) 0 ii0 (cc0 n) a = 0 := by
    intro a ha
    by_contra h
    exact ha (contrib_support (o + 1) 0 ii0 (cc0 n) a (fun l h1 h2 => by omega) h)
  refine ⟨y, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.skip e6.finish)))))), ?_,
    e6.finish, ?_, ?_, ?_, ?_⟩
  · simp only [costS, L1, L3, L5, List.length_cons, List.length_nil]; omega
  · intro a ha; rw [hym]; show s5.mem a + _ = _; rw [hRz a ha]; ring
  · intro a ha; rw [hym]; show s5.mem a + _ = _; rw [hcz a ha, hRo a ha]; ring
  · intro p hp
    rw [hyp p (by rintro rfl; simp only [preg] at hp; omega) (by
      rcases hp with h | h | h
      · left; omega
      · right; omega
      · left; simp only [preg] at h ⊢; omega)]
    rcases hp with h | h | h
    · exact hfr p (by simp only [preg]; omega) (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    · exact hfr p (by simp only [preg]; omega) (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
        (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    · subst h; exact hs5N.trans hN.symm
  · intro r hr
    rw [hyr r (by omega) (by omega), hs5r, update_of_ne (by simp only [rP]; omega), hs4r, hs3r,
      hs2r, hs1r, update_of_ne (by omega)]

end

end DetPermanentApprox.RAM.EV

end


