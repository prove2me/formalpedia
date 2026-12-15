-- Prove2me | Definitions.hex_c7.hex_9d.Def_NCEntropy43
-- name    : NCEntropy43
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:30:25.703534+00:00
-- url     : https://prove2.me/theorems/c79d4dce-94a4-5ea7-9b32-6355f5829ce9
-- title:
--   Effective entropy simulation of a finite permutation test
-- statement:
--   Summing the explicit matrix entries over the finite public draw gives an algorithm for the exact rational Choi description of the comparison channel. For each described family of permutation tests the final channels simulate the test values through their minimum output entropies, with error bounds uniform in blocklength. Given the hardness of the tests, the simulation yields both capacity obstructions.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PortEntries, Noncomputability.WordEntries, Noncomputability.SitePortProduct, Noncomputability.FinishEq.

import Definitions.hex_18.hex_05.Def_NCEntropy42

/- Noncomputability.PortEntries -/
section
/-! # A uniform rational entry program for each local branch -/

namespace Noncomputability
open Sharing Switching Layout Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {I A : Type} [Primcodable A] {q : I → A} {b k : I → ℕ}

private theorem zero_letter (hb : ComputedOn q b) (z : ∀ a, PortData (b a))
    (hz : ComputedOn q (fun a => (portDataNumber (b a)).index (z a))) :
    ComputedOn q (fun a => decide (z a = 0)) := by
  have half := (hb.comp₂ (ComputedOn.const q 2) Primrec.nat_div.to_comp).word_size
  unfold portDataNumber at hz
  have full := ComputedOn.word_zero (fun a => (z a).1) (hz.left half)
  have hash := ComputedOn.word_zero (fun a => (z a).2) (hz.right half)
  exact (full.and_bool hash).of_eq fun a => by
    simp [Prod.ext_iff]

private theorem report_code (e : FlagNumbering) (hb : ComputedOn q b)
    (h : ∀ a, Hash (b a)) (t : I → Bool) (y : ∀ a, Word (b a))
    (hh : ComputedOn q (fun a => (e.hashNumber (b a)).index (h a)))
    (ht : ComputedOn q t) (hy : ComputedOn q (fun a => (word (b a)).index (y a))) :
    ComputedOn q (fun a => (portDataNumber (b a)).index (readWord (some (t a)) (h a) (y a))) := by
  let z := fun a => readWord (some (t a)) (h a) (y a)
  have full : ComputedOn q (fun a => (word (b a)).index (z a).1) := by
    refine (ht.cond hy (ComputedOn.const q 0)).of_eq fun a => ?_
    cases ha : t a <;> simp [ha, z, readWord]
    exact (Binary.wordEquiv_zero _).symm
  have mapped := ComputedOn.hash_apply e hb hh hy
  have hash : ComputedOn q (fun a => (word (b a/2)).index (z a).2) := by
    refine (ht.cond (ComputedOn.const q 0) mapped).of_eq fun a => ?_
    cases ha : t a <;> simp [ha, z, readWord]
    exact (Binary.wordEquiv_zero _).symm
  exact full.index_pair hash (hb.comp₂ (ComputedOn.const q 2) Primrec.nat_div.to_comp).word_size

private theorem raw_entry_on (e : FlagNumbering) (hb : ComputedOn q b)
    (C : ∀ a, Ports (b a))
    (hL : ∀ a, (C a).control = L (b a)) (hW : ∀ a, (C a).helper = W (b a))
    (x : ∀ a, FinePort (b a) (k a)) (hx : FineCoordinates e q x)
    (i j : ∀ a, Atom (b a)) (z : ∀ a, PortData (b a))
    (hi : ComputedOn q (fun a => (atomNumber (b a)).index (i a)))
    (hj : ComputedOn q (fun a => (atomNumber (b a)).index (j a)))
    (hz : ComputedOn q (fun a => (portDataNumber (b a)).index (z a))) :
    EntryOn q (fun a => ∑ y : Word (b a),
      if readWord (some (x a).1.1.2.2.1) (x a).1.1.2.2.2 y = z a then
        Graph.payloadProjector (C a).control (C a).helper y (j a) (i a) else 0) := by
  let B := fun a => word (b a)
  have hy := ComputedOn.last q B
  have code := report_code e (hb.weaken B) (fun s => (x s.1).1.1.2.2.2)
    (fun s => (x s.1).1.1.2.2.1) (fun s => s.2)
    (hx.trial.table.weaken B) (hx.trial.widthBit.weaken B) hy
  refine EntryOn.sum B hb.word_size ?_
  refine EntryOn.branch ?_ ?_ (EntryOn.zero _)
  · exact ComputedOn.same_index (q := extend q B) (fun s => portDataNumber (b s.1))
      (fun s => readWord (some (x s.1).1.1.2.2.1) (x s.1).1.1.2.2.2 s.2)
      (fun s => z s.1) code (hz.weaken B)
  · exact (payload_on (hb.weaken B) (fun s => s.2) (fun s => j s.1) (fun s => i s.1)
      hy (hj.weaken B) (hi.weaken B)).of_eq fun s => by rw [hL, hW]

theorem first_entry_on (e : FlagNumbering) (hb : ComputedOn q b)
    (C : ∀ a, Ports (b a))
    (hL : ∀ a, (C a).control = L (b a)) (hW : ∀ a, (C a).helper = W (b a))
    (J : ∀ a, Gates (C a)) (x : ∀ a, FinePort (b a) (k a)) (hx : FineCoordinates e q x)
    (i j : ∀ a, Atom (b a)) (z : ∀ a, PortData (b a)) (u v : ∀ a, Atom (b a))
    (hi : ComputedOn q (fun a => (atomNumber (b a)).index (i a)))
    (hj : ComputedOn q (fun a => (atomNumber (b a)).index (j a)))
    (hz : ComputedOn q (fun a => (portDataNumber (b a)).index (z a)))
    (hu : ComputedOn q (fun a => (atomNumber (b a)).index (u a)))
    (hv : ComputedOn q (fun a => (atomNumber (b a)).index (v a)))
    (χ : EntryOn q (fun a => (J a).χ.matrix (u a) (v a))) :
    EntryOn q (fun a => firstEntry (J a) (x a) (i a) (j a) (z a) (u a) (v a)) := by
  have empty := ComputedOn.same_index (fun _ => maskNumber)
    (fun a => (x a).1.1.1) (fun _ => ∅) hx.trial.mask (ComputedOn.const q _)
  have active := hx.trial.active.and_bool (hx.trial.upgrade.not_bool.and_bool empty)
  dsimp only [firstEntry]
  refine EntryOn.branch ?_ ((raw_entry_on e hb C hL hW x hx i j z hi hj hz).mul χ) ?_
  · exact active.of_eq fun a => Bool.eq_iff_iff.mpr (by simp)
  · refine EntryOn.branch (zero_letter hb z hz) ?_ (EntryOn.zero _)
    let S := fun a => if (x a).1.1.2.1 then Finset.univ else (x a).1.1.1
    have code : ComputedOn q (fun a => maskNumber.index (S a)) := by
      refine (hx.trial.upgrade.cond (ComputedOn.const q (maskNumber.index Finset.univ))
        hx.trial.mask).of_eq fun a => ?_
      unfold S
      split <;> rfl
    obtain ⟨E,hE,eq⟩ := first_quiet_program
    have h := (hb.pair (code.pair (hi.pair (hj.pair (hu.pair hv))))).comp hE.to_comp
    refine h.entry.of_eq fun a => ?_
    have act := (J a).first
    rw [hL, hW] at act
    exact (eq _ (J a).U act (S a) (i a) (j a) (u a) (v a)).symm

theorem second_entry_on (e : FlagNumbering) (hb : ComputedOn q b)
    (C : ∀ a, Ports (b a))
    (hL : ∀ a, (C a).control = L (b a)) (hW : ∀ a, (C a).helper = W (b a))
    (J : ∀ a, Gates (C a)) (x : ∀ a, FinePort (b a) (k a)) (hx : FineCoordinates e q x)
    (i j : ∀ a, Atom (b a)) (z : ∀ a, PortData (b a)) (u v : ∀ a, Atom (b a))
    (hi : ComputedOn q (fun a => (atomNumber (b a)).index (i a)))
    (hj : ComputedOn q (fun a => (atomNumber (b a)).index (j a)))
    (hz : ComputedOn q (fun a => (portDataNumber (b a)).index (z a)))
    (hu : ComputedOn q (fun a => (atomNumber (b a)).index (u a)))
    (hv : ComputedOn q (fun a => (atomNumber (b a)).index (v a)))
    (retained : ∀ a t j, Mask.retained ((C a).R t j) = Graph.switch (b a) t j) :
    EntryOn q (fun a => secondEntry (J a) (x a) (i a) (j a) (z a) (u a) (v a)) := by
  have act (a) := (J a).second
  simp only [hL, hW] at act
  have half := (hb.comp₂ (ComputedOn.const q 2) Primrec.nat_div.to_comp).word_size
  have full := hz
  unfold portDataNumber at full
  have y := full.left half
  have small := ComputedOn.word_zero (fun a => (z a).2) (full.right half)
  dsimp only [secondEntry]
  refine EntryOn.choose hx.trial.switched ?_ ?_
  · refine EntryOn.branch small ?_ (EntryOn.zero _)
    obtain ⟨E,hE,eq⟩ := switched_entry_program
    have h := (hb.pair (hx.switchIndex.pair (y.pair (hi.pair (hj.pair (hu.pair hv)))))).comp
      hE.to_comp
    refine h.entry.of_eq fun a => ?_
    rw [hL, hW]
    let t := (x a).2.2.2.1.1
    exact (eq _ (J a).V (act a) t ((C a).R t) (retained a t) (z a).1
      (i a) (j a) (u a) (v a)).symm
  · refine EntryOn.branch (zero_letter hb z hz) ?_ (EntryOn.zero _)
    obtain ⟨E,hE,eq⟩ := second_quiet_program e
    have h := (hb.pair (hx.ordinary.pair (hi.pair (hj.pair (hu.pair hv))))).comp hE.to_comp
    exact h.entry.of_eq fun a => (eq _ (J a).V (act a) (x a).2.2.2.1.2
      (i a) (j a) (u a) (v a)).symm

end Noncomputability
end

/- Noncomputability.WordEntries -/
section
/-! # Entries of the prepared word registers -/

namespace Noncomputability
open Sharing Sampling Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {I A : Type} [Primcodable A] {q : I → A} {k b : I → ℕ}
    {d : ∀ i, PortRule 0 (k i) (k i)}

theorem EntryOn.replacement {s : I → Bool} (hb : ComputedOn q b) (hs : ComputedOn q s)
    (u v : ∀ i, Word (b i))
    (hu : ComputedOn q (fun i => (word (b i)).index (u i)))
    (hv : ComputedOn q (fun i => (word (b i)).index (v i))) :
    EntryOn q (fun i => (replacementWord (b i) (s i)).matrix (u i) (v i)) := by
  have test := ComputedOn.same_index (fun i => word (b i)) u v hu hv
  have mixed := EntryOn.branch test (EntryOn.nat hb.word_size).inv (EntryOn.zero q)
  have empty := (ComputedOn.word_zero u hu).and_bool (ComputedOn.word_zero v hv)
  have fixed := EntryOn.choose empty (EntryOn.one q) (EntryOn.zero q)
  refine (EntryOn.choose hs mixed fixed).of_eq fun i => ?_
  have card : Fintype.card (Word (b i)) = 2^(b i) := (word (b i)).size_eq.symm
  change (if s i then (if u i = v i then ((↑(2^b i : ℕ)) : ℂ)⁻¹ else 0)
    else (if (decide (u i = 0) && decide (v i = 0)) then 1 else 0)) = _
  cases s i
  · simp only [replacementWord, Bool.false_eq_true, if_false, Bool.and_eq_true,
      decide_eq_true_eq, QIT.Classical.basisState_matrix, Matrix.single_apply]
    simp only [eq_comm]
  · simp only [replacementWord, if_true, QIT.State.maximallyMixed_matrix, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, card, Complex.ofReal_inv, Complex.ofReal_natCast,
      mul_ite, mul_one, mul_zero]

theorem EntryOn.auxiliary (hb : ComputedOn q b) (u v : ∀ i, Atom (b i))
    (hu : ComputedOn q (fun i => (atomNumber (b i)).index (u i)))
    (hv : ComputedOn q (fun i => (atomNumber (b i)).index (v i))) :
    EntryOn q (fun i => (freshWords (∅ : Finset (Fin 1)) (Graph.total (b i))).matrix
      (u i) (v i)) := by
  have h := replacement hb.total_bits (ComputedOn.const q false)
    (fun i => u i 0) (fun i => v i 0) hu hv
  refine h.of_eq fun i => ?_
  rw [fresh_word_entries, Fintype.prod_unique]
  simp

theorem RuleReads.slot_active (r : RuleReads q d) (hb : ComputedOn q b) (hk : ComputedOn q k)
    (z : ∀ i, PortReports (b i) (k i))
    (hz : ComputedOn q (fun i => (reportsNumber (b i) (k i)).index (z i))) (c : Bool) :
    ComputedOn (extend q (fun i => fin (k i))) (fun a =>
      decide (((0,a.2),c) ∈ (d a.1).active (PortRule.full (z a.1)))) := by
  let K := fun i => fin (k i)
  have hj := ComputedOn.last q K
  have rows := hb.portRows_size hk
  have left := ((hz.left rows).weaken K).lookup (hb.portData_size.weaken K)
    (fun a => a.2) hj
  have right := ((hz.right rows).weaken K).lookup (hb.portData_size.weaken K)
    (fun a => a.2) hj
  have half := (hb.comp₂ (ComputedOn.const q 2) Primrec.nat_div.to_comp).word_size.weaken K
  have same := ComputedOn.same_index (q := extend q K) (fun a => word (b a.1))
    (fun a => ((z a.1).1 a.2).1) (fun a => ((z a.1).2 a.2).1)
    (left.left half) (right.left half)
  have extra := r.coins.and_bool same.not_bool
  have choose := (ComputedOn.const (extend q K) c).cond extra (ComputedOn.const _ true)
  refine (r.sites.and_bool (r.checked.and_bool choose)).of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [PortRule.active,r.index,singleSiteIndex,agrees,PortRule.full]

theorem RuleReads.fresh_entry (r : RuleReads q d) (hb : ComputedOn q b) (hk : ComputedOn q k)
    (z : ∀ i, PortReports (b i) (k i)) (u v : ∀ i, Strings 0 (k i) (b i))
    (hz : ComputedOn q (fun i => (reportsNumber (b i) (k i)).index (z i)))
    (hu : ComputedOn q (fun i => (stringsNumber (b i) (k i)).index (u i)))
    (hv : ComputedOn q (fun i => (stringsNumber (b i) (k i)).index (v i))) :
    EntryOn q (fun i => (freshWords ((d i).active (PortRule.full (z i))) (b i)).matrix
      (u i) (v i)) := by
  let K := fun i => fin (k i)
  have hj := ComputedOn.last q K
  have part (c : Bool) := EntryOn.replacement (hb.weaken K) (r.slot_active hb hk z hz c)
    (fun a => u a.1 ((0,a.2),c)) (fun a => v a.1 ((0,a.2),c))
    ((hu.weaken K).string_at (hb.weaken K) (fun a => a.2) hj c)
    ((hv.weaken K).string_at (hb.weaken K) (fun a => a.2) hj c)
  let term := fun i (j : Fin (k i)) (c : Bool) =>
    (replacementWord (b i) (decide (((0,j),c) ∈ (d i).active (PortRule.full (z i))))).matrix
      (u i ((0,j),c)) (v i ((0,j),c))
  have prod := EntryOn.prod K hk (u := fun i j => term i j true * term i j false)
    ((part true).mul (part false))
  refine prod.of_eq fun i => ?_
  let unique : Unique (PermutationTest.Site 0) := ⟨⟨0⟩,fun j => Fin.eq_zero j⟩
  conv_rhs => rw [fresh_word_entries, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_unique]
  simp only [Fintype.prod_bool]
  rfl

end Noncomputability
end

/- Noncomputability.SitePortProduct -/
section
/-! # The two local entry programs at every typed port of a single use -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
open Nat.Partrec Sampling.Pivot Numbering

theorem StageGraphs.port_product_on {T : Code → PermutationTest}
    (a : StageGraphs T) (S : ∀ t, a.selectedAt t) (e : FlagNumbering)
    {I A : Type} [Primcodable A] {q : I → A} {t : I → Stage}
    (ht : ComputedOn q t)
    (x : ∀ s, FineSite (a.bitsAt (t s)) (a.k (t s).1))
    (i j : ∀ s, a.inputAt (t s))
    (z : ∀ s, PortReports (a.bitsAt (t s)) (a.k (t s).1))
    (u v : ∀ s, a.inputAt (t s))
    (hx : ComputedOn q (fun s =>
      (e.fineSiteNumber (a.bitsAt (t s)) (a.k (t s).1)).index (x s)))
    (hi : ComputedOn q (fun s =>
      (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (i s)))
    (hj : ComputedOn q (fun s =>
      (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (j s)))
    (hz : ComputedOn q (fun s =>
      (reportsNumber (a.bitsAt (t s)) (a.k (t s).1)).index (z s)))
    (hu : ComputedOn q (fun s =>
      (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (u s)))
    (hv : ComputedOn q (fun s =>
      (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (v s))) :
    EntryOn q (fun s => ∏ l,
      firstEntry (S (t s)).J (x s l) (i s l).1 (j s l).1 ((z s).1 l) (u s l).1 (v s l).1 *
      secondEntry (S (t s)).J (x s l) (i s l).2 (j s l).2 ((z s).2 l) (u s l).2 (v s l).2) := by
  let b := fun s => a.bitsAt (t s)
  let k := fun s => a.k (t s).1
  have hb : ComputedOn q b := ht.comp a.bitsAt_comp
  have hk : ComputedOn q k := ht.comp (a.size_comp.comp Computable.fst)
  let K := fun s => fin (k s)
  let C := fun y : Σ s, Fin (k s) => (S (t y.1)).C
  let J := fun y : Σ s, Fin (k s) => (S (t y.1)).J
  have hL := fun y : Σ s, Fin (k s) => (S (t y.1)).control
  have hW := fun y : Σ s, Fin (k s) => (S (t y.1)).helper
  have hl := ComputedOn.last q K
  have B := hb.weaken K
  have X := ComputedOn.fine_at e B (hk.weaken K) (hx.weaken K) (fun y => y.2) hl
  have pairSize := (hb.atom_size.pair_size hb.atom_size).weaken K
  have A' := hb.atom_size.weaken K
  have I' := (hi.weaken K).lookup pairSize (fun y => y.2) hl
  have J' := (hj.weaken K).lookup pairSize (fun y => y.2) hl
  have U := (hu.weaken K).lookup pairSize (fun y => y.2) hl
  have V := (hv.weaken K).lookup pairSize (fun y => y.2) hl
  have row := hb.portRows_size hk
  have letter := hb.portData_size.weaken K
  have Z := ((hz.left row).weaken K).lookup letter (fun y => y.2) hl
  have W := ((hz.right row).weaken K).lookup letter (fun y => y.2) hl
  refine EntryOn.prod K hk (EntryOn.mul ?_ ?_)
  · refine first_entry_on e B C hL hW J (fun y => x y.1 y.2) X
      (fun y => (i y.1 y.2).1) (fun y => (j y.1 y.2).1) (fun y => (z y.1).1 y.2)
      (fun y => (u y.1 y.2).1) (fun y => (v y.1 y.2).1)
      (I'.left A') (J'.left A') Z (U.left A') (V.left A') ?_
    refine (EntryOn.auxiliary B (fun y => (u y.1 y.2).1) (fun y => (v y.1 y.2).1)
      (U.left A') (V.left A')).of_eq fun y => ?_
    exact congrArg (fun ρ => ρ.matrix (u y.1 y.2).1 (v y.1 y.2).1) (S (t y.1)).fresh.symm
  · exact second_entry_on e B C hL hW J (fun y => x y.1 y.2) X
      (fun y => (i y.1 y.2).2) (fun y => (j y.1 y.2).2) (fun y => (z y.1).2 y.2)
      (fun y => (u y.1 y.2).2) (fun y => (v y.1 y.2).2)
      (I'.right A') (J'.right A') W (U.right A') (V.right A')
      (fun y => (S (t y.1)).valid.retained)

end Noncomputability
end
end

/- Noncomputability.FinishEq -/
section
/-! # Equality of a proposed output with the public comparison record -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
open Sampling.Nomination Sampling.Pivot Numbering

variable {I A : Type} [Primcodable A] {q : I → A} {k b : I → ℕ}

theorem ComputedOn.word_sub (hb : ComputedOn q b) (x y : ∀ i, Word (b i))
    (hx : ComputedOn q (fun i => (word (b i)).index (x i)))
    (hy : ComputedOn q (fun i => (word (b i)).index (y i))) :
    ComputedOn q (fun i => (word (b i)).index (x i - y i)) := by
  have u := (hb.pair (hx.pair hy)).comp (Binary.wordAdd_rec Primrec.fst
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  refine u.of_eq fun i => ?_
  have h : x i - y i = x i + y i := by
    funext j
    exact (by decide : ∀ u v : ZMod 2, u - v = u + v) _ _
  rw [h]
  exact Binary.wordAdd_eq _ _

theorem ComputedOn.keep_eq (hb : ComputedOn q b) (hk : ComputedOn q k)
    {a : ∀ i, Widths (k i)}
    (ha : ComputedOn (extend q (fun i => fin (k i))) (fun z => decide (a z.1 z.2 = none)))
    (x y : ∀ i, PortRows (b i) (k i))
    (hx : ComputedOn q (fun i => (portRowsNumber (b i) (k i)).index (x i)))
    (hy : ComputedOn q (fun i => (portRowsNumber (b i) (k i)).index (y i))) :
    ComputedOn q (fun i => decide (y i = PortRule.keep (a i) (x i))) := by
  let K := fun i => fin (k i)
  have hj := last q K
  have X := (hx.weaken K).lookup (hb.portData_size.weaken K) (fun z => z.2) hj
  have Y := (hy.weaken K).lookup (hb.portData_size.weaken K) (fun z => z.2) hj
  have Z : ComputedOn (extend q K) (fun z => (portDataNumber (b z.1)).index 0) := by
    refine (ComputedOn.const _ 0).of_eq fun z => ?_
    change 0 = (Binary.wordEquiv (b z.1/2) 0).val +
      2^(b z.1/2) * (Binary.wordEquiv (b z.1) 0).val
    simp
  have kept : ComputedOn (extend q K)
      (fun z => (portDataNumber (b z.1)).index (PortRule.keep (a z.1) (x z.1) z.2)) := by
    refine (ha.cond Z X).of_eq fun z => ?_
    by_cases e : a z.1 z.2 = none <;> simp [PortRule.keep,e]
  have check := same_index (q := extend q K) (fun z => portDataNumber (b z.1))
    (fun z => y z.1 z.2) (fun z => PortRule.keep (a z.1) (x z.1) z.2) Y kept
  refine (all_fin (p := fun i j => y i j = PortRule.keep (a i) (x i) j)
    hk check).of_eq fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, funext_iff]

theorem ComputedOn.diffs_eq (hb : ComputedOn q b) (hk : ComputedOn q k)
    {E : ∀ i, Edges (k i)}
    (he : ComputedOn (extend (extend q (fun i => fin (k i))) (fun z => fin (k z.1)))
      (fun z => decide ((z.1.2,z.2) ∈ E z.1.1)))
    (x : ∀ i, PortReports (b i) (k i)) (y : ∀ i, Differences (b i) (k i))
    (hx : ComputedOn q (fun i => (reportsNumber (b i) (k i)).index (x i)))
    (hy : ComputedOn q (fun i => (differencesNumber (b i) (k i)).index (y i))) :
    ComputedOn q (fun i => decide
      (y i = diffs (E i) (PortRule.full (x i)).1 (PortRule.full (x i)).2)) := by
  let K := fun i => fin (k i)
  let L := fun z : Σ i, Fin (k i) => fin (k z.1)
  let Q := extend (extend q K) L
  have hj := (last q K).weaken L
  have hl := last (extend q K) L
  have B := (hb.weaken K).weaken L
  have N := (hk.weaken K).weaken L
  have Z := (hx.weaken K).weaken L
  have X := (Z.left (B.portRows_size N)).lookup B.portData_size (fun z => z.1.2) hj
  have Y := (Z.right (B.portRows_size N)).lookup B.portData_size (fun z => z.2) hl
  have half := (B.comp₂ (ComputedOn.const Q 2) Primrec.nat_div.to_comp).word_size
  have sub := word_sub B (fun z => ((x z.1.1).1 z.1.2).1) (fun z => ((x z.1.1).2 z.2).1)
    (X.left half) (Y.left half)
  let D := fun i => diffs (E i) (PortRule.full (x i)).1 (PortRule.full (x i)).2
  have diff : ComputedOn Q
      (fun z => (word (b z.1.1)).index (D z.1.1 (z.1.2,z.2))) := by
    refine (he.cond sub (ComputedOn.const Q 0)).of_eq fun z => ?_
    by_cases h : (z.1.2,z.2) ∈ E z.1.1
    · simp [D,diffs,h,PortRule.full]
    · simp only [D,diffs,h, if_false, decide_eq_true_eq]
      exact (Binary.wordEquiv_zero _).symm
  have out := ((hy.weaken K).weaken L).difference_at B N (fun z => z.1.2) (fun z => z.2) hj hl
  have test := same_index (q := Q) (fun z => word (b z.1.1))
    (fun z => y z.1.1 (z.1.2,z.2)) (fun z => D z.1.1 (z.1.2,z.2)) out diff
  have row := all_fin (p := fun z l => y z.1 (z.2,l) = D z.1 (z.2,l)) (hk.weaken K) test
  refine (all_fin (p := fun i j => ∀ l, y i (j,l) = D i (j,l)) hk row).of_eq fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => funext fun ⟨j,l⟩ => h j l, fun h j l => congrFun h (j,l)⟩

theorem ComputedOn.finish_eq {d : ∀ i, PortRule 0 (k i) (k i)}
    (hb : ComputedOn q b) (hk : ComputedOn q k) (r : RuleReads q d)
    (z : ∀ i, PortReports (b i) (k i)) (v : ∀ i, FinalRecord (b i) (k i))
    (hz : ComputedOn q (fun i => (reportsNumber (b i) (k i)).index (z i)))
    (hv : ComputedOn q (fun i => (finalNumber (b i) (k i)).index (v i))) :
    ComputedOn q (fun i => decide (v i = (d i).finish (z i))) := by
  have head := hv.left (hb.reports_size hk)
  have rest := hv.right (hb.reports_size hk)
  have size := hb.portRows_size hk
  have D := diffs_eq hb hk (E := fun i => (d i).edges)
    r.edges z (fun i => (v i).1) hz head
  have X := keep_eq hb hk (a := fun i => (d i).first) r.first
    (fun i => (z i).1) (fun i => (v i).2.1) (hz.left size) (rest.left size)
  have Y := keep_eq hb hk (a := fun i => (d i).second) r.second
    (fun i => (z i).2) (fun i => (v i).2.2) (hz.right size) (rest.right size)
  refine (D.and_bool (X.and_bool Y)).of_eq fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, PortRule.finish, Prod.ext_iff]

end Noncomputability
end
end

/- Noncomputability.PreparedEntry -/
section
/-! # The prepared output record, including the fresh words -/

namespace Noncomputability
open Sharing Sampling Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {I A : Type} [Primcodable A] {q : I → A} {k b : I → ℕ}
    {d : ∀ i, PortRule 0 (k i) (k i)}

theorem RuleReads.prepared_entry (r : RuleReads q d) (hb : ComputedOn q b) (hk : ComputedOn q k)
    (z : ∀ i, PortReports (b i) (k i)) (u v : ∀ i, Prepared 0 (k i) (b i) (k i))
    (hz : ComputedOn q (fun i => (reportsNumber (b i) (k i)).index (z i)))
    (hu : ComputedOn q (fun i => (preparedNumber (b i) (k i)).index (u i)))
    (hv : ComputedOn q (fun i => (preparedNumber (b i) (k i)).index (v i))) :
    EntryOn q (fun i => (prepareRecord (d i) (z i)).matrix (u i) (v i)) := by
  have n := hb.final_size hk
  have fresh := r.fresh_entry hb hk z (fun i => (u i).1) (fun i => (v i).1) hz
    (hu.left n) (hv.left n)
  have left := ComputedOn.finish_eq hb hk r z (fun i => (u i).2) hz (hu.right n)
  have right := ComputedOn.finish_eq hb hk r z (fun i => (v i).2) hz (hv.right n)
  have fixed := EntryOn.choose (left.and_bool right) (EntryOn.one q) (EntryOn.zero q)
  refine (fresh.mul fixed).of_eq fun i => ?_
  change _ = _ * (QIT.Classical.basisState ((d i).finish (z i))).matrix (u i).2 (v i).2
  rw [QIT.Classical.basisState_matrix,Matrix.single_apply]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  simp only [eq_comm]

end Noncomputability
end

/- Noncomputability.SiteEntries -/
section
/-! # A matrix-unit formula for the full one-use comparison branch -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout ReferencePurity
open scoped Matrix Kronecker Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 1500000

variable {b k : ℕ} {p : ℝ} {C : Ports b}

private theorem quiet_entry (U : Signs b) (H : AddSubgroup (Mask.Dual (widths b)))
    (N : LocalMap b) (h : quiet U H N) (i j : Atom b) (z : PortData b) (u v : Atom b) :
    N.map (Matrix.single i j 1) (z,u) (z,v) =
      if z = 0 then noiseMap U H (Matrix.single i j 1) u v else 0 := by
  change ReferencePurity.block (N.map (Matrix.single i j 1)) z z u v = _
  rw [h]
  by_cases hz : z = 0 <;> simp [hz]

private theorem first_entry_at (J : Gates C) (x : FinePort b k) (s : Seed b k)
    (S : Finset Site) (N : LocalMap b) (first : firstOutput J.U J.Ψ J.χ S s N)
    (mode : s.1 = (portTrialReport x.1).1.1)
    (hash : s.2.1 = x.1.1.2.2.2)
    (mask : S = if x.1.1.2.1 then univ else x.1.1.1)
    (i j : Atom b) (z : PortData b) (u v : Atom b) :
    N.map (Matrix.single i j 1) (z,u) (z,v) = firstEntry J x i j z u v := by
  dsimp only [firstEntry]
  by_cases active : x.1.2.1 = true ∧ x.1.1.2.1 = false ∧ x.1.1.1 = ∅
  · rw [if_pos active]
    have a : s.1 = .inl (some x.1.1.2.2.1) := by
      simpa [portTrialReport, active.1, active.2.1, active.2.2] using mode
    unfold firstOutput at first
    rw [a] at first
    have report : ReferencePurity.block (N.map (Matrix.single i j 1)) z z =
        ((J.Ψ s.2.1 x.1.1.2.2.1).map (Matrix.single i j 1) z z) • J.χ.matrix :=
      first _ _ _
    let P := payloadProjector C.control C.helper
    have tr (y : Word b) :
        (P y * Matrix.single i j 1 * (P y)ᴴ).trace = P y j i := by
      have square : (P y)ᴴ * P y = P y := by
        rw [show (P y)ᴴ = P y from payload_projector_adjoint _ _ _, payload_projector_mul,
          if_pos rfl]
      rw [Matrix.trace_mul_cycle, square, Matrix.trace_mul_comm,
        Matrix.trace_single_mul, one_smul]
    change ReferencePurity.block (N.map (Matrix.single i j 1)) z z u v = _
    rw [report, Matrix.smul_apply, smul_eq_mul, J.report, if_pos rfl, hash]
    exact congrArg (· * J.χ.matrix u v) (sum_congr rfl fun y _ => by
      split <;> first | exact tr y | rfl)
  · rw [if_neg active, ← mask]
    apply quiet_entry J.U _ N
    unfold firstOutput at first
    rw [mode] at first
    by_cases full : x.1.1.2.1 = true ∨ .inr () ∈ x.1.1.1
    · simpa only [portTrialReport, if_pos full] using first
    · simpa only [portTrialReport, if_neg full, if_neg active] using first

private theorem second_entry_at (J : Gates C) (x : FinePort b k) (s : Seed b k)
    (R : Mask.Flag (widths b)) (N : LocalMap b) (second : secondOutput J.V J.Φ R s N)
    (mode : s.1 = .inl (if x.1.2.2 then some true else none))
    (mask : R = if x.1.2.2 then C.R x.2.2.2.1.1 else x.2.2.2.1.2)
    (i j : Atom b) (z : PortData b) (u v : Atom b) :
    N.map (Matrix.single i j 1) (z,u) (z,v) = secondEntry J x i j z u v := by
  dsimp only [secondEntry]
  rw [secondOutput, mode, mask] at second
  by_cases switched : x.1.2.2 = true
  · rw [if_pos switched, if_pos rfl, if_pos switched] at second
    rw [if_pos switched]
    change ReferencePurity.block (N.map (Matrix.single i j 1)) z z u v = _
    rw [second, J.store, if_pos rfl]
    by_cases hz : z.2 = 0 <;> simp [hz]
  · rw [if_neg switched, if_neg (by simp), if_neg switched] at second
    rw [if_neg switched]
    exact quiet_entry J.V _ N second i j z u v

private theorem parallel_entry (L R : LocalMap b) (i j : Pair b)
    (z w : PortData b) (u v : Pair b) :
    (parallelRead L R).map (Matrix.single i j 1) ((z,w),u) ((z,w),v) =
      L.map (Matrix.single i.1 j.1 1) (z,u.1) (z,v.1) *
      R.map (Matrix.single i.2 j.2 1) (w,u.2) (w,v.2) := by
  let e := Equiv.prodProdProdComm (PortData b) (Atom b) (PortData b) (Atom b)
  have move (M : QIT.CMatrix ((PortData b × Atom b) × PortData b × Atom b)) (x y) :
      (QIT.Channel.reindex e).map M x y = M (e.symm x) (e.symm y) := by
    simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [QIT.ReferenceIsometry.ofEquiv, ← Equiv.symm_apply_eq]
  change (QIT.Channel.reindex e).map ((L.prod R).map (Matrix.single i j 1)) _ _ = _
  obtain ⟨a,c⟩ := i
  obtain ⟨a',c'⟩ := j
  rw [move, QIT.single_prod_eq_kronecker_single]
  erw [QIT.Channel.prod_map_kronecker L R (Matrix.single a a' 1) (Matrix.single c c' 1)]
  rfl

private theorem port_entry_at (J : Gates C) (valid : C.Valid p) (x : FineSite b k)
    (a : Fin k) (N : PairMap b)
    (h : AtPort J (chosen C valid (singleSitePort x).2) (initialCoins (singleSitePort x).2) a N)
    (i j : Pair b) (z w : PortData b) (u v : Pair b) :
    N.map (Matrix.single i j 1) ((z,w),u) ((z,w),v) =
      firstEntry J (x a) i.1 j.1 z u.1 v.1 * secondEntry J (x a) i.2 j.2 w u.2 v.2 := by
  let s := (singleSitePort x).2
  let ω := s.1.1.1
  have view := single_site_view x a
  have trial : trialAt ω a = (x a).1 := congrArg Prod.fst view
  have extra : s.2 a = (x a).2.2.2.1 := congrArg (fun f => f.2.2.2.1) view
  have modes := (trial_at_report ω a).symm.trans (congrArg portTrialReport trial)
  have hash := congrArg Prod.snd modes
  have mask : BellDraw.mask ω a = if (x a).1.1.2.1 then univ else (x a).1.1.1 := by
    rw [← trial]
    ext q
    by_cases h : a ∈ ω.1.2.1 <;>
      simp [trialAt, BellDraw.mask, firstMask, Mask.mem_portSet, h]
  have right : picked C ω s.2 a =
      if (x a).1.2.2 then C.R (x a).2.2.2.1.1 else (x a).2.2.2.1.2 := by
    have sw : decide (a ∈ switches ω) = (x a).1.2.2 := congrArg (fun t => t.2.2) trial
    simp only [picked, extra, ← sw, decide_eq_true_eq]
  obtain ⟨L,R,left,second,rfl⟩ := h
  rw [parallel_entry]
  exact congrArg₂ (· * ·)
    (first_entry_at J (x a) _ _ L left (congrArg (fun t => t.1.1) modes)
      hash mask i.1 j.1 z u.1 v.1)
    (second_entry_at J (x a) _ _ R second (congrArg (fun t => t.1.2) modes)
      right i.2 j.2 w u.2 v.2)

/-- The prepared part depends only on the two classical reports. Both
quantum residuals retain their off-diagonal entries. -/
theorem site_step_entry (J : Gates C) (valid : C.Valid p)
    (x : FineSite b k) (Y : Branch b k (Pair b))
    (h : AtBlock J (chosen C valid (singleSitePort x).2) (initialCoins (singleSitePort x).2) Y)
    (d : PortRule 0 k k) (i j : SiteInput b k) (u v : SiteRecord b k) :
    (siteStep d Y).map (Matrix.single i j 1) u v =
      ∑ z : PortReports b k, (∏ a : Fin k,
        firstEntry J (x a) (i a).1 (j a).1 (z.1 a) (u.2 a).1 (v.2 a).1 *
        secondEntry J (x a) (i a).2 (j a).2 (z.2 a) (u.2 a).2 (v.2 a).2) *
          (prepareRecord d z).matrix u.1 v.1 := by
  obtain ⟨N,localMaps,along⟩ := h
  have reindex : (localBranch Y).map (Matrix.single i j 1) =
      Y.map (Matrix.single (localBranchInput b k i) (localBranchInput b k j) 1) :=
    congrArg Y.map (QIT.MatrixMap.ofReferenceIsometry_ofInjective_single
      (localBranchInput b k) (localBranchInput b k).injective i j)
  refine (prepare_side_entry (prepareRecord d) (localBranch Y) (Matrix.single i j 1) u v).trans ?_
  refine sum_congr rfl fun z _ => congrArg (· * (prepareRecord d z).matrix u.1 v.1) ?_
  rw [reindex, along, localBranchInput, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact prod_congr rfl fun a _ => port_entry_at J valid x a (N a) (localMaps a)
    (i a) (j a) (z.1 a) (z.2 a) (u.2 a) (v.2 a)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.StepProgram -/
section
/-! # Uniform entries of the channel conditioned on one public draw -/

namespace Noncomputability
open Nat.Partrec Sampling Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {I A : Type} [Primcodable A] {q : I → A} {t : I → Stage}
    {T : Code → PermutationTest} (a : StageGraphs T) (S : ∀ s, a.selectedAt s)
    (e : FlagNumbering)

theorem StageGraphs.step_on (ht : ComputedOn q t)
    (x : ∀ s, FineSite (a.bitsAt (t s)) (a.k (t s).1))
    (i j : ∀ s, a.inputAt (t s)) (u v : ∀ s, SiteRecord (a.bitsAt (t s)) (a.k (t s).1))
    (hx : ComputedOn q (fun s => (e.fineSiteNumber (a.bitsAt (t s)) (a.k (t s).1)).index (x s)))
    (hi : ComputedOn q (fun s => (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (i s)))
    (hj : ComputedOn q (fun s => (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (j s)))
    (hu : ComputedOn q (fun s => (recordNumber (a.bitsAt (t s)) (a.k (t s).1)).index (u s)))
    (hv : ComputedOn q (fun s => (recordNumber (a.bitsAt (t s)) (a.k (t s).1)).index (v s))) :
    EntryOn q (fun s =>
      let g := a.G (t s).1
      let d := singleRule (S (t s)).C (S (t s)).valid g.S g.H (x s)
      (siteStep d ((S (t s)).Y (x s))).map (Matrix.single (i s) (j s) 1) (u s) (v s)) := by
  have hb := ht.comp a.bitsAt_comp
  have hk := ht.comp (a.size_comp.comp Computable.fst)
  let Z := fun s => reportsNumber (a.bitsAt (t s)) (a.k (t s).1)
  have hz := ComputedOn.last q Z
  have n := hb.input_size hk
  have hprod := a.port_product_on S e (ht.weaken Z) (fun y => x y.1)
    (fun y => i y.1) (fun y => j y.1) (fun y => y.2)
    (fun y => (u y.1).2) (fun y => (v y.1).2)
    (hx.weaken Z) (hi.weaken Z) (hj.weaken Z) hz
    ((hu.right n).weaken Z) ((hv.right n).weaken Z)
  have reads := single_rule_reads a e (ht.weaken Z) S (fun y => x y.1) (hx.weaken Z)
  have hrec := reads.prepared_entry (hb.weaken Z) (hk.weaken Z) (fun y => y.2)
    (fun y => (u y.1).1) (fun y => (v y.1).1) hz
    ((hu.left n).weaken Z) ((hv.left n).weaken Z)
  let term := fun s (z : PortReports (a.bitsAt (t s)) (a.k (t s).1)) =>
    let R := S (t s)
    let g := a.G (t s).1
    let d := singleRule R.C R.valid g.S g.H (x s)
    (∏ l, firstEntry R.J (x s l) (i s l).1 (j s l).1 (z.1 l) ((u s).2 l).1 ((v s).2 l).1 *
      secondEntry R.J (x s l) (i s l).2 (j s l).2 (z.2 l) ((u s).2 l).2 ((v s).2 l).2) *
      (prepareRecord d z).matrix (u s).1 (v s).1
  refine (EntryOn.sum Z (hb.reports_size hk) (u := term) (hprod.mul hrec)).of_eq fun s => ?_
  let R := S (t s)
  exact (site_step_entry R.J R.valid (x s) _ (R.build (x s)) _ (i s) (j s) (u s) (v s)).symm

end Noncomputability
end

/- Noncomputability.ComparisonProgram -/
section
/-! # Computing the entire comparison channel from its indices -/

namespace Noncomputability
open Nat.Partrec Sampling Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {I A : Type} [Primcodable A] {q : I → A} {t : I → Stage}
    {T : Code → PermutationTest} (a : StageGraphs T) (S : ∀ s, a.selectedAt s)
    (e : FlagNumbering)

theorem StageGraphs.selected_entry_on (ht : ComputedOn q t)
    (i j : ∀ s, a.inputAt (t s)) (u v : ∀ s, a.outputAt (t s))
    (hi : ComputedOn q (fun s => (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (i s)))
    (hj : ComputedOn q (fun s => (inputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (j s)))
    (hu : ComputedOn q (fun s => (e.outputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (u s)))
    (hv : ComputedOn q (fun s => (e.outputNumber (a.bitsAt (t s)) (a.k (t s).1)).index (v s))) :
    EntryOn q (fun s => (S (t s)).Q.map (Matrix.single (i s) (j s) 1) (u s) (v s)) := by
  have hb := ht.comp a.bitsAt_comp
  have hk := ht.comp (a.size_comp.comp Computable.fst)
  have n := hb.record_size hk
  have x := hu.left n
  have y := hv.left n
  have same := ComputedOn.same_index (q := q)
    (fun s => e.fineSiteNumber (a.bitsAt (t s)) (a.k (t s).1))
    (fun s => (u s).1) (fun s => (v s).1) x y
  have mass := EntryOn.fine_site_mass a e ht (x := fun s => (u s).1) x
  have branch := a.step_on S e ht (fun s => (u s).1) i j
    (fun s => (u s).2) (fun s => (v s).2) x hi hj (hu.right n) (hv.right n)
  refine (EntryOn.branch same (mass.mul branch) (EntryOn.zero q)).of_eq fun s => ?_
  exact ((S (t s)).flags (i s) (j s) (u s).1 (v s).1 (u s).2 (v s).2).symm

theorem StageGraphs.selected_entries :
    a.Entries S (fun t => e.outputNumber (a.bitsAt t) (a.k t.1)) := by
  let input := fun s : Stage => inputNumber (a.bitsAt s) (a.k s.1)
  let output := fun s : Stage => e.outputNumber (a.bitsAt s) (a.k s.1)
  let args := fun z : (Σ s : Stage, a.inputAt s × a.outputAt s × a.inputAt s × a.outputAt s) =>
    (z.1, (input z.1).index z.2.1, (output z.1).index z.2.2.1,
      (input z.1).index z.2.2.2.1, (output z.1).index z.2.2.2.2)
  have h := ComputedOn.input args
  have h₁ := h.comp Computable.snd
  have h₂ := h₁.comp Computable.snd
  have h₃ := h₂.comp Computable.snd
  obtain ⟨E,hE,eq⟩ := a.selected_entry_on S e (q := args) (t := fun z => z.1)
    (h.comp Computable.fst) (fun z => z.2.1) (fun z => z.2.2.2.1)
    (fun z => z.2.2.1) (fun z => z.2.2.2.2)
    (h₁.comp Computable.fst) (h₃.comp Computable.fst)
    (h₂.comp Computable.fst) (h₃.comp Computable.snd)
  exact ⟨E,hE,fun s i j u v => eq ⟨s,i,u,j,v⟩⟩

theorem comparison_construction : ComparisonConstruction := by
  obtain ⟨f⟩ := flag_numbering
  apply comparisons_from_entries
  intro T _ a S
  exact ⟨_,a.selected_entries S f⟩

end Noncomputability
end

/- Noncomputability.EffectiveChannels -/
section
/-! # The effective channel family and the reduction to finite permutation tests -/

namespace Noncomputability
open Asymptotics Nat.Partrec Filter Sampling Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem effective_entropy_simulation {T : Code → PermutationTest} (desc : DescribedTests T) :
    ∃ d : ReadoutFamily, Described d.N ∧
      Computable (fun i => (d.N i).input) ∧ Computable (fun i => (d.N i).output) ∧
      Effective (d.threshold T) ∧ d.Bell T ∧ d.Blocks T ∧ ∀ c, ∀ᶠ j in atTop,
        (∀ m, (d.N (c,j)).h m - d.B (c,j) - tau (d.x (c,j)) * (1 - (T c).blockScore m) ∈
          Set.Icc (-lowerError (d.k c) (d.Δ c)) (d.slack c (T c))) ∧
        (d.N (c,j)).hInf - d.B (c,j) - tau (d.x (c,j)) * (1 - (T c).value) ∈
          Set.Icc (-lowerError (d.k c) (d.Δ c)) (d.slack c (T c)) := by
  obtain ⟨a⟩ := stage_graphs desc
  obtain ⟨N,D,code,dim,out⟩ := outputs_of_comparisons comparison_construction T desc a
  have pos (i : Stage) := (a.scale_bounds i).1
  let d := a.readout N D pos a.growth
  obtain ⟨registers,states⟩ := a.registers N D out pos a.growth
  have bell := d.bell_of_registers T registers
  have blocks : d.Blocks T := fun c => Eventually.of_forall fun j => states (c,j)
  refine ⟨d,code,?_,?_,a.effective N dim pos a.growth,bell,blocks,?_⟩
  · obtain ⟨s,hs,enc⟩ := code
    refine (Computable.fst.comp hs).of_eq fun i => ?_
    obtain ⟨_,eq,_⟩ := enc i
    rw [eq]
    rfl
  · obtain ⟨s,hs,enc⟩ := code
    refine (Computable.fst.comp (Computable.snd.comp hs)).of_eq fun i => ?_
    obtain ⟨_,eq,_⟩ := enc i
    rw [eq]
    rfl
  · intro c
    exact (d.uniform_entropy T bell blocks c).and (d.regularized_entropy T bell blocks c)

theorem noncomputability_of_hard_tests (tests : HardTests) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  exact from_tests_and_comparisons tests comparison_construction

end Noncomputability
end


