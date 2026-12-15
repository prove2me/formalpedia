-- Prove2me | Definitions.hex_18.hex_05.Def_NCEntropy42
-- name    : NCEntropy42
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:27:01.32982+00:00
-- url     : https://prove2.me/theorems/18051c51-9c40-558c-9bef-a9ff7f8546c2
-- title:
--   Rational entries for the test and the switched masks
-- statement:
--   The test table determines an acceptance effect on the numbered symbol pairs. The local flags determine the nomination, eligibility and width decisions by finite tests. Rational formulas for the surviving Pauli coefficients, including the signs of the sector corrections, compute the entries of the ordinary and switched instruments.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.QueryCode, Noncomputability.PassProgram, Noncomputability.EntryReduction, Noncomputability.FlagNumberingModel.

import Definitions.hex_d2.hex_ca.Def_NCEntropy41
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.SuccPred

/- Noncomputability.QueryCode -/
section
/-! # Lookup of the test probability from the numbered symbol pairs -/

namespace Noncomputability
open Nat.Partrec Sampling.Pivot.ReportDraw
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

/-- A missing representative denotes the empty word. -/
private def queryDigit (x : ℕ × ℕ × Option ℕ) : ℕ :=
  Option.casesOn x.2.2 1 fun i =>
    let n := 2 ^ x.1
    let v := Binary.digit (n*n) x.2.1 i
    if v / n = v % n then 1 else 0

open Primrec in
private theorem queryDigit_rec : Primrec queryDigit := by
  let w : (ℕ × ℕ × Option ℕ) × ℕ → ℕ := fun z => 2 ^ z.1.1
  have hw : Primrec w := Binary.pow_rec.comp (const 2) (fst.comp fst)
  have hv := Binary.digit_rec (nat_mul.comp hw hw) (fst.comp (snd.comp fst)) snd
  exact option_casesOn (snd.comp snd) (const 1)
    (Primrec.ite (Primrec.eq.comp (nat_div.comp hv hw) (nat_mod.comp hv hw))
      (const 1) (const 0)).to₂

open Computable in
private theorem pack_comp {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => Binary.pack 2 (n a) (f a)) := by
  let g (a : α) (j : ℕ) := f a j * 2^j
  have hg : Computable₂ g :=
    (Primrec.nat_mul.to_comp.comp (hf.comp fst snd)
      (Binary.pow_rec.to_comp.comp (const 2) snd)).to₂
  unfold Binary.pack
  refine (Computable.nat_rec (σ := ℕ) (h := fun a z => z.2 + g a z.1) hn
    (const 0) (Primrec.nat_add.to_comp.comp (snd.comp snd)
      (hg.comp fst (fst.comp snd))).to₂).of_eq ?_
  intro a
  induction n a with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + g a j) ih

private theorem table_read {T : PermutationTest} {c : TestCode} (h : EncodesTest c T)
    (r : Fin T.queries → Bool) (f : ℕ → ℕ)
    (digits : ∀ j : Fin T.queries, f j.val = if r j then 1 else 0) :
    (c.2.2.getD (Binary.pack 2 T.queries f) (0,0,0)).rat = T.table r := by
  obtain ⟨q,tbl,eq⟩ := h.2.2
  let w : Sharing.Word T.queries := fun j => if r j then 1 else 0
  let u := Binary.wordEquiv T.queries w
  have idx : Binary.pack 2 T.queries f = u.val := by
    apply Binary.pack_word
    intro j
    rw [digits]
    cases hj : r j <;> simp [w,hj, show (1 : ZMod 2).val = 1 by decide]
  have bits (j : Fin T.queries) : u.val.testBit j.val = r j := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change decide (Binary.bit (Binary.wordEquiv T.queries w).val j.val = 1) = r j
    rw [Binary.bit_eq]
    cases hj : r j <;> simp [w,hj, show (1 : ZMod 2).val = 1 by decide]
  have get : (List.ofFn q).getD u.val (0,0,0) = q u := by
    simp [List.getD_eq_getElem?_getD, u.isLt]
  rw [tbl, idx, get, eq u, funext bits]

private theorem query_read {k b : ℕ} {s : ℕ} (z : Fin k → Symbols b)
    (digits : ∀ i : Fin k,
      let n := 2 ^ b
      let v := Binary.digit (n*n) s i.val
      v / n = (Binary.wordEquiv b (z i).1).val ∧
      v % n = (Binary.wordEquiv b (z i).2).val)
    (i : Option (Fin k)) :
    queryDigit (b,s,i.map Fin.val) =
      if i.elim true (fun j => decide ((z j).1 = (z j).2)) then 1 else 0 := by
  cases i with
  | none => rfl
  | some j =>
    let n : ℕ := 2^b
    let v := Binary.digit (n*n) s j.val
    change (if v/n = v%n then 1 else 0) = if decide ((z j).1 = (z j).2) then 1 else 0
    refine if_congr ?_ rfl rfl
    have eq := digits j
    rw [decide_eq_true_eq, eq.1, eq.2, Fin.val_inj, Equiv.apply_eq_iff_eq]

set_option maxHeartbeats 120000 in

theorem StageGraphs.query_value {T : Code → PermutationTest} (a : StageGraphs T)
    (desc : DescribedTests T) :
    ∃ f : Stage × ℕ → Fraction, Computable f ∧
      ∀ (t : Stage) (s : ℕ) (z : Fin (a.k t.1) → Symbols (a.bitsAt t)),
      (∀ i : Fin (a.k t.1),
        let n := 2 ^ (a.bitsAt t)
        let v := Binary.digit (n*n) s i.val
        v / n = (Binary.wordEquiv (a.bitsAt t) (z i).1).val ∧
        v % n = (Binary.wordEquiv (a.bitsAt t) (z i).2).val) →
      (f (t,s)).rat = (T t.1).table (queryBits (T t.1) (a.reps t.1) z) := by
  obtain ⟨code,hc,correct⟩ := desc
  let d (x : Stage × ℕ) (j : ℕ) :=
    queryDigit (a.bitsAt x.1,x.2,a.reference (x.1.1,j))
  have hd : Computable₂ d :=
    (queryDigit_rec.to_comp.comp
      ((a.bitsAt_comp.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair
          (a.reference_comp.comp ((Computable.fst.comp
            (Computable.fst.comp Computable.fst)).pair Computable.snd))))).to₂
  have input : Computable (fun x : Stage × ℕ => code x.1.1) :=
    hc.comp (Computable.fst.comp Computable.fst)
  have count : Computable (fun x : Stage × ℕ => (T x.1.1).queries) := by
    refine (Primrec.list_length.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp input))).of_eq ?_
    intro x
    simp [(correct x.1.1).2.1]
  let f (x : Stage × ℕ) := (code x.1.1).2.2.getD
    (Binary.pack 2 (T x.1.1).queries (d x)) (0,0,0)
  have hf : Computable f := (Primrec.list_getD ((0,0,0) : Fraction)).to_comp.comp
    (Computable.snd.comp (Computable.snd.comp input)) (pack_comp count hd)
  refine ⟨f, hf, ?_⟩
  intro t s z digits
  refine table_read (correct t.1) (queryBits (T t.1) (a.reps t.1) z) (d (t,s)) ?_
  intro j
  change queryDigit (a.bitsAt t,s,a.reference (t.1,j.val)) =
    if queryBits (T t.1) (a.reps t.1) z j then 1 else 0
  rw [a.labels]
  exact query_read (s := s) z digits (a.reps t.1 j)

end Noncomputability
end

/- Noncomputability.PassProgram -/
section
/-! # A single exact entry program for the acceptance effect at all stages -/

namespace Noncomputability
open Nat.Partrec Layout Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {I A : Type} [Primcodable A] {q : I → A} {t : I → Stage}
    {T : Code → PermutationTest} (a : StageGraphs T)

theorem StageGraphs.query_on (desc : DescribedTests T) (ht : ComputedOn q t)
    (z : ∀ i, Fin (a.k (t i).1) → Symbols (a.bitsAt (t i)))
    (hz : ComputedOn q (fun i => (symbolRows (a.bitsAt (t i)) (a.k (t i).1)).index (z i))) :
    EntryOn q (fun i => ((T (t i).1).table
      (queryBits (T (t i).1) (a.reps (t i).1) (z i)) : ℂ)) := by
  obtain ⟨f,hf,eq⟩ := a.query_value desc
  refine ((ht.pair hz).comp hf).entry.of_eq fun i => ?_
  congr 1
  apply eq
  intro j
  have v := (symbolNumber (a.bitsAt (t i))).at_index (z i) j
  let e := Numbering.word (a.bitsAt (t i))
  change (Binary.digit (symbolNumber (a.bitsAt (t i))).size
    ((symbolRows _ _).index (z i)) j.val / e.size = e.index (z i j).1) ∧
    (Binary.digit (symbolNumber (a.bitsAt (t i))).size
    ((symbolRows _ _).index (z i)) j.val % e.size = e.index (z i j).2)
  unfold symbolRows
  rw [v]
  exact ⟨e.left e _, e.right e _⟩

theorem StageGraphs.pass_on (desc : DescribedTests T) (C : ∀ s, Ports (a.bitsAt s))
    (hL : ∀ s, (C s).control = L (a.bitsAt s)) (hW : ∀ s, (C s).helper = W (a.bitsAt s))
    (ht : ComputedOn q t) (x y : ∀ i, a.inputAt (t i))
    (hx : ComputedOn q (fun i => (inputNumber (a.bitsAt (t i)) (a.k (t i).1)).index (x i)))
    (hy : ComputedOn q (fun i => (inputNumber (a.bitsAt (t i)) (a.k (t i).1)).index (y i))) :
    EntryOn q (fun i => passEntry (C (t i)) (T (t i).1) (a.reps (t i).1) (x i) (y i)) := by
  have hb := ht.comp a.bitsAt_comp
  have hk := ht.comp (a.size_comp.comp Computable.fst)
  let Z := fun i => symbolRows (a.bitsAt (t i)) (a.k (t i).1)
  have hs : ComputedOn q (fun i => (symbolNumber (a.bitsAt (t i))).size) :=
    hb.word_size.pair_size hb.word_size
  have hp : ComputedOn q (fun i => (pairNumber (a.bitsAt (t i))).size) :=
    hb.atom_size.pair_size hb.atom_size
  have hz := ComputedOn.last q Z
  unfold passEntry
  refine EntryOn.sum Z (hs.array_size hk) ?_
  refine EntryOn.mul ?_ (a.query_on desc (ht.weaken Z) (fun i => i.2) hz)
  let K := fun i : (Σ i, Fin (a.k (t i).1) → Symbols (a.bitsAt (t i))) =>
    Numbering.fin (a.k (t i.1).1)
  have hj := ComputedOn.last (extend q Z) K
  refine EntryOn.prod K (hk.weaken Z) ?_
  refine atom_effect_entry ((hb.weaken Z).weaken K) (fun s => C (t s.1.1))
    (fun s => hL _) (fun s => hW _)
    (fun s => s.1.2 s.2) (fun s => y s.1.1 s.2) (fun s => x s.1.1 s.2) ?_ ?_ ?_
  · exact (hz.weaken K).lookup ((hs.weaken Z).weaken K) (fun s => s.2) hj
  · exact ((hy.weaken Z).weaken K).lookup ((hp.weaken Z).weaken K) (fun s => s.2) hj
  · exact ((hx.weaken Z).weaken K).lookup ((hp.weaken Z).weaken K) (fun s => s.2) hj

theorem StageGraphs.pass_program (desc : DescribedTests T) (C : ∀ s, Ports (a.bitsAt s))
    (hL : ∀ s, (C s).control = L (a.bitsAt s)) (hW : ∀ s, (C s).helper = W (a.bitsAt s)) :
    ∃ P : Stage × ℕ × ℕ → Fraction, Computable P ∧
      ∀ t (i j : a.inputAt t), passEntry (C t) (T t.1) (a.reps t.1) i j =
        ((P (t, (inputNumber (a.bitsAt t) (a.k t.1)).index i,
          (inputNumber (a.bitsAt t) (a.k t.1)).index j)).rat : ℂ) := by
  let e := fun s : Stage => inputNumber (a.bitsAt s) (a.k s.1)
  let args := fun z : (Σ s : Stage, a.inputAt s × a.inputAt s) =>
    (z.1, (e z.1).index z.2.1, (e z.1).index z.2.2)
  have h := ComputedOn.input args
  have pair := h.comp Computable.snd
  obtain ⟨P,hP,eq⟩ := a.pass_on (q := args) desc C hL hW (t := fun z => z.1)
    (h.comp Computable.fst) (fun z => z.2.1) (fun z => z.2.2)
    (pair.comp Computable.fst) (pair.comp Computable.snd)
  exact ⟨P,hP,fun t i j => eq ⟨t,i,j⟩⟩

end Noncomputability
end

/- Noncomputability.EntryReduction -/
section
/-! # One matrix-entry algorithm suffices for all capacity conclusions -/

namespace Noncomputability
open Asymptotics Nat.Partrec Filter Layout Sampling Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {T : Code → PermutationTest} {a : StageGraphs T}
    {S : ∀ t, a.selectedAt t} {e : ∀ t, Numbering (a.outputAt t)}

theorem StageGraphs.Entries.family (h : a.Entries S e) (desc : DescribedTests T) :
    Nonempty (ComparisonFamily a) := by
  obtain ⟨E,hE,entries⟩ := h
  obtain ⟨P,hP,pass⟩ := a.pass_program desc (fun t => (S t).C)
    (fun t => (S t).control) (fun t => (S t).helper)
  let input := fun t : Stage => inputNumber (a.bitsAt t) (a.k t.1)
  have pos (t : Stage) : 0 < (e t).size := by
    let inst := ((S t).Q.applyState (QIT.Classical.basisState 0)).nonempty
    rw [Numbering.size_eq]
    exact Fintype.card_pos
  refine ⟨{
    D := a.outputAt
    z := fun t => (e t).equiv.symm ⟨0,pos t⟩
    C := fun t => (S t).C
    Q := fun t => (S t).Q
    compare := fun t => a.selected_comparison t (S t)
    n := fun t => (input t).size
    d := fun t => (e t).size
    e := fun t => (input t).equiv.symm
    f := fun t => (e t).equiv.symm
    zero := fun t => ?_
    E := E
    P := P
    nc := a.input_dim.of_eq fun t => (input t).size_eq.symm
    dc := a.comparison_dim.of_eq fun t => (e t).size_eq.symm
    ec := hE
    pc := hP
    entries := entries
    pass := pass }⟩
  simp

theorem StageGraphs.Entries.noncomputability (h : a.Entries S e) (desc : DescribedTests T)
    (perfect : ∀ t, (t.eval 0).Dom ↔ (T t).value = 1) :
    (∀ f : ℕ → ℝ, Effective f → f =o[atTop] logScale →
      ¬Estimable Channel.Q f AllChannels ∧ ¬Estimable Channel.P f AllChannels ∧
      ¬Estimable Channel.C f AllChannels ∧ ¬Estimable Channel.hInf f AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ f : ℕ → ℝ, Effective f → f =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q f (CloseRates δ) ∧ ¬Estimable Channel.P f (CloseRates δ) ∧
      ¬Estimable Channel.C f (CloseRates δ)) := by
  obtain ⟨c⟩ := h.family desc
  exact c.noncomputability perfect

theorem comparisons_from_entries
    (build : ∀ (T : Code → PermutationTest), DescribedTests T → ∀ (a : StageGraphs T)
      (S : ∀ t, a.selectedAt t), ∃ e, a.Entries S e) :
    ComparisonConstruction := by
  intro T desc a
  let S := fun t => Classical.choice (a.selected_exists t)
  obtain ⟨e,h⟩ := build T desc a S
  exact h.family desc

end Noncomputability
end

/- Noncomputability.FlagNumberingModel -/
section
/-! # Coordinates for the random choices of one port -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

/-- The rows of a matrix of the second mask are indexed by joined shift and phase bits. -/
def blockCode (d : ℕ) (M : Mask.Change d) : ℕ :=
  (Binary.rowsEquiv (d+d) (2^(d+d)) fun j =>
    Graph.join d (M ((Graph.join d).symm ((Binary.wordEquiv (d+d)).symm j)))).val

/-- Use one numbering for every occurrence of each alphabet, including the
dormant choices. The two lookup programs need only work on valid indices. -/
structure FlagNumbering where
  hash : ∀ b, Hash b ≃ Fin (Fintype.card (Hash b))
  half : ∀ b, Mask.Flag (Graph.widths b) ≃ Fin (Fintype.card (Mask.Flag (Graph.widths b)))
  hashRead : ℕ × ℕ × ℕ → ℕ
  halfTable : Graph.Site → ℕ × ℕ → ℕ
  hash_rec : Primrec hashRead
  half_rec : ∀ i, Primrec (halfTable i)
  hash_eq : ∀ b (h : Hash b) (x : Word b),
    hashRead (b,(hash b h).val,(Binary.wordEquiv b x).val) =
      (Binary.wordEquiv (b/2) (h.map x)).val
  half_eq : ∀ b (g : Mask.Flag (Graph.widths b)) i,
    halfTable i (b,(half b g).val) = blockCode (Graph.widths b i) (g i)

def boolNumber : Numbering Bool := ⟨2, finTwoEquiv.symm⟩

def maskNumber : Numbering (Finset Graph.Site) := ⟨_, Fintype.equivFin _⟩

def proposalNumber (k : ℕ) : Numbering (Option (Fin k)) := ⟨k+1,(finSuccEquiv k).symm⟩

def decisionNumber (k : ℕ) : Numbering (Decision k) :=
  boolNumber.pair (boolNumber.pair (proposalNumber k))

namespace FlagNumbering
variable (e : FlagNumbering)

def hashNumber (b : ℕ) : Numbering (Hash b) := ⟨_, e.hash b⟩

def halfNumber (b : ℕ) : Numbering (Mask.Flag (Graph.widths b)) := ⟨_, e.half b⟩

def trialNumber (b : ℕ) : Numbering (PortTrial b) :=
  (maskNumber.pair (boolNumber.pair (boolNumber.pair (e.hashNumber b)))).pair
    (boolNumber.pair boolNumber)

def finePortNumber (b k : ℕ) : Numbering (FinePort b k) :=
  (e.trialNumber b).pair (((decisionNumber k).pair (decisionNumber k)).pair
    ((e.hashNumber b).pair (((Numbering.fin 3).pair (e.halfNumber b)).pair boolNumber)))

def fineSiteNumber (b k : ℕ) : Numbering (FineSite b k) :=
  Numbering.array k (e.finePortNumber b k)

end FlagNumbering
end Noncomputability
end
end

/- Noncomputability.FineCoordinatesModel -/
section
/-! # Numerical data of the random choices at one port -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {I A : Type} [Primcodable A]

structure DecisionCoordinates (q : I → A) {k : I → ℕ}
    (x : ∀ i, Decision (k i)) : Prop where
  mark : ComputedOn q (fun i => (x i).1)
  keep : ComputedOn q (fun i => (x i).2.1)
  proposal : ComputedOn q (fun i => (x i).2.2.map Fin.val)

structure TrialCoordinates (e : FlagNumbering) (q : I → A) {b : I → ℕ}
    (x : ∀ i, PortTrial (b i)) : Prop where
  mask : ComputedOn q (fun i => maskNumber.index (x i).1.1)
  upgrade : ComputedOn q (fun i => (x i).1.2.1)
  widthBit : ComputedOn q (fun i => (x i).1.2.2.1)
  table : ComputedOn q (fun i => (e.hashNumber (b i)).index (x i).1.2.2.2)
  active : ComputedOn q (fun i => (x i).2.1)
  switched : ComputedOn q (fun i => (x i).2.2)

structure FineCoordinates (e : FlagNumbering) (q : I → A) {b k : I → ℕ}
    (x : ∀ i, FinePort (b i) (k i)) : Prop where
  trial : TrialCoordinates e q (fun i => (x i).1)
  left : DecisionCoordinates q (fun i => (x i).2.1.1)
  right : DecisionCoordinates q (fun i => (x i).2.1.2)
  otherTable : ComputedOn q (fun i => (e.hashNumber (b i)).index (x i).2.2.1)
  switchIndex : ComputedOn q (fun i => (x i).2.2.2.1.1.val)
  ordinary : ComputedOn q (fun i => (e.halfNumber (b i)).index (x i).2.2.2.1.2)
  check : ComputedOn q (fun i => (x i).2.2.2.2)

end Noncomputability
end
end

/- Noncomputability.FlagNumbering -/
section
/-! # Lookup programs for the two masks and the two hash tables -/
noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

private theorem code_table (d : ℕ) (M : Mask.Change d) :
    blockCode d M = ((Layout.blockEquiv d).symm M).val.val := by
  let t := ((Layout.blockEquiv d).symm M).val
  apply congrArg Fin.val
  apply (Binary.rowsEquiv (d+d) (2^(d+d))).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  have h := Layout.table_spec d M ((Graph.join d).symm ((Binary.wordEquiv (d+d)).symm j))
  dsimp only at h
  rw [AddEquiv.apply_symm_apply] at h
  rw [← h]
  change Layout.lookup (d+d) t.val ((Binary.wordEquiv (d+d)).symm j) =
    (Binary.rowsEquiv (d+d) (2^(d+d))).symm t j
  obtain ⟨w,hw⟩ := (Binary.rowsEquiv (d+d) (2^(d+d))).surjective t
  rw [← hw]
  simp [Layout.lookup, Fin.ofNat_eq_cast]

theorem FlagNumbering.read_flag (e : FlagNumbering)
    (b : ℕ) (g : Mask.Flag (Graph.widths b)) :
    Layout.readFlag e.halfTable b ((e.halfNumber b).index g) = g := by
  funext j
  change Layout.readBlock (Graph.widths b j) (e.halfTable j (b,(e.half b g).val)) = g j
  rw [e.half_eq, code_table, ← Layout.blockEquiv_apply, Equiv.apply_symm_apply]

theorem flag_numbering : Nonempty FlagNumbering := by
  obtain ⟨_,H,h,hr,hv⟩ := Switching.hash_index
  obtain ⟨_,G,u,ur,uv⟩ := Layout.flag_data
  exact ⟨H,G,h,u,hr,ur,hv,fun b g i => (uv b g i).trans (code_table _ _).symm⟩

theorem FlagNumbering.half_eval (e : FlagNumbering)
    (b : ℕ) (g : Mask.Flag (Graph.widths b)) (j : Graph.Site) (x : Mask.Block (Graph.widths b j)) :
    let d := Graph.widths b j
    Binary.row (d+d) (e.halfTable j (b, (e.halfNumber b).index g))
      ((Numbering.word (d+d)).index (Graph.join d x)) =
    (Numbering.word (d+d)).index (Graph.join d (g j x)) := by
  dsimp only [Numbering.index, Numbering.word, FlagNumbering.halfNumber]
  rw [e.half_eq, blockCode, Binary.row_eq]
  simp only [Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem FlagNumbering.finePort_size (e : FlagNumbering) :
    Primrec₂ fun b k => (e.finePortNumber b k).size := by
  open Primrec in
    let h := Switching.hashCard_rec
    let d := nat_mul.comp (const 2) (nat_mul.comp (const 2) (nat_add.comp Primrec.id (const 1)))
    let a := nat_mul.comp (const maskNumber.size)
      (nat_mul.comp (const 2) (nat_mul.comp (const 2) h))
    let t := nat_mul.comp a (const (2*2))
    let v := nat_mul.comp (nat_mul.comp (const 3) Layout.flag_data.1) (const 2)
    exact (nat_mul.comp (t.comp fst)
      (nat_mul.comp ((nat_mul.comp d d).comp snd) ((nat_mul.comp h v).comp fst))).to₂

theorem FlagNumbering.fineSite_size (e : FlagNumbering) :
    Primrec₂ fun b k => (e.fineSiteNumber b k).size := by
  exact (Binary.pow_rec.comp (e.finePort_size.comp Primrec.fst Primrec.snd) Primrec.snd).to₂

variable {I A : Type} [Primcodable A] {q : I → A} {b k : I → ℕ}

theorem ComputedOn.hash_apply (e : FlagNumbering)
    {h : ∀ i, Hash (b i)} {x : ∀ i, Word (b i)}
    (hb : ComputedOn q b)
    (hh : ComputedOn q (fun i => (e.hashNumber (b i)).index (h i)))
    (hx : ComputedOn q (fun i => (Numbering.word (b i)).index (x i))) :
    ComputedOn q (fun i => (Numbering.word (b i/2)).index ((h i).map (x i))) := by
  exact ((hb.pair (hh.pair hx)).comp e.hash_rec.to_comp).of_eq fun i => e.hash_eq _ (h i) (x i)

theorem ComputedOn.half_apply (e : FlagNumbering) (j : Graph.Site)
    {g : ∀ i, Mask.Flag (Graph.widths (b i))} {x : ∀ i, Mask.Block (Graph.widths (b i) j)}
    (hb : ComputedOn q b)
    (hg : ComputedOn q (fun i => (e.halfNumber (b i)).index (g i)))
    (hx : ComputedOn q (fun i =>
      let d := Graph.widths (b i) j
      (Numbering.word (d+d)).index (Graph.join d (x i)))) :
    ComputedOn q (fun i =>
      let d := Graph.widths (b i) j
      (Numbering.word (d+d)).index (Graph.join d (g i j (x i)))) := by
  have t := (hb.pair hg).comp (e.half_rec j).to_comp
  have d := hb.comp (Layout.width_rec Primrec.id j).to_comp
  have w := d.comp₂ d Primrec.nat_add.to_comp
  have v := (w.pair (t.pair hx)).comp
    (Binary.row_rec Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  exact v.of_eq fun i => e.half_eval _ (g i) j (x i)

theorem ComputedOn.bool_value {x : I → Bool}
    (h : ComputedOn q (fun i => boolNumber.index (x i))) :
    ComputedOn q x := by
  refine (h.comp₂ (ComputedOn.const q 1) Primrec.beq.to_comp).of_eq fun i => ?_
  cases x i <;> rfl

theorem ComputedOn.proposal_value {x : ∀ i, Option (Fin (k i))}
    (h : ComputedOn q (fun i => (proposalNumber (k i)).index (x i))) :
    ComputedOn q (fun i => (x i).map Fin.val) := by
  let f (j : ℕ) : Option ℕ := if j = 0 then none else some (j-1)
  have hf : Primrec f :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const none)
      (Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
  refine (h.comp hf.to_comp).of_eq fun i => ?_
  change f (((finSuccEquiv (k i)).symm (x i)).val) = _
  cases x i with
  | none => rw [finSuccEquiv_symm_none]; rfl
  | some t => rw [finSuccEquiv_symm_some]; simp [f]

end Noncomputability
end
end

/- Noncomputability.FineCoordinates -/
section
/-! # Projections from a numbered array of random choices -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {I A : Type} [Primcodable A] {q : I → A} {b k : I → ℕ}

theorem ComputedOn.mask_test {S : I → Finset Graph.Site}
    (h : ComputedOn q (fun i => maskNumber.index (S i)))
    (p : Finset Graph.Site → Bool) : ComputedOn q (fun i => p (S i)) := by
  have all : PrimrecPred (fun n : ℕ => ∀ s, n = maskNumber.index s → p s = true) := by
    apply Layout.finite_all
    intro s
    exact Layout.imp_rec (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.eq.comp (Primrec.const _) (Primrec.const _))
  refine (h.comp all.decide.to_comp).of_eq fun i => ?_
  have inj (s t : Finset Graph.Site) : maskNumber.index s = maskNumber.index t ↔ s = t := by
    rw [Numbering.index, Numbering.index, Fin.val_inj, Equiv.apply_eq_iff_eq]
  simp only [inj, forall_eq']
  cases p (S i) <;> rfl

theorem ComputedOn.decision_coordinates {x : ∀ i, Decision (k i)}
    (hk : ComputedOn q k)
    (h : ComputedOn q (fun i => (decisionNumber (k i)).index (x i))) :
    DecisionCoordinates q x := by
  have n := hk.comp₂ (ComputedOn.const q 1) Primrec.nat_add.to_comp
  have size := (ComputedOn.const q 2).comp₂ n Primrec.nat_mul.to_comp
  unfold decisionNumber at h
  have rest := h.right size
  exact ⟨(h.left size).bool_value,(rest.left n).bool_value,(rest.right n).proposal_value⟩

theorem ComputedOn.trial_coordinates (e : FlagNumbering)
    {x : ∀ i, PortTrial (b i)}
    (hb : ComputedOn q b)
    (h : ComputedOn q (fun i => (e.trialNumber (b i)).index (x i))) :
    TrialCoordinates e q x := by
  have H := hb.comp Switching.hashCard_rec.to_comp
  have B := ComputedOn.const q 2
  have first := B.comp₂ H Primrec.nat_mul.to_comp
  have second := B.comp₂ first Primrec.nat_mul.to_comp
  have both := B.comp₂ B Primrec.nat_mul.to_comp
  unfold FlagNumbering.trialNumber at h
  have a := h.left both
  have c := h.right both
  have u := a.right second
  have t := u.right first
  exact ⟨a.left second,(u.left first).bool_value,(t.left H).bool_value,t.right H,
    (c.left B).bool_value,(c.right B).bool_value⟩

theorem ComputedOn.fine_coordinates (e : FlagNumbering)
    {x : ∀ i, FinePort (b i) (k i)}
    (hb : ComputedOn q b) (hk : ComputedOn q k)
    (h : ComputedOn q (fun i => (e.finePortNumber (b i) (k i)).index (x i))) :
    FineCoordinates e q x := by
  have B := ComputedOn.const q 2
  have H := hb.comp Switching.hashCard_rec.to_comp
  have F := hb.comp Layout.flag_data.1.to_comp
  have T := (ComputedOn.const q 3).comp₂ F Primrec.nat_mul.to_comp
  have W := T.comp₂ B Primrec.nat_mul.to_comp
  have U := H.comp₂ W Primrec.nat_mul.to_comp
  have n := hk.comp₂ (ComputedOn.const q 1) Primrec.nat_add.to_comp
  have R := B.comp₂ n Primrec.nat_mul.to_comp
  have D := B.comp₂ R Primrec.nat_mul.to_comp
  have DD := D.comp₂ D Primrec.nat_mul.to_comp
  have V := DD.comp₂ U Primrec.nat_mul.to_comp
  unfold FlagNumbering.finePortNumber at h
  have y := h.right V
  have d := y.left U
  have u := y.right U
  have w := u.right W
  have t := w.left B
  exact ⟨trial_coordinates e hb (h.left V), decision_coordinates hk (d.left D),
    decision_coordinates hk (d.right D), u.left W, t.left F, t.right F, (w.right B).bool_value⟩

theorem ComputedOn.fine_at (e : FlagNumbering) {x : ∀ i, FineSite (b i) (k i)}
    (hb : ComputedOn q b) (hk : ComputedOn q k)
    (h : ComputedOn q (fun i => (e.fineSiteNumber (b i) (k i)).index (x i)))
    (j : ∀ i, Fin (k i)) (hj : ComputedOn q (fun i => (j i).val)) :
    FineCoordinates e q (fun i => x i (j i)) := by
  unfold FlagNumbering.fineSiteNumber at h
  exact fine_coordinates e hb hk (h.lookup (hb.comp₂ hk e.finePort_size.to_comp) j hj)

end Noncomputability
end
end

/- Noncomputability.FineSiteEntry -/
section
/-! # Exact probabilities for the complete comparison flags -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
open Sampling Sampling.Pivot

section
variable {I A : Type} [Primcodable A] {q : I → A} {b k : A → ℕ}
    {a p t d : A → ℝ} {w : A × ℕ → ℝ}

/-- Both nominated targets and abstention are read from the same row of rates. -/
private theorem decision_code (hk : Computable k) (ha : Named a) (ht : Named t) (hd : Named d)
    (hw : Named w) {x : ∀ i, Decision (k (q i))} (h : DecisionCoordinates q x) :
    ∃ f : A → ℝ, Named f ∧ ∀ i, f (q i) =
      decisionMass (a (q i)) (t (q i)) (d (q i)) (fun j => w (q i,j.val)) (x i) := by
  obtain ⟨u,hu,eu⟩ := h.mark
  obtain ⟨v,hv,ev⟩ := h.keep
  obtain ⟨r,hr,er⟩ := h.proposal
  have one : Named (fun _ : A => (1:ℝ)) := by simpa using Named.const (α := A) 1
  have empty : Computable (fun y => decide (r y = none)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const none)).decide.to_comp.comp hr
  have target : Computable (fun y => r y |>.getD 0) :=
    Primrec.option_getD.to_comp.comp hr (Computable.const 0)
  have rate := ha.mul (one.sub (ht.mul hd))
  have no := one.sub ((Named.finSum hk hw).div rate)
  have yes := (hw.comp (Computable.id.pair target)).div rate
  have bit := Named.cond hu ht (one.sub ht)
  have keep := Named.cond hv (one.sub hd) hd
  refine ⟨_, (bit.mul keep).mul (Named.cond empty no yes), fun i => ?_⟩
  cases e : (x i).2.2 <;>
    simp only [eu,ev,er,decisionMass,e,Option.map_none,Option.map_some,Option.getD,
      proposal,eligibleRate,decide_eq_true_eq,reduceCtorEq,if_true,if_false,id_eq]

private theorem trial_code (e : FlagNumbering) (hb : Computable b) (hp : Named p)
    {x : ∀ i, PortTrial (b (q i))} (h : TrialCoordinates e q x) :
    ∃ f : A → ℝ, Named f ∧ ∀ i, f (q i) = portTrialMass (p (q i)) (x i) := by
  obtain ⟨u,hu,eu⟩ := h.upgrade
  obtain ⟨v,hv,ev⟩ := h.active
  obtain ⟨w,hw,ew⟩ := h.switched
  have one : Named (fun _ : A => (1:ℝ)) := by simpa using Named.const (α := A) 1
  have two : Named (fun _ : A => (2:ℝ)) := by simpa using Named.const (α := A) 2
  have up : Named (fun _ : A => (3:ℝ)/5) := by simpa using Named.ratConst (α := A) (3/5)
  have sites := Named.const (α := A) (Fintype.card (Finset Graph.Site))
  have hashes := Named.nat (hashCard_rec.to_comp.comp hb)
  have first := (((Named.cond hu up (one.sub up)).div sites).div two).div hashes
  have second := (Named.cond hv hp (one.sub hp)).mul (Named.cond hw hp (one.sub hp))
  refine ⟨_, first.mul second, fun i => ?_⟩
  simp only [portTrialMass,eu,ev,ew]

/-- The flag keeps unused choices, so each hash and each mask contributes
one factor of the inverse size of its full alphabet. -/
private theorem port_code (e : FlagNumbering)
    (hb : Computable b) (hk : Computable k) (hp : Named p) (ht : Named t)
    {P R : A × ℕ → ℝ} {u : A → ℝ} (hP : Named P) (hR : Named R) (hu : Named u)
    {x : ∀ i, FinePort (b (q i)) (k (q i))} (h : FineCoordinates e q x) :
    ∃ f : A → ℝ, Named f ∧ ∀ i, f (q i) =
      finePortMass (p (q i)) (t (q i)) (fun j => P (q i,j.val)) (fun j => R (q i,j.val))
        (fun c => if c then u (q i) else 1-u (q i)) (x i) := by
  obtain ⟨v,hv,ev⟩ := trial_code e hb hp h.trial
  obtain ⟨l,hl,el⟩ := decision_code hk hp.rawRate ht (hp.pow 3) hP h.left
  obtain ⟨r,hr,er⟩ := decision_code hk hp ht (hp.pow 3) hR h.right
  obtain ⟨c,hc,ec⟩ := h.check
  have one : Named (fun _ : A => (1:ℝ)) := by simpa using Named.const (α := A) 1
  have third : Named (fun _ : A => (1:ℝ)/3) := by simpa using Named.ratConst (α := A) (1/3)
  have hash := (Named.nat (hashCard_rec.to_comp.comp hb)).inv
  have mask := one.div (Named.nat (Layout.flag_data.1.to_comp.comp hb))
  have coin := Named.cond hc hu (one.sub hu)
  refine ⟨_, (((hv.mul (hl.mul hr)).mul hash).mul coin).mul (third.mul mask), fun i => ?_⟩
  simp only [finePortMass, ev,el,er,ec, Mask.weight]

end

open Nat.Partrec Sampling Sampling.Pivot

variable {I A : Type} [Primcodable A] {q : I → A} {t : I → Stage}
  {T : Code → PermutationTest} (a : StageGraphs T) (e : FlagNumbering)

theorem EntryOn.fine_port_mass
    (ht : ComputedOn q t) (j : ∀ i, Fin (a.k (t i).1))
    (hj : ComputedOn q (fun i => (j i).val))
    {x : ∀ i, FinePort (a.bitsAt (t i)) (a.k (t i).1)}
    (hx : FineCoordinates e q x) :
    EntryOn q (fun i =>
      let g := a.G (t i).1
      let p := (a.scale (t i) : ℝ)⁻¹
      (finePortMass p (typeShare (j i)) (g.rate (p^5) (j i))
        (fun l => g.rate (p^5) l (j i)) (checkBit g.S (checkBias p) (j i)) (x i) : ℂ)) := by
  obtain ⟨s,hs,es⟩ := ht
  have ts : t = fun i => s (q i) := (funext es).symm
  subst t
  obtain ⟨J,hJ,eJ⟩ := hj
  let k (u : A) := a.k (s u).1
  let g (u : A) : OfferGraph (k u) (k u) := a.G (s u).1
  have code := Computable.fst.comp hs
  have hk : Computable k := a.size_comp.comp code
  have hb := a.bitsAt_comp.comp hs
  have hp := (Named.nat (a.scale_comp.comp hs)).inv
  have he : Computable (fun z : (A × ℕ) × ℕ => a.edge (((s z.1.1).1,z.1.2),z.2)) :=
    a.edge_comp.comp (((code.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)
  have hv : Computable (fun z : A × ℕ => a.site ((s z.1).1,z.2)) :=
    a.site_comp.comp ((code.comp Computable.fst).pair Computable.snd)
  obtain ⟨w,hw,ew⟩ := Named.offerRates g he hv
    (fun u => a.edges (s u).1) (fun u => a.sites (s u).1) hp
  obtain ⟨u,hu,eu⟩ := Named.checkRates g hv (fun y => a.sites (s y).1) hp hk
  obtain ⟨v,hv,ev⟩ := Named.typeShare hk
  have row : Named (fun z : A × ℕ => w ((z.1,J z.1),z.2)) :=
    hw.comp ((Computable.fst.pair (hJ.comp Computable.fst)).pair Computable.snd)
  have col : Named (fun z : A × ℕ => w ((z.1,z.2),J z.1)) :=
    hw.comp (Computable.id.pair (hJ.comp Computable.fst))
  have addr := Computable.id.pair hJ
  obtain ⟨f,hf,eq⟩ := port_code e hb hk hp (hv.comp addr) row col (hu.comp addr) hx
  refine EntryOn.named.mpr ⟨f,hf,fun i => ?_⟩
  rw [eq]
  dsimp only
  simp only [eJ, ev, eu, ew, g]
  rfl

theorem EntryOn.fine_site_mass
    (ht : ComputedOn q t)
    {x : ∀ i, FineSite (a.bitsAt (t i)) (a.k (t i).1)}
    (hx : ComputedOn q (fun i =>
      (e.fineSiteNumber (a.bitsAt (t i)) (a.k (t i).1)).index (x i))) :
    EntryOn q (fun i => (fineSiteMass (a.G (t i).1) (a.scale (t i) : ℝ)⁻¹ (x i) : ℂ)) := by
  have hb := ht.comp a.bitsAt_comp
  have hk := ht.comp (a.size_comp.comp Computable.fst)
  let K := fun i => Numbering.fin (a.k (t i).1)
  have hj := ComputedOn.last q K
  have hu := ComputedOn.fine_at e (hb.weaken K) (hk.weaken K) (hx.weaken K)
    (fun z => z.2) hj
  have h := EntryOn.fine_port_mass a e (ht.weaken K) (fun z => z.2) hj hu
  simp only [fineSiteMass, Complex.ofReal_prod]
  exact EntryOn.prod K hk h

end Noncomputability
end
end

/- Noncomputability.RuleReadsModel -/
section
/-! # Numerical decisions made by the public rule at a single use -/

namespace Noncomputability
open Sampling.Pivot Sampling.Pivot.ReportDraw Numbering
open scoped Classical
set_option synthInstance.maxSize 32768

structure RuleReads {I A : Type} [Primcodable A] (q : I → A)
    {k : I → ℕ} (d : ∀ i, PortRule 0 (k i) (k i)) : Prop where
  index : ∀ i, (d i).e = singleSiteIndex (k i)
  sites : ComputedOn (extend q (fun i => fin (k i)))
    (fun z => decide (z.2 ∈ (d z.1).V))
  coins : ComputedOn (extend q (fun i => fin (k i)))
    (fun z => (d z.1).c (0,z.2))
  checked : ComputedOn (extend q (fun i => fin (k i)))
    (fun z => decide (z.2 ∈ (d z.1).checked))
  edges : ComputedOn (extend (extend q (fun i => fin (k i))) (fun z => fin (k z.1)))
    (fun z => decide ((z.1.2,z.2) ∈ (d z.1.1).edges))
  first : ComputedOn (extend q (fun i => fin (k i)))
    (fun z => decide ((d z.1).first z.2 = none))
  second : ComputedOn (extend q (fun i => fin (k i)))
    (fun z => decide ((d z.1).second z.2 = none))

end Noncomputability
end

/- Noncomputability.FlagReadsModel -/
section
/-! # Numerical coordinates of one public nomination -/

namespace Noncomputability

def nominationIndex {k : ℕ} : Sampling.Nomination.Port k → Option ℕ :=
  Sum.elim (fun _ => none) (fun j => some j.val)

structure FlagReads {I A : Type} [Primcodable A] (q : I → A) {k : I → ℕ}
    (w : ∀ i, Sampling.Nomination.Port (k i)) : Prop where
  width : ComputedOn q (fun i => Sampling.Nomination.width (w i))
  target : ComputedOn q (fun i => nominationIndex (w i))

end Noncomputability
end

/- Noncomputability.EntryTests -/
section
/-! # Equality and conditional choices on valid coordinates -/

namespace Noncomputability
open Numbering Sharing

variable {I A B : Type} [Primcodable A] [Primcodable B] {q : I → A}
    {x y : I → ℂ} {p r : I → Bool}

theorem ComputedOn.cond {u v : I → B} (c : ComputedOn q p)
    (h : ComputedOn q u) (k : ComputedOn q v) :
    ComputedOn q (fun i => if p i then u i else v i) := by
  obtain ⟨f,hf,hp⟩ := c
  obtain ⟨g,hg,hu⟩ := h
  obtain ⟨j,hj,hv⟩ := k
  refine ⟨_,Computable.cond hf hg hj,fun i => ?_⟩
  simp only [hp,hu,hv]
  cases p i <;> rfl

theorem ComputedOn.and_bool (h : ComputedOn q p) (k : ComputedOn q r) :
    ComputedOn q (fun i => p i && r i) := by
  exact h.comp₂ k Primrec.and.to_comp

theorem ComputedOn.not_bool (h : ComputedOn q p) :
    ComputedOn q (fun i => !(p i)) := by
  exact h.comp Primrec.not.to_comp

theorem ComputedOn.same_index {X : I → Type} [∀ i, DecidableEq (X i)]
    (e : ∀ i, Numbering (X i)) (u v : ∀ i, X i)
    (h : ComputedOn q (fun i => (e i).index (u i)))
    (k : ComputedOn q (fun i => (e i).index (v i))) :
    ComputedOn q (fun i => decide (u i = v i)) := by
  refine (h.comp₂ k Primrec.beq.to_comp).of_eq fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp [Numbering.index, Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem ComputedOn.word_zero {b : I → ℕ} (u : ∀ i, Word (b i))
    (h : ComputedOn q (fun i => (word (b i)).index (u i))) :
    ComputedOn q (fun i => decide (u i = 0)) := by
  refine same_index (fun i => word (b i)) u (fun _ => 0) h ?_
  exact (ComputedOn.const q 0).of_eq fun i => (Binary.wordEquiv_zero _).symm

theorem EntryOn.zero (q : I → A) : EntryOn q (fun _ => 0) := by
  simpa using const q 0

theorem EntryOn.one (q : I → A) : EntryOn q (fun _ => 1) := by
  simpa using const q 1

theorem EntryOn.nat {n : I → ℕ} (h : ComputedOn q n) :
    EntryOn q (fun i => (n i : ℂ)) := by
  exact (h.pair (ComputedOn.const q ((0,0) : ℕ × ℕ))).entry.of_eq fun i =>
    by simp [Fraction.rat]

theorem EntryOn.branch {test : I → Prop} [∀ i, Decidable (test i)]
    (c : ComputedOn q (fun i => decide (test i))) (h : EntryOn q x) (k : EntryOn q y) :
    EntryOn q (fun i => if test i then x i else y i) := by
  exact (choose c h k).of_eq fun i => by simp

end Noncomputability
end

/- Noncomputability.FlagReads -/
section
/-! # Reading the public nominations from the choices at a single port -/

namespace Noncomputability
open Control Sharing Switching Layout Sampling Sampling.Nomination Sampling.Pivot Sampling.Pivot.ReportDraw
open BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {I A : Type} [Primcodable A] {q : I → A}

private theorem single_choice {k b : ℕ} {p : ℝ} (C : Ports b) (valid : C.Valid p)
    (V : Masks k) (H : Edges k) (x : FineSite b k) (j : Fin k) :
    let d := singleRule C valid V H x
    d.w.1 j = decision (portTrialReport (x j).1).1.1 (x j).2.1.1 ∧
    d.w.2 j = decision (portTrialReport (x j).1).1.2 (x j).2.1.2 ∧
    d.c (0,j) = (x j).2.2.2.2 := by
  have recover (K : Masks k) (s : Fin k → SeedDecision k) :
      BellDraw.kept (restoreDecision K s) = K := by
    ext i
    simp [BellDraw.kept, restoreDecision]
  let z := singleSitePort x
  have h := decision_flags z.2.1.1.1
    (restoreDecision z.1.1 z.2.1.1.2.1.1) (restoreDecision z.1.2 z.2.1.1.2.1.2)
  rw [finalFlags, recover, recover] at h
  change (singleRule C valid V H x).w = _ at h
  intro d
  change d.w = _ at h
  rw [h, ← single_site_view x j]
  dsimp only [fineView]
  rw [trial_at_report]
  exact ⟨rfl, rfl, rfl⟩

/-- A dummy target suffices to determine the output width and whether
the actual target survives. The target itself is never tabulated. -/
private theorem read_decision {B : Type} [Fintype B] [Primcodable B]
    {k : I → ℕ} (x : I → B) (hx : ComputedOn q x) (f : B → Mode)
    (d : ∀ i, Decision (k i)) (hd : DecisionCoordinates q d) :
    FlagReads q (fun i => decision (f (x i)) (d i)) := by
  let table (a : B × Bool × Bool) :=
    decision (f a.1) (a.2.1, a.2.2, some (0 : Fin 1))
  have data := hx.pair (hd.mark.pair hd.keep)
  have w := data.comp (Primrec.dom_finite (fun z => width (table z))).to_comp
  have sent := data.comp (Primrec.dom_finite
    (fun z => (nominationIndex (table z)).isSome)).to_comp
  have spec {n : ℕ} (m : Mode) (r : Decision n) :
      let v := decision m (r.1, r.2.1, some (0 : Fin 1))
      width v = width (decision m r) ∧
        (if (nominationIndex v).isSome then r.2.2.map Fin.val else none) =
          nominationIndex (decision m r) := by
    rcases m with (_ | (_ | _)) | ⟨⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · rcases r with ⟨_ | _, _ | _, _ | j⟩ <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact ⟨w.of_eq (fun i => (spec (f (x i)) (d i)).1),
    (sent.cond hd.proposal (ComputedOn.const q none)).of_eq
      (fun i => (spec (f (x i)) (d i)).2)⟩

private theorem read_left (e : FlagNumbering) {b k : I → ℕ}
    (x : ∀ i, FinePort (b i) (k i)) (h : FineCoordinates e q x) :
    FlagReads q (fun i => decision (portTrialReport (x i).1).1.1 (x i).2.1.1) := by
  have visible := h.trial.mask.mask_test (fun s => decide (.inr () ∈ s))
  have empty := h.trial.mask.mask_test (fun s => decide (s = ∅))
  let v (z : Bool × Bool × Bool × Bool × Bool) : Mode :=
    if z.1 = true ∨ z.2.1 = true then .inr ()
    else .inl (if z.2.2.1 = true ∧ z.1 = false ∧ z.2.2.2.1 = true then
      some z.2.2.2.2 else none)
  have data := h.trial.upgrade.pair (visible.pair
    (h.trial.active.pair (empty.pair h.trial.widthBit)))
  have out := read_decision _ data v _ h.left
  simpa only [v, decide_eq_true_eq, portTrialReport] using out

theorem single_flag_reads (e : FlagNumbering) {b k : I → ℕ} {p : I → ℝ}
    (C : ∀ i, Ports (b i)) (valid : ∀ i, (C i).Valid (p i))
    (V : ∀ i, Masks (k i)) (H : ∀ i, Edges (k i))
    (x : ∀ i, FineSite (b i) (k i)) (j : ∀ i, Fin (k i))
    (h : FineCoordinates e q (fun i => x i (j i))) :
    let d := fun i => singleRule (C i) (valid i) (V i) (H i) (x i)
    FlagReads q (fun i => (d i).w.1 (j i)) ∧
    FlagReads q (fun i => (d i).w.2 (j i)) ∧
    ComputedOn q (fun i => (d i).c (0, j i)) := by
  intro d
  have eq (i) := single_choice (C i) (valid i) (V i) (H i) (x i) (j i)
  have left : (fun i => (d i).w.1 (j i)) =
      fun i => decision (portTrialReport (x i (j i)).1).1.1 (x i (j i)).2.1.1 :=
    funext fun i => (eq i).1
  have right : (fun i => (d i).w.2 (j i)) =
      fun i => decision (portTrialReport (x i (j i)).1).1.2 (x i (j i)).2.1.2 :=
    funext fun i => (eq i).2.1
  rw [left, right]
  exact ⟨read_left e _ h, read_decision _ h.trial.switched
    (fun c => .inl (if c then some true else none)) _ h.right,
    h.check.of_eq fun i => (eq i).2.2.symm⟩

end Noncomputability
end

/- Noncomputability.FinTests -/
section
/-! # Uniform Boolean tests on finite ranges -/

namespace Noncomputability
open Numbering
variable {I A : Type} [Primcodable A] {q : I → A} {k : I → ℕ}
    {p : ∀ i, Fin (k i) → Prop} [∀ i j, Decidable (p i j)]

theorem ComputedOn.all_fin (hk : ComputedOn q k)
    (hp : ComputedOn (extend q (fun i => fin (k i))) (fun z => decide (p z.1 z.2))) :
    ComputedOn q (fun i => decide (∀ j, p i j)) := by
  obtain ⟨n,hn,len⟩ := hk
  obtain ⟨f,hf,eq⟩ := hp
  let test (a : A) := Nat.rec (motive := fun _ => Bool) true (fun j r => r && f (a,j))
  have hc : Computable (fun a => test a (n a)) := by
    open Computable in
      exact nat_rec (σ := Bool) (h := fun a z => z.2 && f (a,z.1))
        hn (Computable.const true)
        (Primrec.and.to_comp.comp (snd.comp snd) (hf.comp (fst.pair (fst.comp snd)))).to₂
  have spec (a : A) (m : ℕ) : test a m = true ↔ ∀ j : Fin m, f (a,j.val) = true := by
    induction m with
    | zero => simp [test]
    | succ m ih =>
      change (test a m && f (a,m)) = true ↔ _
      rw [Bool.and_eq_true,ih,Fin.forall_fin_succ']
      rfl
  refine ⟨_,hc,fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,len,spec]
  apply forall_congr'
  intro j
  have h : f (q i,j.val) = decide (p i j) := eq ⟨i,j⟩
  rw [h,decide_eq_true_eq]

theorem ComputedOn.any_fin (hk : ComputedOn q k)
    (hp : ComputedOn (extend q (fun i => fin (k i))) (fun z => decide (p z.1 z.2))) :
    ComputedOn q (fun i => decide (∃ j, p i j)) := by
  have h := all_fin (p := fun i j => ¬p i j) hk
    (hp.not_bool.of_eq fun z => by simp)
  exact h.not_bool.of_eq fun i => by apply Bool.eq_iff_iff.mpr; simp

end Noncomputability
end

/- Noncomputability.RuleReads -/
section
/-! # The check, edge and width decisions of a single use -/

namespace Noncomputability
open Nat.Partrec (Code)
open Numbering Sampling Sampling.Nomination Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

variable {I A : Type} [Primcodable A] {q : I → A} {T : Code → PermutationTest}

private theorem nominated {k : I → ℕ} (w : ∀ i, Port (k i)) (j : ∀ i, Fin (k i))
    (hw : ComputedOn q (fun i => nominationIndex (w i)))
    (hj : ComputedOn q (fun i => (j i).val)) :
    ComputedOn q (fun i => decide (w i = .inr (j i))) := by
  refine (hw.comp₂ (hj.comp Primrec.option_some.to_comp) Primrec.beq.to_comp).of_eq ?_
  intro i
  apply Bool.eq_iff_iff.mpr
  cases w i <;> simp [nominationIndex, Fin.val_inj]

private theorem read_width {w : I → Option Bool} {p r : I → Prop}
    [∀ i, Decidable (p i)] [∀ i, Decidable (r i)] (hw : ComputedOn q w)
    (hp : ComputedOn q (fun i => decide (p i))) (hr : ComputedOn q (fun i => decide (r i))) :
    ComputedOn q (fun i => decide ((if r i then none else if p i then none else w i) = none)) := by
  have h := hr.cond (ComputedOn.const q none) (hp.cond (ComputedOn.const q none) hw)
  exact (h.comp (Primrec.dom_finite (fun v : Option Bool => decide (v = none))).to_comp).of_eq
    fun i => by simp only [decide_eq_true_eq]

private theorem rule_of_flags {k : I → ℕ} (hk : ComputedOn q k)
    (d : ∀ i, PortRule 0 (k i) (k i))
    (index : ∀ i, (d i).e = singleSiteIndex (k i))
    (sites : ComputedOn (extend q (fun i => fin (k i)))
      (fun z => decide (z.2 ∈ (d z.1).V)))
    (graph : ComputedOn (extend (extend q (fun i => fin (k i))) (fun z => fin (k z.1)))
      (fun z => decide ((z.1.2,z.2) ∈ (d z.1.1).G)))
    (left : FlagReads (extend q (fun i => fin (k i))) (fun z => (d z.1).w.1 z.2))
    (right : FlagReads (extend q (fun i => fin (k i))) (fun z => (d z.1).w.2 z.2))
    (coins : ComputedOn (extend q (fun i => fin (k i))) (fun z => (d z.1).c (0,z.2))) :
    RuleReads q d := by
  let K := fun i => fin (k i)
  let q₁ := extend q K
  let K' := fun z : (Σ i, Fin (k i)) => fin (k z.1)
  let q₂ := extend q₁ K'
  have row := ComputedOn.last q K
  have col := ComputedOn.last q₁ K'
  have rep (i) : representatives (d i).e (d i).V = (d i).V := by
    rw [index]
    ext j
    simp [representatives, Finset.mem_image, singleSiteIndex, Prod.exists]
  have l := nominated (q := q₁) (fun z => (d z.1).w.1 z.2) (fun z => z.2) left.target row
  have r := nominated (q := q₁) (fun z => (d z.1).w.2 z.2) (fun z => z.2) right.target row
  have checked : ComputedOn q₁ (fun z => decide (z.2 ∈ (d z.1).checked)) := by
    exact (sites.and_bool (l.and_bool r)).of_eq fun z => by
      simp [PortRule.checked, checks, rep]
  have target : ComputedOn q₂ (fun z => nominationIndex ((d z.1.1).w.2 z.2)) := by
    obtain ⟨f,hf,eq⟩ := right.target
    refine ⟨_,hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd), fun z => ?_⟩
    exact eq ⟨z.1.1,z.2⟩
  have send := nominated (q := q₂) (fun z => (d z.1.1).w.1 z.1.2)
    (fun z => z.2) (left.target.weaken K') col
  have back := nominated (q := q₂) (fun z => (d z.1.1).w.2 z.2)
    (fun z => z.1.2) target (row.weaken K')
  have edge : ComputedOn q₂ (fun z => decide ((z.1.2,z.2) ∈ (d z.1.1).edges)) :=
    (graph.and_bool (send.and_bool back)).of_eq fun z => by simp [PortRule.edges]
  have rev : ComputedOn q₂ (fun z => decide ((z.2,z.1.2) ∈ (d z.1.1).edges)) := by
    obtain ⟨f,hf,eq⟩ := edge
    have flip : Computable (fun y : (A × ℕ) × ℕ => ((y.1.1,y.2),y.1.2)) :=
      ((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        (Computable.snd.comp Computable.fst)
    exact ⟨_,hf.comp flip,fun z => eq ⟨⟨z.1.1,z.2⟩,z.1.2⟩⟩
  have outgoing : ComputedOn q₁ (fun z => decide (z.2 ∈ (d z.1).edges.image Prod.fst)) :=
    (ComputedOn.any_fin (q := q₁) (k := fun z => k z.1) (p := fun z j => (z.2,j) ∈ (d z.1).edges) (hk.weaken K) edge).of_eq
      fun z => by simp [Finset.mem_image, Prod.exists]
  have incoming : ComputedOn q₁ (fun z => decide (z.2 ∈ (d z.1).edges.image Prod.snd)) :=
    (ComputedOn.any_fin (q := q₁) (k := fun z => k z.1) (p := fun z j => (j,z.2) ∈ (d z.1).edges) (hk.weaken K) rev).of_eq
      fun z => by simp [Finset.mem_image, Prod.exists]
  exact ⟨index,sites,coins,checked,edge,read_width left.width checked outgoing,
    read_width right.width checked incoming⟩

theorem single_rule_reads (a : StageGraphs T) (e : FlagNumbering)
    {t : I → Stage} (ht : ComputedOn q t) (S : ∀ s, a.selectedAt s)
    (x : ∀ i, FineSite (a.bitsAt (t i)) (a.k (t i).1))
    (hx : ComputedOn q (fun i => (e.fineSiteNumber (a.bitsAt (t i)) (a.k (t i).1)).index (x i))) :
    RuleReads q (fun i => singleRule (S (t i)).C (S (t i)).valid
      (a.G (t i).1).S (a.G (t i).1).H (x i)) := by
  let k := fun i => a.k (t i).1
  let K := fun i => fin (k i)
  let K' := fun z : (Σ i, Fin (k i)) => fin (k z.1)
  have c := ht.comp Computable.fst
  have hk := c.comp a.size_comp
  have row := ComputedOn.last q K
  have col := ComputedOn.last (extend q K) K'
  have h := ComputedOn.fine_at e ((ht.comp a.bitsAt_comp).weaken K)
    (hk.weaken K) (hx.weaken K) (fun z => z.2) row
  obtain ⟨left,right,coins⟩ := single_flag_reads e (q := extend q K)
    (fun z => (S (t z.1)).C) (fun z => (S (t z.1)).valid)
    (fun z => (a.G (t z.1).1).S) (fun z => (a.G (t z.1).1).H)
    (fun z => x z.1) (fun z => z.2) h
  refine rule_of_flags hk _ (fun _ => rfl) ?_ ?_ left right coins
  · refine (((c.weaken K).pair row).comp a.site_comp).of_eq fun z => ?_
    exact Bool.eq_iff_iff.mpr ((a.sites _ z.2).trans (iff_of_eq decide_eq_true_eq).symm)
  · have args := (((c.weaken K).weaken K').pair (row.weaken K')).pair col
    refine (args.comp a.edge_comp).of_eq fun z => ?_
    exact Bool.eq_iff_iff.mpr ((a.edges _ z.1.2 z.2).trans (iff_of_eq decide_eq_true_eq).symm)

end Noncomputability
end

/- Noncomputability.RecordNumberingModel -/
section
/-! # Numerical coordinates for the comparison output -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
open Sampling.Pivot

/-- The value at x occupies digit e.index x, counting from the low end. -/
def Numbering.functions {X Y : Type} (e : Numbering X) (f : Numbering Y) :
    Numbering (X → Y) :=
  (Numbering.array e.size f).along (Equiv.arrowCongr e.equiv (Equiv.refl Y))

def slotNumber (k : ℕ) : Numbering (Slot 0 k) :=
  ((Numbering.fin 1).pair (Numbering.fin k)).pair boolNumber

def stringsNumber (b k : ℕ) : Numbering (Strings 0 k b) :=
  (slotNumber k).functions (Numbering.word b)

def differencesNumber (b k : ℕ) : Numbering (Differences b k) :=
  ((Numbering.fin k).pair (Numbering.fin k)).functions (Numbering.word b)

def portDataNumber (b : ℕ) : Numbering (PortData b) :=
  (Numbering.word b).pair (Numbering.word (b/2))

def portRowsNumber (b k : ℕ) : Numbering (PortRows b k) :=
  Numbering.array k (portDataNumber b)

def reportsNumber (b k : ℕ) : Numbering (PortReports b k) :=
  (portRowsNumber b k).pair (portRowsNumber b k)

def finalNumber (b k : ℕ) : Numbering (FinalRecord b k) :=
  (differencesNumber b k).pair (reportsNumber b k)

def preparedNumber (b k : ℕ) : Numbering (Prepared 0 k b k) :=
  (stringsNumber b k).pair (finalNumber b k)

def recordNumber (b k : ℕ) : Numbering (SiteRecord b k) :=
  (preparedNumber b k).pair (inputNumber b k)

def FlagNumbering.outputNumber (e : FlagNumbering) (b k : ℕ) :
    Numbering (FineSite b k × SiteRecord b k) :=
  (e.fineSiteNumber b k).pair (recordNumber b k)

end Noncomputability
end
end

/- Noncomputability.SiteEntriesModel -/
section
/-! # Entries of the two ports at a fixed fine draw -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout ReferencePurity
open scoped Matrix Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 600000

variable {b k : ℕ} {C : Ports b}

/-- The full word or hash is recorded only on activation of an empty port.
The order j,i is the trace pairing with the input matrix unit. -/
def firstEntry (J : Gates C) (x : FinePort b k) (i j : Atom b)
    (z : PortData b) (u v : Atom b) : ℂ :=
  let t := x.1
  if t.2.1 = true ∧ t.1.2.1 = false ∧ t.1.1 = ∅ then
    (∑ y : Word b, if readWord (some t.1.2.2.1) t.1.2.2.2 y = z then
      payloadProjector C.control C.helper y j i else 0) * J.χ.matrix u v
  else if z = 0 then
    noiseMap J.U (Mask.forget (widths b) (if t.1.2.1 then univ else t.1.1))
      (Matrix.single i j 1) u v
  else 0

/-- The second port is either ordinary or switched. A switched port
records a full word and keeps the corrected sector of its quantum output. -/
def secondEntry (J : Gates C) (x : FinePort b k) (i j : Atom b)
    (z : PortData b) (u v : Atom b) : ℂ :=
  let r := x.2.2.2.1
  if x.1.2.2 then
    if z.2 = 0 then
      let A := sectorOperator C.control C.helper J.V z.1
      (A * noiseMap J.V (Mask.erase (widths b) (C.R r.1)) (Matrix.single i j 1) * Aᴴ) u v
    else 0
  else if z = 0 then
    noiseMap J.V (Mask.erase (widths b) r.2) (Matrix.single i j 1) u v
  else 0

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.RecordNumbering -/
section
/-! # Access to each component of the numbered output -/

noncomputable section
namespace Noncomputability
open Sharing Switching Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
open Numbering Sampling.Pivot

variable {I A : Type} [Primcodable A] {q : I → A} {b k : I → ℕ}

theorem ComputedOn.index_pair {X Y : I → Type}
    {e : ∀ i, Numbering (X i)} {f : ∀ i, Numbering (Y i)}
    {x : ∀ i, X i} {y : ∀ i, Y i}
    (hx : ComputedOn q (fun i => (e i).index (x i)))
    (hy : ComputedOn q (fun i => (f i).index (y i)))
    (hf : ComputedOn q (fun i => (f i).size)) :
    ComputedOn q (fun i => ((e i).pair (f i)).index (x i,y i)) := by
  exact hy.comp₂ (hf.comp₂ hx Primrec.nat_mul.to_comp) Primrec.nat_add.to_comp

theorem ComputedOn.function_at {X Y : I → Type}
    {e : ∀ i, Numbering (X i)} {f : ∀ i, Numbering (Y i)}
    {w : ∀ i, X i → Y i}
    (h : ComputedOn q (fun i => ((e i).functions (f i)).index (w i)))
    (hf : ComputedOn q (fun i => (f i).size))
    (x : ∀ i, X i) (hx : ComputedOn q (fun i => (e i).index (x i))) :
    ComputedOn q (fun i => (f i).index (w i (x i))) := by
  change ComputedOn q (fun i => (array (e i).size (f i)).index
    (fun j => w i ((e i).equiv.symm j))) at h
  refine (h.lookup hf (fun i => (e i).equiv (x i)) hx).of_eq fun i => ?_
  rw [Equiv.symm_apply_apply]

theorem ComputedOn.slot_size (hk : ComputedOn q k) :
    ComputedOn q (fun i => (slotNumber (k i)).size) := by
  exact (ComputedOn.const q 1).comp₂ hk Primrec.nat_mul.to_comp |>.comp₂ (ComputedOn.const q 2)
    Primrec.nat_mul.to_comp

theorem ComputedOn.strings_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (stringsNumber (b i) (k i)).size) := by
  exact hb.word_size.comp₂ hk.slot_size Binary.pow_rec.to_comp

theorem ComputedOn.differences_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (differencesNumber (b i) (k i)).size) := by
  exact hb.word_size.comp₂ (hk.comp₂ hk Primrec.nat_mul.to_comp) Binary.pow_rec.to_comp

theorem ComputedOn.portData_size (hb : ComputedOn q b) :
    ComputedOn q (fun i => (portDataNumber (b i)).size) := by
  have half := hb.comp₂ (ComputedOn.const q 2) Primrec.nat_div.to_comp
  exact hb.word_size.pair_size half.word_size

theorem ComputedOn.portRows_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (portRowsNumber (b i) (k i)).size) := by
  exact hb.portData_size.array_size hk

theorem ComputedOn.reports_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (reportsNumber (b i) (k i)).size) := by
  exact (hb.portRows_size hk).pair_size (hb.portRows_size hk)

theorem ComputedOn.final_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (finalNumber (b i) (k i)).size) := by
  exact (hb.differences_size hk).pair_size (hb.reports_size hk)

theorem ComputedOn.prepared_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (preparedNumber (b i) (k i)).size) := by
  exact (hb.strings_size hk).pair_size (hb.final_size hk)

theorem ComputedOn.input_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (inputNumber (b i) (k i)).size) := by
  exact (hb.atom_size.pair_size hb.atom_size).array_size hk

theorem ComputedOn.record_size (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (recordNumber (b i) (k i)).size) := by
  exact (hb.prepared_size hk).pair_size (hb.input_size hk)

theorem ComputedOn.output_size (e : FlagNumbering) (hb : ComputedOn q b) (hk : ComputedOn q k) :
    ComputedOn q (fun i => (e.outputNumber (b i) (k i)).size) := by
  have h : ComputedOn q (fun i => (e.fineSiteNumber (b i) (k i)).size) :=
    hb.comp₂ hk e.fineSite_size.to_comp
  exact h.pair_size (hb.record_size hk)

theorem ComputedOn.string_at {w : ∀ i, Strings 0 (k i) (b i)}
    (h : ComputedOn q (fun i => (stringsNumber (b i) (k i)).index (w i)))
    (hb : ComputedOn q b) (j : ∀ i, Fin (k i))
    (hj : ComputedOn q (fun i => (j i).val)) (c : Bool) :
    ComputedOn q (fun i => (Numbering.word (b i)).index (w i ((0,j i),c))) := by
  unfold stringsNumber at h
  refine h.function_at hb.word_size (fun i => ((0,j i),c)) ?_
  change ComputedOn q (fun i => boolNumber.index c + 2*((j i).val + k i * 0))
  simp only [Nat.mul_zero, Nat.add_zero]
  exact (ComputedOn.const q _).comp₂
    ((ComputedOn.const q 2).comp₂ hj Primrec.nat_mul.to_comp) Primrec.nat_add.to_comp

theorem ComputedOn.difference_at {w : ∀ i, Differences (b i) (k i)}
    (h : ComputedOn q (fun i => (differencesNumber (b i) (k i)).index (w i)))
    (hb : ComputedOn q b) (hk : ComputedOn q k) (j l : ∀ i, Fin (k i))
    (hj : ComputedOn q (fun i => (j i).val)) (hl : ComputedOn q (fun i => (l i).val)) :
    ComputedOn q (fun i => (Numbering.word (b i)).index (w i (j i,l i))) := by
  unfold differencesNumber at h
  refine h.function_at hb.word_size (fun i => (j i,l i)) ?_
  exact hl.comp₂ (hk.comp₂ hj Primrec.nat_mul.to_comp) Primrec.nat_add.to_comp

end Noncomputability
end
end

/- Noncomputability.SignedFilterModel -/
section
/-! # The two signs of a switched Pauli filter -/

noncomputable section
namespace Noncomputability.Graph
open RandomPair Sharing
open scoped Classical

/-- First test retention. Then separate the retained labels according to
the sign of the correction associated with the reported word. -/
def switchFilter {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (t : Fin 3) (y : Word b) (pos : Bool) (z : Survival.Label (total b) 1) : Bool :=
  let x := (physical L w).symm z
  decide (Retained t x ∧ decide (flipCharacter y x = 0) = pos)

end Noncomputability.Graph
end
end

/- Noncomputability.SignedFilter -/
section
/-! # Exact entries of corrected displacement averages -/

namespace Noncomputability
open RealPauli ReferencePurity Sharing Finset
open scoped Matrix Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 900000

namespace RealPauli
open Survival
variable {b m : ℕ}

theorem signed_filter_single (M : Register b m →ₗ[ℂ] Register b m)
    (pos neg : Label b m → Bool)
    (act : ∀ z, M (W z) = (if pos z then W z else 0) - (if neg z then W z else 0))
    (i j u v : Rows b m) :
    M (Matrix.single i j 1) u v =
      ((filterCoeff pos i j u v - filterCoeff neg i j u v : ℚ) : ℂ) := by
  have hc : Fintype.card (Rows b m) = 2^(b*m) := by
    simp only [Rows, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have h := congrArg (fun X => M X u v) (single_expansion W W_basis i j)
  simp only [map_smul, map_sum, act, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [filterCoeff, filterCoeff, ← sub_div, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm, h]
  rw [Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, Int.cast_sum, Int.cast_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have real : star (W z i j) = W z i j := by
    rw [← integerEntry_cast, star_intCast]
  split_ifs <;> simp [real, integerEntry_cast]

theorem filter_map_single (M : Register b m →ₗ[ℂ] Register b m)
    (keep : Label b m → Bool)
    (act : ∀ z, M (W z) = if keep z then W z else 0)
    (i j u v : Rows b m) :
    M (Matrix.single i j 1) u v = (filterCoeff keep i j u v : ℂ) := by
  have h := signed_filter_single M keep (fun _ => false)
    (fun z => by simp [act]) i j u v
  simpa [filterCoeff] using h

end RealPauli

theorem Mask.noise_keep {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b m) (U : Mask.Dual d → unitary (Register b m))
    (act : Mask.ActsBySigns d e U) (R : Mask.Flag d) (x : Mask.Label d) :
    noiseMap U (Mask.erase d R) (W (e x)) = if Mask.keep d R x then W (e x) else 0 := by
  rw [Mask.noise_character d e U act]
  by_cases h : Mask.keep d R x = true
  · rw [if_pos h, if_pos fun φ hφ => hφ x h]
  · rw [if_neg h, if_neg fun h' => h ((Mask.keep_iff d R x).mpr
      (fun φ => by rw [h' φ.val φ.property, sign_zero]))]

namespace Graph
open RandomPair
variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (physical L w) U)
include act

theorem corrected_sector (y : Word b) (X : Register (total b) 1) :
    sectorOperator L w U y * X * (sectorOperator L w U y)ᴴ =
      payloadProjector L w 0 *
        ((U (flipCharacter y)).val * X * (U (flipCharacter y)).valᴴ) *
        payloadProjector L w 0 := by
  have shift := payload_flip L w U act y y
  rw [word_add_self] at shift
  have hu : (U (flipCharacter y)).valᴴ * (U (flipCharacter y)).val = 1 :=
    (U (flipCharacter y)).property.1
  have move : sectorOperator L w U y = payloadProjector L w 0 * (U (flipCharacter y)).val := by
    rw [sectorOperator, ← shift, Matrix.mul_assoc _ _ (U (flipCharacter y)).val,
      hu, Matrix.mul_one]
  rw [move, Matrix.conjTranspose_mul, payload_projector_adjoint]
  simp only [Matrix.mul_assoc]

theorem switched_coeff (t : Fin 3) (R : Mask.Flag (widths b))
    (hR : ∀ i, Mask.retained (R i) = switch b t i) (y : Word b)
    (i j u v : Survival.Rows (total b) 1) :
    ((U (flipCharacter y)).val * noiseMap U (Mask.erase (widths b) R)
        (Matrix.single i j 1) * (U (flipCharacter y)).valᴴ) u v =
      ((filterCoeff (switchFilter L w t y true) i j u v -
        filterCoeff (switchFilter L w t y false) i j u v : ℚ) : ℂ) := by
  let V := (U (flipCharacter y)).val
  let H := Mask.erase (widths b) R
  let M : Register (total b) 1 →ₗ[ℂ] Register (total b) 1 :=
    { toFun := fun X => V * noiseMap U H X * Vᴴ
      map_add' := fun X Y => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a X => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  refine signed_filter_single M (switchFilter L w t y true)
    (switchFilter L w t y false) ?_ i j u v
  intro z
  obtain ⟨x,rfl⟩ := (physical L w).surjective z
  have keep : Mask.keep (widths b) R x = true ↔ Retained t x := by
    simp only [Mask.keep, Retained, decide_eq_true_eq, ← Mask.mem_retained, hR]
  change (U (flipCharacter y)).val * noiseMap U (Mask.erase (widths b) R)
    (W (physical L w x)) * (U (flipCharacter y)).valᴴ = _
  rw [Mask.noise_keep (widths b) (physical L w) U act]
  simp only [switchFilter, AddEquiv.symm_apply_apply, decide_eq_true_eq, keep]
  by_cases h : Retained t x
  · rw [if_pos h, Mask.forward_sign (widths b) (physical L w) U act]
    by_cases c : flipCharacter y x = 0 <;> simp [h, c, sign]
  · simp [h]

end Graph
end Noncomputability
end

/- Noncomputability.QuietProgram -/
section
/-! # Exact programs for the two ordinary Pauli filters -/

noncomputable section
namespace Noncomputability.Layout
open Primrec FlagTables
open Graph ReferencePurity Sampling.Pivot.ReportDraw
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

private abbrev Args := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def groupCode (x : Args) := ((x.1,x.2.1),x.2.2)

private theorem groupCode_rec : Primrec groupCode :=
  (fst.pair (fst.comp snd)).pair (snd.comp snd)

private theorem row_code {b : ℕ} (i : Atom b) :
    (Binary.rowsEquiv (total b) 1 i).val = (Binary.wordEquiv (total b) (i 0)).val := by
  simp [Binary.rowsEquiv_val]

/-- The first mask has a fixed finite alphabet. Its code determines
which block coordinates of the input Pauli label must vanish. -/
theorem first_quiet_program :
    ∃ E : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec E ∧
      ∀ b (U : Mask.Dual (widths b) → unitary (RealPauli.Register (total b) 1)),
      Mask.ActsBySigns (widths b) (physical (L b) (W b)) U →
      ∀ (S : Finset Site) (i j u v : Atom b),
        noiseMap U (Mask.forget (widths b) S) (Matrix.single i j 1) u v =
        ((E (b, maskNumber.index S,
          (Binary.wordEquiv (total b) (i 0)).val, (Binary.wordEquiv (total b) (j 0)).val,
          (Binary.wordEquiv (total b) (u 0)).val, (Binary.wordEquiv (total b) (v 0)).val)).rat : ℂ) := by
  let keep (p : ℕ × ℕ) (z : Survival.Label (total p.1) 1) :=
    decide (∀ S, maskNumber.index S = p.2 → maskTest p.1 S z = true)
  have hk (β : Type) [Primcodable β] (f : β → ℕ × ℕ) (hf : Primrec f)
      (z : ∀ a, Survival.Label (total (f a).1) 1) (hz : LRec z) :
      PrimrecPred fun a => keep (f a) (z a) = true := by
    simp only [keep, decide_eq_true_eq]
    exact finite_all fun S => imp_rec
      (Primrec.eq.comp (const (maskNumber.index S)) (snd.comp hf))
      (maskTest_rec (fst.comp hf) hz S)
  obtain ⟨q,hq,eq⟩ := RealPauli.filter_program (total_rec fst) (const 1) keep hk
  refine ⟨q ∘ groupCode, hq.comp groupCode_rec, ?_⟩
  intro b U act S i j u v
  have h := eq (b, maskNumber.index S) i j u v
  simp only [row_code] at h
  refine (RealPauli.filter_map_single _ (keep (b,maskNumber.index S)) ?_ i j u v).trans
    (congrArg (fun x : ℚ => (x : ℂ)) h.symm)
  intro z
  obtain ⟨x,rfl⟩ := (labels b).surjective z
  rw [Mask.noise_support (widths b) (labels b) U act]
  simp only [keep, decide_eq_true_eq, Numbering.index, Fin.val_inj, Equiv.apply_eq_iff_eq,
    forall_eq, maskTest, AddEquiv.symm_apply_apply]

/-- The second mask uses the same table numbering as the public draw. -/
theorem second_quiet_program (e : FlagNumbering) :
    ∃ E : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec E ∧
      ∀ b (U : Mask.Dual (widths b) → unitary (RealPauli.Register (total b) 1)),
      Mask.ActsBySigns (widths b) (physical (L b) (W b)) U →
      ∀ (R : Mask.Flag (widths b)) (i j u v : Atom b),
        noiseMap U (Mask.erase (widths b) R) (Matrix.single i j 1) u v =
        ((E (b, (e.halfNumber b).index R,
          (Binary.wordEquiv (total b) (i 0)).val, (Binary.wordEquiv (total b) (j 0)).val,
          (Binary.wordEquiv (total b) (u 0)).val, (Binary.wordEquiv (total b) (v 0)).val)).rat : ℂ) := by
  let keep (p : ℕ × ℕ) := halfTest e.halfTable p.1 p.2
  obtain ⟨q,hq,eq⟩ := RealPauli.filter_program (total_rec fst) (const 1) keep
    (fun _ _ _ hf _ hz => halfTest_rec e.half_rec (fst.comp hf) (snd.comp hf) hz)
  refine ⟨q ∘ groupCode, hq.comp groupCode_rec, ?_⟩
  intro b U act R i j u v
  have h := eq (b, (e.halfNumber b).index R) i j u v
  simp only [row_code] at h
  refine (RealPauli.filter_map_single _ (keep (b,(e.halfNumber b).index R)) ?_ i j u v).trans
    (congrArg (fun x : ℚ => (x : ℂ)) h.symm)
  intro z
  obtain ⟨x,rfl⟩ := (labels b).surjective z
  rw [Mask.noise_keep (widths b) (labels b) U act]
  simp only [keep, halfTest, e.read_flag, AddEquiv.symm_apply_apply]

end Noncomputability.Layout
end
end

/- Noncomputability.SwitchedProgram -/
section
/-! # A rational program for the complete switched instrument -/

noncomputable section
namespace Noncomputability.Layout
open Sharing Graph ReferencePurity FlagTables Primrec
open Sampling.Pivot.ReportDraw
open scoped Matrix Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 1000000

private def decodeWord (b y : ℕ) : Word b := (Binary.wordEquiv b).symm (Fin.ofNat _ y)

private theorem switchFilter_rec {α : Type} [Primcodable α] {b y : α → ℕ}
    (hb : Primrec b) (hy : Primrec y)
    {z : ∀ a, Survival.Label (total (b a)) 1} (hz : LRec z) (t : Fin 3) (pos : Bool) :
    PrimrecPred fun a =>
      switchFilter (L (b a)) (W (b a)) t (decodeWord (b a) (y a)) pos (z a) = true := by
  have read : WRec fun a => decodeWord (b a) (y a) := by
    refine (nat_mod.comp hy (Binary.pow_rec.comp (const 2) hb)).of_eq fun a => ?_
    simp only [decodeWord, Equiv.apply_symm_apply, Fin.val_ofNat]
  have s := switch_test_rec hb hz t
  have dot := read.dot (block_rec hb hz (.inr ())).1 hb
  have zero : PrimrecPred fun a =>
      flipCharacter (decodeWord (b a) (y a)) ((labels (b a)).symm (z a)) = 0 :=
    (Primrec.eq.comp dot (const 0)).of_eq fun _ => ZMod.val_eq_zero _
  cases pos
  · exact (s.and zero.not).of_eq fun _ => by simp [switchFilter, Retained, labels]
  · exact (s.and zero).of_eq fun _ => by simp [switchFilter, Retained, labels]

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def num {b : ℕ} (i : Atom b) := (Binary.wordEquiv (total b) (i 0)).val

private theorem switchPart (t : Fin 3) (pos : Bool) :
    ∃ F : Entry → Fraction, Primrec F ∧
      ∀ b (y : Word b) (i j u v : Atom b),
        (F (b,t.val,(Binary.wordEquiv b y).val,num i,num j,num u,num v)).rat =
          RealPauli.filterCoeff (switchFilter (L b) (W b) t y pos) i j u v := by
  let keep (x : ℕ × ℕ) := switchFilter (L x.1) (W x.1) t (decodeWord x.1 x.2) pos
  obtain ⟨q,hq,eq⟩ := RealPauli.filter_program (α := ℕ × ℕ) (total_rec fst) (const 1)
    keep (fun _ _ _ hf _ hz => switchFilter_rec (fst.comp hf) (snd.comp hf) hz t pos)
  let args (x : Entry) := ((x.1,x.2.2.1),x.2.2.2)
  have h : Primrec args :=
    (fst.pair (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd))
  refine ⟨q ∘ args, hq.comp h, fun b y i j u v => ?_⟩
  have row (x : Atom b) : (Binary.rowsEquiv (total b) 1 x).val = num x := by
    simp [num, Binary.rowsEquiv_val]
  have read : decodeWord b (Binary.wordEquiv b y).val = y := by
    simp [decodeWord, Fin.ofNat_eq_cast]
  have e := eq (b,(Binary.wordEquiv b y).val) i j u v
  simp only [keep, read, row] at e
  exact e

private theorem difference (x y : Fraction) : (x.plus y.flip).rat = x.rat - y.rat := by
  have h : ((x.plus y.flip).rat : ℝ) = (x.rat : ℝ) - (y.rat : ℝ) := by
    change (x.plus y.flip).val = x.val - y.val
    rw [Fraction.val_plus, Fraction.val_flip, sub_eq_add_neg]
  exact_mod_cast h

private theorem signedPart :
    ∃ F : Entry → Fraction, Primrec F ∧
      ∀ b (t : Fin 3) (y : Word b) (i j u v : Atom b),
        (F (b,t.val,(Binary.wordEquiv b y).val,num i,num j,num u,num v)).rat =
          RealPauli.filterCoeff (switchFilter (L b) (W b) t y true) i j u v -
          RealPauli.filterCoeff (switchFilter (L b) (W b) t y false) i j u v := by
  choose H hH val using switchPart
  let q (t : Fin 3) (x : Entry) := (H t true x).plus (H t false x).flip
  have hq (t) : Primrec (q t) :=
    Fraction.plus_rec.comp (hH t true) (Fraction.flip_rec.comp (hH t false))
  have ht : Primrec (fun x : Entry => x.2.1) := fst.comp snd
  let f (x : Entry) := if x.2.1 = 0 then q 0 x else if x.2.1 = 1 then q 1 x else q 2 x
  have hf : Primrec f := Primrec.ite (Primrec.eq.comp ht (const 0)) (hq 0)
    (Primrec.ite (Primrec.eq.comp ht (const 1)) (hq 1) (hq 2))
  refine ⟨f,hf,fun b t y i j u v => ?_⟩
  have sel (a : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : f (a,t.val,s) = q t (a,t.val,s) := by
    fin_cases t <;> rfl
  rw [sel]
  dsimp only [q]
  rw [difference, val, val]

private def sandwich (n : ℕ) (P Q : ℕ → ℕ → Fraction) (u v : ℕ) :=
  Fraction.sum n fun j => Fraction.sum n fun i =>
    ((P u i).times (Q i j)).times (P j v)

private theorem sandwich_val {b : ℕ} (P Q : ℕ → ℕ → Fraction)
    (A B : RealPauli.Register (total b) 1)
    (hA : ∀ i j : Atom b, A i j = ((P (num i) (num j)).rat : ℂ))
    (hB : ∀ i j : Atom b, B i j = ((Q (num i) (num j)).rat : ℂ)) (u v : Atom b) :
    (A * B * A) u v = ((sandwich (2^total b) P Q (num u) (num v)).rat : ℂ) := by
  let e : Atom b ≃ Fin (2^total b) :=
    (oneRow (total b)).symm.toEquiv.trans (Binary.wordEquiv (total b))
  simp only [Matrix.mul_apply, Finset.sum_mul, sandwich, Fraction.rat_sum, Rat.cast_sum]
  refine Fintype.sum_equiv e _ _ fun j => ?_
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hA, hB, hA, Fraction.rat_times, Fraction.rat_times, Rat.cast_mul, Rat.cast_mul]
  rfl

private def correctedEntry (P : ℕ × ℕ × ℕ × ℕ → Fraction) (F : Entry → Fraction)
    (x : Entry) :=
  sandwich (2^total x.1) (fun i j => P (x.1,0,i,j))
    (fun i j => F (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,i,j))
    x.2.2.2.2.2.1 x.2.2.2.2.2.2

private theorem correctedEntry_rec {P : ℕ × ℕ × ℕ × ℕ → Fraction} {F : Entry → Fraction}
    (hP : Primrec P) (hF : Primrec F) : Primrec (correctedEntry P F) := by
  let size (x : Entry) := 2^total x.1
  let term (x : Entry) (j i : ℕ) :=
    ((P (x.1,0,x.2.2.2.2.2.1,i)).times
      (F (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,i,j))).times
      (P (x.1,0,j,x.2.2.2.2.2.2))
  have hs : Primrec size := Binary.pow_rec.comp (const 2) (total_rec fst)
  have h : Primrec fun z : (Entry × ℕ) × ℕ => term z.1.1 z.1.2 z.2 := by
    have hx : Primrec (fun z : (Entry × ℕ) × ℕ => z.1.1) := fst.comp fst
    have hb := fst.comp hx
    have p := snd.comp hx
    have q := snd.comp p
    have r := snd.comp q
    have s := snd.comp r
    have u := snd.comp s
    have hj : Primrec (fun z : (Entry × ℕ) × ℕ => z.1.2) := snd.comp fst
    have hi : Primrec (fun z : (Entry × ℕ) × ℕ => z.2) := snd
    exact Fraction.times_rec.comp (Fraction.times_rec.comp
      (hP.comp (hb.pair ((const 0).pair ((fst.comp u).pair hi))))
      (hF.comp (hb.pair ((fst.comp p).pair ((fst.comp q).pair
        ((fst.comp r).pair ((fst.comp s).pair (hi.pair hj))))))))
      (hP.comp (hb.pair ((const 0).pair (hj.pair (snd.comp u)))))
  have inner := Fraction.sum_rec (f := fun z : Entry × ℕ => term z.1 z.2) (hs.comp fst) h.to₂
  exact Fraction.sum_rec (f := fun x j => Fraction.sum (size x) (term x j)) hs inner.to₂

/-- A single program works for all representatives of each of the three
switched masks and all implementing displacements. The retained register
has already been projected into sector zero. -/
theorem switched_entry_program :
    ∃ E : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec E ∧
      ∀ b (U : Mask.Dual (widths b) → unitary (RealPauli.Register (total b) 1)),
      Mask.ActsBySigns (widths b) (physical (L b) (W b)) U →
      ∀ (t : Fin 3) (R : Mask.Flag (widths b)),
      (∀ i, Mask.retained (R i) = switch b t i) →
      ∀ (y : Word b) (i j u v : Sampling.Pivot.ReportDraw.Atom b),
        (sectorOperator (L b) (W b) U y * noiseMap U (Mask.erase (widths b) R)
          (Matrix.single i j 1) * (sectorOperator (L b) (W b) U y)ᴴ) u v =
        ((E (b, t.val, (Binary.wordEquiv b y).val,
          (Binary.wordEquiv (total b) (i 0)).val, (Binary.wordEquiv (total b) (j 0)).val,
          (Binary.wordEquiv (total b) (u 0)).val, (Binary.wordEquiv (total b) (v 0)).val)).rat : ℂ) := by
  obtain ⟨P,hP,p⟩ := payload_entry_program
  obtain ⟨F,hF,f⟩ := signedPart
  refine ⟨correctedEntry P F, correctedEntry_rec hP hF, ?_⟩
  intro b U act t R hR y i j u v
  rw [corrected_sector (L b) (W b) U act, correctedEntry]
  refine sandwich_val (b := b) _ _ _ _ ?_ ?_ u v
  · intro r s
    simpa only [Binary.wordEquiv_zero, num] using p b 0 r s
  · intro r s
    rw [switched_coeff (L b) (W b) U act t R hR y i j r s]
    exact congrArg (fun a : ℚ => (a : ℂ)) (f b t y i j r s).symm

end Noncomputability.Layout
end
end


