-- Prove2me | Definitions.hex_1c.hex_c9.Def_DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
-- name    : DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:30:14.507153+00:00
-- url     : https://prove2.me/theorems/1cc979b1-870d-5797-9815-a63d34988cb5
-- title:
--   D module Submission.AdaptiveNative.AdaptivePreparedStepRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_4b.hex_8e.Def_DSubmissionRootFreePaintRAM
import Definitions.hex_4d.hex_c4.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAMB

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble a width-only planner with the flat Walsh step

The planner runs once at each recursion node. The existing scheduler
reuses its immutable traversal across complete and partial middle banks.
Each scheduled bank contributes one copy of the extracted callback list.
-/

namespace AdaptiveDFT.AdaptivePreparedStepRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (Signal ChildPort)
open AdaptiveRootFreeDriver (Input OpenWalsh input output)
open FlatMiddleSchedulerRAM (Dims dims chunks capacity peak packet RowWalsh)
open PreparedFlatMiddleBatchRAM (Traversal)
open PreparedRectangleInvoice (price traversalWidths)
open MiddleGradeInjectionRAM (Data)
open Finset
noncomputable section

abbrev Preparation := p (p w Dims) Traversal
abbrev Prepared := p Preparation Signal

def plan (tail W B V S : ℕ) (Q : Traversal.T) : Preparation.T :=
  ((tail,dims W B V S),Q)

def fst {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .fst)
def snd {u v t : Ty} (f : Code false ChildPort u (p v t)) := f.comp (.atom .snd)

def wire : Code false ChildPort Prepared FlatMiddleSchedulerRAM.FinalInput :=
  let header := fst (.atom .fst)
  .fork (fst header) (.fork (snd header) (.fork (snd (.atom .fst)) (.atom .snd)))

/-- Connect one fixed closed planner to the open Walsh scheduler. -/
def step (prepare : Prog false w Preparation) : OpenWalsh :=
  .comp (.fork (.comp (.atom .fst) (.importClosed prepare)) (.atom .snd))
    (.comp wire FlatMiddleSchedulerRAM.solve)

def visits (f t B S K : ℕ) (Q : Traversal.T) : List ℕ :=
  (List.replicate (K*chunks B S) (traversalWidths f t Q.1)).flatten

theorem visits_price (f t B S K : ℕ) (Q : Traversal.T) (p : ℕ → ℕ) :
    price p (visits f t B S K Q) = K*chunks B S*price p (traversalWidths f t Q.1) := by
  unfold visits
  generalize K*chunks B S = n
  generalize traversalWidths f t Q.1 = onces
  induction n with
  | zero => simp [price]
  | succ n ih => simp [List.replicate_succ, price, Nat.succ_mul, Nat.add_comm]

def ordinary (prepareWork k tail B S K : ℕ) (bankWork : ℕ → ℕ → ℕ) :=
  prepareWork+9000*(2^k+1)+96*(2^k+1)*(tail+1)+80+
    ∑ b ∈ range K, ∑ j ∈ range (chunks B S), bankWork b j

theorem seq {u v t : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort u v} {g : Code false ChildPort v t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (f.run h x).OK y a cap)
    (hg : (g.run h y).OK z b cap) : ((f.comp g).run h x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {u v t : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort u v} {g : Code false ChildPort u t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (f.run h x).OK y a cap)
    (hg : (g.run h x).OK z b cap) : ((f.fork g).run h x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

/-- The actual scheduler invoices the complete prepared traversal once
for every block and chunk. The immutable list of widths is consequently
independent of the scalar input and all child output tapes. -/
theorem step_ok (prepare : Prog false w Preparation) (h : Handler ChildPort)
    (f t low tail W B S K cap prepareWork : ℕ) (Q : Traversal.T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ)
    (hprep : (run prepare (low+tail)).OK (plan tail W B (2^low) S Q) prepareWork cap)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j)
        (bankWork b j+price p (traversalWidths f t Q.1)) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    ((step prepare).run h (input (low+tail) v)).OK (output (low+tail) v)
      (ordinary prepareWork (low+tail) tail B S K bankWork + price p (visits f t B S K Q)) cap := by
  let X := (Binary.bits (low+tail)).tape v
  let z : Input.T := (low+tail,X)
  let u := plan tail W B (2^low) S Q
  have hWidth : ((Code.atom .fst : Code false ChildPort Input w).run h z).OK (low+tail) 1 cap :=
    Bill.one_ok _ _
  have hp := seq hWidth (g := .importClosed prepare) (hprep.pay (t := 1) (Nat.zero_le cap))
  have hX : ((Code.atom .snd : Code false ChildPort Input Signal).run h z).OK X 1 cap :=
    Bill.one_ok _ _
  have hw : (wire.run h (u,X)).OK (tail,packet W B (2^low) S Q X) 25 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [wire,fst,snd,u,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hs := FlatMiddleCanonicalRAM.scheduled_ok h low tail W B S K cap Q v Y
    (fun b j => bankWork b j+price p (traversalWidths f t Q.1)) hW hB hS hN hcap hfinal ht hY
  apply (seq (pair hp hX) (seq hw hs)).mono ?_ le_rfl
  unfold ordinary
  rw [visits_price]
  simp only [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul]
  ring_nf
  omega

/-- The checked closure's natural rate can be used with either verifier
paint and either product mode through the typed repainting lemma. -/
theorem closed_tight_can (body : OpenWalsh) (L : AdaptiveRootFreeDriver.Ledger)
    (degree : ℕ) (hd : 1 ≤ degree) (hbody : AdaptiveRootFreeDriver.LocalStep body L degree)
    (hMargins : AdaptiveRootFreeDriver.Margins L)
    (cl : Paint) (m : Bool) {I : Type*} (k : I → ℕ) (v : ∀ i, Binary.Bits (k i) → ℂ) :
    Can m (fun i => 2^k i) (p w (a (c cl))) (a (c cl))
      (fun i => (k i,(Binary.bits (k i)).tape (v i))) (fun i => output (k i) (v i))
      (fun i => 2^k i*AdaptiveRootFreeDriver.cellRate (k i)) := by
  obtain ⟨C,hC⟩ := AdaptiveRootFreeDriver.closed_tight body L degree hd hbody hMargins
  apply RootFreePaintRAM.signal_can (k := k) cl m
  exact ⟨AdaptiveRootFreeDriver.close body,C,degree,fun i => by
    simpa [AdaptiveRootFreeDriver.input,AdaptiveRootFreeDriver.peak,Bank.cap,Bank.closed]
      using hC (k i) (v i)⟩

end
end AdaptiveDFT.AdaptivePreparedStepRAM


