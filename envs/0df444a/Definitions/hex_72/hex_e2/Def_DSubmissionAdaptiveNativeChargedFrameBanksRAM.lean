-- Prove2me | Definitions.hex_72.hex_e2.Def_DSubmissionAdaptiveNativeChargedFrameBanksRAM
-- name    : DSubmissionAdaptiveNativeChargedFrameBanksRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:45:40.62927+00:00
-- url     : https://prove2.me/theorems/72e25898-00a3-597a-a12f-1dd3e8d6096f
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameBanksRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_26.hex_41.Def_DSubmissionAdaptiveNativeChargedFrameChartRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Shared charged frame cores and per-query endpoint directories

The active signed core of each label is generated once. A count-bit query
consumes that core directory to emit the source descriptor bank or the
destination chart bank in the exact endpoint executor layouts. -/
namespace AdaptiveDFT.ChargedFrameBanksRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLabelFrames AdaptiveProductChart
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open ChargedFrameSpectatorsRAM (Shape Gauge Dims)
open ChargedFrameChartRAM (shape chart forward)
noncomputable section

abbrev Bits := Ty.a w
abbrev Words := Ty.a (p w Bits)
abbrev Cores := Ty.a (p w Gauge)
abbrev CoreInput := p (p w w) Words
abbrev Query := p (p Dims w) Cores
abbrev CoreRow := p CoreInput w
abbrev QueryRow := p Query w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (Ty.a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)

def atCore : Prog false CoreRow (p w Bits) := get (snd (.atom .fst)) (.atom .snd)
def packCore : Prog false CoreRow ChargedFrameMasksRAM.ActiveInput :=
  ((fst (fst (.atom .fst))).fork (snd atCore)).fork (snd (fst (.atom .fst)))
def coreRow : Prog false CoreRow (p w Gauge) := (fst atCore).fork (packCore.comp ChargedFrameMasksRAM.core)
def prepare : Prog false CoreInput Cores := .tab (len (.atom .snd)) coreRow

def words {L a n : ℕ} (v : Fin n → Anchors L a) (number : Fin n → ℕ) : Words.T :=
  ⟨n,fun i => (number i,Preparation.letters (v i))⟩
def cores {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) : Cores.T :=
  ⟨n,fun i => (number i,ChargedFrameMasksRAM.coreTable ha (v i))⟩
def CoreWork (L a : ℕ) := ChargedFrameMasksRAM.Work L a+LinearAuxiliaryEndpointRAM.Work 0 (ChargedFrameMasksRAM.d L a) 1+90
def CoreCap (L a n : ℕ) := max (ChargedFrameMasksRAM.Cap L a) (LinearAuxiliaryEndpointRAM.Cap 0 (ChargedFrameMasksRAM.d L a) 1)+n+5

theorem prepare_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) :
    (run prepare ((a,2^(ChargedFrameMasksRAM.d L a)),words v number)).OK (cores ha v number)
      ((n+1)*(CoreWork L a+8)) (CoreCap L a n) := by
  let cap := CoreCap L a n
  let u : CoreInput.T := ((a,2^(ChargedFrameMasksRAM.d L a)),words v number)
  have hn : n≤cap := by dsimp [cap,CoreCap]; omega
  have hl : (run (len (.atom .snd) : Prog false CoreInput w) u).OK n 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,u,words,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hn]
  have hr (i : ℕ) (hi : i<n) : (run coreRow (u,i)).OK ((cores ha v number).look i (0,Tape.empty _)) (CoreWork L a) cap := by
    let j : Fin n := ⟨i,hi⟩
    have hat : (words v number).look i (0,Tape.empty _)=(number j,Preparation.letters (v j)) := Tape.look_of_lt _ _ hi
    have harg : (run packCore (u,i)).OK ((a,Preparation.letters (v j)),2^(ChargedFrameMasksRAM.d L a)) 40 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [packCore,atCore,u,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,hat]
    have hnum : (run (fst atCore) (u,i)).OK (number j) 20 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [atCore,u,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,hat]
    have hc := (ChargedFrameMasksRAM.core_ok ha (v j)).mono le_rfl (show _≤cap by dsimp [cap,CoreCap]; omega)
    rw [Tape.look_of_lt _ _ hi]
    exact (pair hnum (seq harg hc)).mono (by unfold CoreWork; omega) le_rfl
  have ht := tabulate _ coreRow u n 3 (CoreWork L a) cap _ hn hl hr
  have he : Tape.tab n (fun i => (cores ha v number).look i (0,Tape.empty _))=cores ha v number := by
    apply Tape.ext_look (by rfl) (0,Tape.empty _); intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
  rw [he] at ht
  exact ht.mono (by ring_nf; omega) le_rfl

def atRow : Prog false QueryRow (p w Gauge) := get (snd (.atom .fst)) (.atom .snd)
def packQuery : Prog false QueryRow ChargedFrameSpectatorsRAM.Input :=
  ((fst (fst (.atom .fst))).fork (snd atRow)).fork (snd (fst (.atom .fst)))
def forwardRow (dst : Bool) : Prog false QueryRow Gauge := packQuery.comp (ChargedFrameSpectatorsRAM.compile dst)
def sourceRow : Prog false QueryRow (p w Gauge) := (fst atRow).fork ((forwardRow false).comp ChargedFrameChartRAM.invert)
def source : Prog false Query (Ty.a ChargedRectangleSourceRAM.Descriptor) := .tab (len (.atom .snd)) sourceRow
def destination : Prog false Query (Ty.a Gauge) := .tab (len (.atom .snd)) (forwardRow true)
def sourceEntries {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) :
    ChargedRectangleSourceRAM.Descriptors := ⟨n,fun i => (number i,chart ha (v i) lo hi f false)⟩
def destinationEntries {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (lo hi f : ℕ) :
    Tape (Tape (ℕ×ℕ)) := ⟨n,fun i => chart ha (v i) lo hi f true⟩
def geometry (L a lo hi : ℕ) : Shape := ⟨lo,hi,L*a+1⟩
def QueryWork (s : Shape) (f : ℕ) := 900*(s.V+1)+650*(s.V^f+1)+100
def QueryCap (s : Shape) (n f : ℕ) := s.V+s.V^f+n+10

theorem forward_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) (dst : Bool) (j : Fin n) :
    let s := geometry L a lo hi
    let cap := QueryCap s n f
    (run (forwardRow dst) (((s.words,f),cores ha v number),j.val)).OK (forward ha (v j) lo hi f dst)
      (900*(s.V+1)+600*(s.V^f+1)+60) cap := by
  intro s cap
  let u : Query.T := ((s.words,f),cores ha v number)
  have hread : (cores ha v number).look j (0,Tape.empty _)=(number j,ChargedFrameMasksRAM.coreTable ha (v j)) := Tape.look_of_lt _ _ j.isLt
  have harg : (run packQuery (u,j.val)).OK ((s.words,ChargedFrameMasksRAM.coreTable ha (v j)),f) 45 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [packQuery,atRow,u,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,hread]
  have r := (ChargedFrameSpectatorsRAM.compile_ok s _ dst f (ChargedFrameChartRAM.core_length ha (v j) lo hi)
    (ChargedFrameChartRAM.core_bounded ha (v j))).mono le_rfl (show _≤cap by dsimp [cap,QueryCap]; omega)
  exact (seq harg r).mono (by omega) le_rfl

theorem source_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) :
    let s := geometry L a lo hi
    (run source ((s.words,f),cores ha v number)).OK (sourceEntries ha v number lo hi f)
      ((n+1)*(QueryWork s f+8)) (QueryCap s n f) := by
  intro s
  let u : Query.T := ((s.words,f),cores ha v number)
  let cap := QueryCap s n f
  have hn : n≤cap := by dsimp [cap,QueryCap]; omega
  have hl : (run (len (.atom .snd) : Prog false Query w) u).OK n 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,u,cores,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hn]
  let Y := sourceEntries ha v number lo hi f
  have hr (i : ℕ) (hi' : i<n) : (run sourceRow (u,i)).OK (Y.look i (0,Tape.empty _)) (QueryWork s f) cap := by
    let j : Fin n := ⟨i,hi'⟩
    have hread : (cores ha v number).look i (0,Tape.empty _)=(number j,ChargedFrameMasksRAM.coreTable ha (v j)) := Tape.look_of_lt _ _ hi'
    have hnum : (run (fst atRow) (u,i)).OK (number j) 16 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [atRow,u,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,hread]
    have hfor := forward_ok ha v number lo hi f false j
    have hinv := ChargedFrameChartRAM.invert_ok (forward ha (v j) lo hi f false)
    rw [ChargedFrameChartRAM.forward_length] at hinv
    change (run ChargedFrameChartRAM.invert _).OK _ (50*(s.V^f+1)) (s.V^f) at hinv
    rw [Tape.look_of_lt _ _ hi']
    exact (pair hnum (seq hfor (hinv.mono le_rfl (show _≤cap by dsimp [cap,QueryCap]; omega)))).mono (by dsimp only [QueryWork,s]; omega) le_rfl
  have ht := tabulate _ sourceRow u n 3 _ cap _ hn hl hr
  have he : Tape.tab n (fun i => Y.look i (0,Tape.empty _))=Y := by
    apply Tape.ext_look (by rfl) (0,Tape.empty _); intro i hi'; change i<n at hi'; rw [Tape.look_tab,if_pos hi']
  rw [he] at ht
  exact ht.mono (by ring_nf; omega) le_rfl

theorem destination_ok {L a n : ℕ} (ha : Even a) (v : Fin n → Anchors L a) (number : Fin n → ℕ) (lo hi f : ℕ) :
    let s := geometry L a lo hi
    (run destination ((s.words,f),cores ha v number)).OK (destinationEntries ha v lo hi f)
      ((n+1)*(QueryWork s f+8)) (QueryCap s n f) := by
  intro s
  let u : Query.T := ((s.words,f),cores ha v number)
  let cap := QueryCap s n f
  have hn : n≤cap := by dsimp [cap,QueryCap]; omega
  have hl : (run (len (.atom .snd) : Prog false Query w) u).OK n 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,u,cores,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hn]
  let Y := destinationEntries ha v lo hi f
  have hr (i : ℕ) (hi' : i<n) : (run (forwardRow true) (u,i)).OK (Y.look i (Tape.empty _)) (QueryWork s f) cap := by
    rw [Tape.look_of_lt _ _ hi']
    exact (forward_ok ha v number lo hi f true ⟨i,hi'⟩).mono (by dsimp only [QueryWork,s]; omega) le_rfl
  have ht := tabulate _ (forwardRow true) u n 3 _ cap _ hn hl hr
  have he : Tape.tab n (fun i => Y.look i (Tape.empty _))=Y := by
    apply Tape.ext_look (by rfl) (Tape.empty _); intro i hi'; change i<n at hi'; rw [Tape.look_tab,if_pos hi']
  rw [he] at ht
  exact ht.mono (by ring_nf; omega) le_rfl

end
end AdaptiveDFT.ChargedFrameBanksRAM


