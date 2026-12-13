-- Prove2me | Definitions.hex_7f.hex_34.Def_DSubmissionAdaptiveNativeFreePlanBankRAM
-- name    : DSubmissionAdaptiveNativeFreePlanBankRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:22:26.122966+00:00
-- url     : https://prove2.me/theorems/7f34a6c1-eef5-5a46-a7aa-e8ae4c2a92d6
-- title:
--   D module Submission.AdaptiveNative.FreePlanBankRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_12.hex_6c.Def_DSubmissionAdaptiveNativeFreeRectangleCacheRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Prepare the complete free family at one Walsh width -/

namespace AdaptiveDFT.FreePlanBankRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeDescriptorsRAM (oddCount live outside rank)
open FreeRectangleCacheRAM (Result packet)
noncomputable section

abbrev Dimensions := p (p w w) (p (p w w) (p w w))
abbrev Input := p Dimensions (p sc FreeRectangleCacheRAM.Scalars)
abbrev Compiled := a LinearFreeDescriptorsRAM.Output
abbrev Layers := a (a Result)
abbrev Ready := p Input Compiled
abbrev Layer := p Input (p LinearFreeDescriptorsRAM.Output w)
abbrev Row := p Layer w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))

def input (L k m d f V : ℕ) (norm : ℂ) (P : Tape ℂ) : Input.T := (((L,k),(m,d),f,V),norm,P)

def baseArgs : Prog false Input (p w w) := fst (.atom .fst)
def cover : Prog false Input Ready := (Code.atom .id).fork (baseArgs.comp LinearFreeDescriptorsRAM.compile)
def selected : Prog false Row LinearFreeDescriptorsRAM.Output := fst (snd (.atom .fst))
def packed : Prog false Row FreeRectangleCacheRAM.Meta :=
  let shared := fst (.atom .fst)
  let sz := fst shared
  let S := ((fst (snd sz)).fork ((snd (snd sz)).fork (snd (snd (.atom .fst)))))
  let I := (fst sz).fork ((fst selected).fork (get (snd selected) (.atom .snd)))
  S.fork ((snd shared).fork I)
def one : Prog false Row Result := packed.comp FreeRectangleCacheRAM.compile
def collect : Prog false Layer (a Result) := .tab (len (snd (fst (.atom .snd)))) one
def selectLayer : Prog false (p Ready w) Layer :=
  (fst (.atom .fst)).fork
    ((get (snd (.atom .fst)) (.atom .snd)).fork (op .add (op .mul (lit 2) (.atom .snd)) (lit 1)))
def layers : Prog false Ready Layers := .tab (len (.atom .snd)) (selectLayer.comp collect)

def compile : Prog false Input Layers := cover.comp layers

def rowCount (L k s : ℕ) := (LinearFreeDescriptorsRAM.layer L k s).len

def rowWork (L a k m f s : ℕ) :=
  let n := 2^(s*k)
  LinearFreeChartSetupRAM.fullWork L s k+LinearFreeEndpointBanksRAM.fullWork L a (L*a) m f n n+
    FreeRectangleCacheRAM.emitWork n+150
def rowCap (L a k m f s : ℕ) :=
  let n := 2^(s*k)
  max (LinearFreeChartSetupRAM.fullCap L s k)
    (max (LinearFreeEndpointBanksRAM.fullCap L a (L*a) m f n n)
      (FreeRectangleCacheRAM.emitCap m (L*a+1) s k n))
def row (L k m d f V s : ℕ) (norm : ℂ) (P : Tape ℂ) (i : ℕ) : Result.T :=
  let T := LinearFreeDescriptorsRAM.output L k s
  (run FreeRectangleCacheRAM.compile (packet m d f V s norm P ((L,k),T.1,T.2.look i LinearFreeDescriptorsRAM.Descriptor.blank))).val
def bank (L k m d f V : ℕ) (norm : ℂ) (P : Tape ℂ) : Layers.T :=
  Tape.tab (oddCount L) fun u => Tape.tab (rowCount L k (2*u+1)) (row L k m d f V (2*u+1) norm P)

def work (L a k m f : ℕ) := LinearFreeDescriptorsRAM.totalWork L k+100*(L+1)+100+
  ∑ u ∈ range (oddCount L), (rowCount L k (2*u+1)+1)*(rowWork L a k m f (2*u+1)+5)
def cap (L a k m f : ℕ) := LinearFreeDescriptorsRAM.totalCap L k+L+10+
  ∑ u ∈ range (oddCount L), (rowCap L a k m f (2*u+1)+rowCount L k (2*u+1))

theorem row_ok (L a k m f V u i : ℕ) (ha : Even a) (hq : a+2=2^(k+1))
    (norm : ℂ) (P : Tape ℂ) (hu : u<oddCount L) (hi : i<rowCount L k (2*u+1)) :
    let s := 2*u+1
    let d := L*a+1
    let X := LinearFreeDescriptorsRAM.output L k s
    (run one ((input L k m d f V norm P,X,s),i)).OK (row L k m d f V s norm P i)
      (rowWork L a k m f s) (rowCap L a k m f s) ∧
      FreeRectangleCacheRAM.Fits m ((a+2)^L) (row L k m d f V s norm P i) ∧
      FreeRectangleCacheRAM.BundleShape m d f V (2^(s*k)) (row L k m d f V s norm P i) := by
  intro s d X
  obtain ⟨g,hg,j,hj,b,hb,c,hc,he⟩ := LinearFreeDescriptorsRAM.bank_complete (SparseMiddleGradesRAM.grade L s)
    (live s k) (outside L k s) (2^s) i hi
  have hg' : g<L.choose s := by simpa only [SparseMiddleGradesRAM.grade_len] using hg
  obtain ⟨Y,hY,hYmeta,hShape⟩ := FreeRectangleCacheRAM.compile_occupied L a k m f V u g j b c ha hq norm P hu hg' hj hb hc
  have hX : (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank=X := by
    rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hu]
  rw [hX,←he] at hY
  let I : LinearFreeMembersRAM.Input.T := ((L,k),X.1,X.2.look i LinearFreeDescriptorsRAM.Descriptor.blank)
  let C := rowCap L a k m f s
  have hArgs : (run packed ((input L k m d f V norm P,X,s),i)).OK (packet m d f V s norm P I) 80 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [packed,selected,fst,snd,get,input,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hY' := hY
  rw [←hY.result] at hY'
  change (run FreeRectangleCacheRAM.compile (packet m d f V s norm P I)).OK
    (row L k m d f V s norm P i) _ C at hY'
  refine ⟨(seq hArgs hY').mono (by dsimp only [rowWork,s]; omega) le_rfl,?_⟩
  change FreeRectangleCacheRAM.Fits m ((a+2)^L) (run FreeRectangleCacheRAM.compile (packet m d f V s norm P I)).val ∧
    FreeRectangleCacheRAM.BundleShape m d f V (2^(s*k)) (run FreeRectangleCacheRAM.compile (packet m d f V s norm P I)).val
  rw [hY.result]
  exact ⟨hYmeta,hShape⟩

theorem tabActual {s t : Ty} (n : Prog false s w) (g : Prog false (p s w) t)
    {u : s.T} {N c C : ℕ} (v : ℕ → t.T) (w : ℕ → ℕ) (hn : N≤C)
    (hp : (run n u).OK N c C) (hg : ∀ i<N, (run g (u,i)).OK (v i) (w i) C) :
    (run (.tab n g) u).OK (Tape.tab N v) (c+4+4*N+∑ i ∈ range N,w i) C := by
  have H := (hp.pass (f:=fun l => Bill.tab l t.blank fun i => run g (u,i))
      (Bill.tab_ok w N C t.blank hn hg)).pay (t:=1) (Nat.zero_le C)
  exact H.mono (by simp [sum_add_distrib,sum_const]; omega) le_rfl

/-- Compile every occupied free descriptor once. All later grade queries
consume these cached maps and spectra through the tagged fragment emitter. -/
theorem compile_ok (L a k m f V : ℕ) (ha : Even a) (hq : a+2=2^(k+1)) (norm : ℂ) (P : Tape ℂ) :
    let d := L*a+1
    (run compile (input L k m d f V norm P)).OK (bank L k m d f V norm P)
      (work L a k m f) (cap L a k m f) := by
  intro d
  let I := input L k m d f V norm P
  let C := cap L a k m f
  let X := LinearFreeDescriptorsRAM.family L k
  let A : Ready.T := (I,X)
  have hCore : LinearFreeDescriptorsRAM.totalCap L k≤C := by dsimp only [C,cap]; omega
  have hCount : oddCount L≤C := by dsimp only [C,cap,oddCount]; omega
  have hSz : L+2≤C := by dsimp only [C,cap]; omega
  have h2 : 2≤C := by omega
  have hBase : (run baseArgs I).OK (L,k) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [baseArgs,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hA := pair (f:=(.atom .id : Prog false Input Input)) (x:=I) (Bill.one_ok I C)
    (seq hBase ((LinearFreeDescriptorsRAM.compile_ok L k).mono le_rfl hCore))
  have hL : (run (len (.atom .snd) : Prog false Ready w) A).OK (oddCount L) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,A,X,LinearFreeDescriptorsRAM.family,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hCount]
  let charge (u : ℕ) := (rowCount L k (2*u+1)+1)*(rowWork L a k m f (2*u+1)+5)+45
  have hR (u : ℕ) (hu : u<oddCount L) :
      (run (selectLayer.comp collect) (A,u)).OK
        (Tape.tab (rowCount L k (2*u+1)) (row L k m d f V (2*u+1) norm P)) (charge u) C := by
    let s := 2*u+1
    let Y := LinearFreeDescriptorsRAM.output L k s
    let J : Layer.T := (I,Y,s)
    have hU : s≤L := by dsimp only [s,oddCount] at *; omega
    have he : X.look u LinearFreeDescriptorsRAM.Output.blank=Y := by
      change (Tape.tab (oddCount L) _).look u _ = _
      rw [Tape.look_tab,if_pos hu]
    have hcap := single_le_sum (f:=fun v => rowCap L a k m f (2*v+1)+rowCount L k (2*v+1))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hu)
    have hc : rowCap L a k m f s+rowCount L k s≤C := hcap.trans (Nat.le_add_left _ _)
    have hIn : (run selectLayer (A,u)).OK J 30 C := by
      refine ⟨?_,?_,?_,?_⟩ <;>
        simp [selectLayer,op,lit,fst,snd,get,A,J,s,he,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,h2]
      all_goals omega
    have hSize : (run (len (snd (fst (.atom .snd))) : Prog false Layer w) J).OK (rowCount L k s) 7 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,fst,snd,J,Y,LinearFreeDescriptorsRAM.output,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
      exact (Nat.le_add_left _ _).trans hc
    have hRows := tabulate _ one J (rowCount L k s) 7 (rowWork L a k m f s) C _
      ((Nat.le_add_left _ _).trans hc) hSize (fun i hi =>
        (row_ok L a k m f V u i ha hq norm P hu hi).1.mono le_rfl ((Nat.le_add_right _ _).trans hc))
    exact (seq hIn hRows).mono (by change _≤(rowCount L k s+1)*(rowWork L a k m f s+5)+45; ring_nf; omega) le_rfl
  have hBank := tabActual _ (selectLayer.comp collect) _ charge hCount hL hR
  refine (seq hA hBank).mono ?_ le_rfl
  unfold work charge
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have hb : oddCount L≤L+1 := Nat.div_le_self _ _
  omega

end
end AdaptiveDFT.FreePlanBankRAM


