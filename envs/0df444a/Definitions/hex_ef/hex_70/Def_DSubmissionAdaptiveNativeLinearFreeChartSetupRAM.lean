-- Prove2me | Definitions.hex_ef.hex_70.Def_DSubmissionAdaptiveNativeLinearFreeChartSetupRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeChartSetupRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:12:43.653684+00:00
-- url     : https://prove2.me/theorems/ef70e006-b9bd-5d51-88ca-2552960d466a
-- title:
--   D module Submission.AdaptiveNative.LinearFreeChartSetupRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1e.hex_ea.Def_DSubmissionAdaptiveNativeLinearFreeChartTagsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Assemble the physical chart plans for both sides of a free rectangle

The target projections and tag order are prepared once and shared by all
endpoint plans. A source plan uses the primal order. A destination plan uses
the rotated dual order and complementary prefix dimension. Each indexed
output row can be fed directly to the auxiliary and canonical label compilers. -/

namespace AdaptiveDFT.LinearFreeChartSetupRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeProjectionRAM (Bits Row)
open LinearFreeMembersRAM (Words)
noncomputable section

abbrev Projection := Ty.a Row
abbrev Heads := p Bits Bits
abbrev Chart := p Heads LinearFreeChartTagsRAM.Output
abbrev Context := p w (p LinearFreeMembersRAM.Output Chart)
abbrev Plan := LinearAuxiliaryChartCompilerRAM.Plan
abbrev Bank := Ty.a (p w Plan)
abbrev Output := p Bank Bank
abbrev Key := p (p w Chart) (p w Bits)
abbrev Prepared := p (p w w) LinearFreeMembersRAM.Output
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s u : Ty} (f : Prog false s (Ty.a u)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)

def take (isOmitted : Bool) : Prog false Projection Bits :=
  let r := fst (get (.atom .fst) (.atom .snd))
  .tab (.atom .len) (if isOmitted then snd r else fst r)
def chart : Prog false LinearFreeChartTagsRAM.Source Chart :=
  (((Code.atom .snd).comp (take false)).fork ((Code.atom .snd).comp (take true))).fork LinearFreeChartTagsRAM.compile
def geometry : Prog false LinearFreeProjectionRAM.Input Chart :=
  ((snd (.atom .fst)).fork LinearFreeProjectionRAM.compile).comp chart

def firsts (R : Projection.T) (isOmitted : Bool) := Tape.tab R.len (fun i =>
  let p := (R.look i Row.blank).1
  if isOmitted then p.2 else p.1)
def chartData (L q : ℕ) (T : Words.T) : Chart.T :=
  let R := LinearFreeProjectionRAM.result L q T
  ((firsts R false,firsts R true),LinearFreeChartTagsRAM.result q R)

def one (dst : Bool) : Prog false Key (p w Plan) :=
  let hdr := fst (.atom .fst)
  let aux := snd (.atom .fst)
  let heads := fst aux
  let tags := snd aux
  let words := snd tags
  let dual := fst (snd words)
  let height := snd (snd words)
  let slots := if dst then dual else fst words
  let h := if dst then op .sub (len dual) height else height
  let src := hdr.fork ((snd (.atom .snd)).fork ((fst heads).fork ((snd heads).fork (fst tags))))
  (fst (.atom .snd)).fork ((src.fork slots).fork h)
def side (dst : Bool) : Prog false Context Words :=
  if dst then snd (fst (.atom .snd)) else fst (fst (.atom .snd))
def request (dst : Bool) : Prog false (p Context w) Key :=
  ((fst (.atom .fst)).fork (snd (snd (.atom .fst)))).fork (get ((Code.atom .fst).comp (side dst)) (.atom .snd))
def plans (dst : Bool) : Prog false Context Bank :=
  .tab (len (side dst)) ((request dst).comp (one dst))
def target : Prog false Prepared LinearFreeProjectionRAM.Input := (Code.atom .fst).fork (snd (.atom .snd))
def assemble : Prog false Prepared Context :=
  (op .sub (snd (.atom .fst)) (lit 2)).fork ((Code.atom .snd).fork (target.comp geometry))

/-- Prepare all numbered auxiliary/canonical chart-plan arguments from
the two member banks and the ambient L,q dimensions. -/
def fromMembers : Prog false Prepared Output := assemble.comp ((plans false).fork (plans true))

def plan (a : ℕ) (G : Chart.T) (dst : Bool) (e : (p w Bits).T) : (p w Plan).T :=
  let slots := if dst then G.2.2.2.1 else G.2.2.1
  let h := if dst then slots.len-G.2.2.2.2 else G.2.2.2.2
  (e.1,((a,e.2,G.1.1,G.1.2,G.2.1),slots),h)
def numbered (a : ℕ) (G : Chart.T) (dst : Bool) (E : Words.T) :=
  Tape.tab E.len (fun i => plan a G dst (E.look i (0,Tape.empty _)))
def banks (L q : ℕ) (S T : Words.T) : Output.T :=
  let G := chartData L q T
  (numbered (q-2) G false S,numbered (q-2) G true T)

def geometryWork (L q H : ℕ) := 200*(L+1)*(q+H+1)+1200*(L*q+2)^2+60*(L+1)+30
def geometryCap (L q H : ℕ) := 6*(L*q+1)+L+q+H+20
def work (L q n m : ℕ) := geometryWork L q m+190*(n+m+2)+60
def cap (L q n m : ℕ) := geometryCap L q m+n+10

theorem take_ok (d : Bool) (R : Projection.T) (C : ℕ) (hc : R.len≤C) :
    (run (take d) R).OK (firsts R d) (25*(R.len+1)) C := by
  let r := fst (get (.atom .fst) (.atom .snd) : Prog false (p Projection w) Row)
  let f := if d then snd r else fst r
  have hr (i : ℕ) (_hi : i<R.len) : (run f (R,i)).OK ((firsts R d).pos ⟨i,_hi⟩) 18 C := by
    cases d <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [f,r,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  exact (tabulate (.atom .len) f R R.len 1 18 C _ hc (Bill.word_ok hc) hr).mono (by omega) le_rfl

theorem geometry_ok (L q : ℕ) (T : Words.T) (hq : 0<q) :
    (run geometry ((L,q),T)).OK (chartData L q T) (geometryWork L q T.len) (geometryCap L q T.len) := by
  let R := LinearFreeProjectionRAM.result L q T
  let C := geometryCap L q T.len
  have hlen : R.len=L := rfl
  have hcn : L+q+T.len+4≤C := by dsimp [C,geometryCap]; omega
  have hcap : LinearFreeChartTagsRAM.cap q R≤C := by change 5*(L*q+1)+L+q+10≤6*(L*q+1)+L+q+T.len+20; omega
  have hqword : (run (snd (.atom .fst) : Prog false LinearFreeProjectionRAM.Input w) ((L,q),T)).OK q 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hstage := pair hqword ((LinearFreeProjectionRAM.compile_ok L q T).mono le_rfl hcn)
  have ht (d : Bool) := seq (f:=(Code.atom .snd : Prog false LinearFreeChartTagsRAM.Source Projection)) (x:=(q,R))
    (Bill.one_ok R C) (take_ok d R C (by rw [hlen]; omega))
  have htags := (LinearFreeChartTagsRAM.compile_ok q R hq (LinearFreeChartTagsRAM.projection_bounded L q T)).mono le_rfl hcap
  exact (seq hstage (g:=chart) (pair (pair (ht false) (ht true)) htags)).mono
    (by dsimp [geometryWork,LinearFreeChartTagsRAM.work]; rw [hlen]; omega) le_rfl

theorem plans_ok (dst : Bool) (a : ℕ) (G : Chart.T) (S T : Words.T) (C : ℕ)
    (hs : S.len≤C) (ht : T.len≤C) (hd : G.2.2.2.1.len≤C) :
    let E := if dst then T else S
    (run (plans dst) (a,(S,T),G)).OK (numbered a G dst E) (185*(E.len+1)) C := by
  intro E
  let x : Context.T := (a,(S,T),G)
  have hn : (run (len (side dst)) x).OK E.len 8 C := by
    cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [side,len,fst,snd,x,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,ht,hs]
  have hi (i : ℕ) (_hi : i<E.len) : (run ((request dst).comp (one dst)) (x,i)).OK
      (plan a G dst (E.look i (0,Tape.empty _))) 160 C := by
    let u := E.look i (0,Tape.empty _)
    have hreq : (run (request dst) (x,i)).OK ((a,G),u) 36 C := by
      cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [request,side,fst,snd,get,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
    have hone : (run (one dst) ((a,G),u)).OK (plan a G dst u) 120 C := by
      cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [one,fst,snd,op,len,Code.run,Atom.run,NOp.run,
        Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
    exact (seq hreq hone).mono (by omega) le_rfl
  exact (tabulate _ _ x E.len 8 160 C _ (by dsimp [E]; split <;> assumption) hn hi).mono (by omega) le_rfl

theorem fromMembers_ok (L q : ℕ) (S T : Words.T) (hq : 0<q) :
    (run fromMembers ((L,q),S,T)).OK (banks L q S T) (work L q S.len T.len) (cap L q S.len T.len) := by
  let C := cap L q S.len T.len
  let G := chartData L q T
  let x : Prepared.T := ((L,q),S,T)
  have hC : geometryCap L q T.len≤C := by dsimp [C,cap]; omega
  have hsmall : q+S.len+T.len+3≤C := by dsimp [C,cap,geometryCap]; omega
  have harg : (run target x).OK ((L,q),T) 8 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [target,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hn : (run (op .sub (snd (.atom .fst)) (lit 2) : Prog false Prepared w) x).OK (q-2) 12 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,snd,lit,x,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
  have hctx := pair hn (pair (f:=(Code.atom .snd : Prog false Prepared LinearFreeMembersRAM.Output)) (x:=x) (Bill.one_ok (S,T) C)
    (seq harg ((geometry_ok L q T hq).mono le_rfl hC)))
  let R := LinearFreeProjectionRAM.result L q T
  have hd : G.2.2.2.1.len≤C := by
    change (LinearFreeChartTagsRAM.stars q R).length+2≤C
    have hstar (d : Bool) : (LinearFreeChartTagsRAM.list d q R (L*q)).length≤L*q := by
      simpa [LinearFreeChartTagsRAM.list] using List.length_filter_le (LinearFreeChartTagsRAM.keep d q R) (List.range (L*q))
    change (LinearFreeChartTagsRAM.list true q R (L*q)++LinearFreeChartTagsRAM.list false q R (L*q)).length+2≤C
    rw [List.length_append]
    have hA := hstar true
    have hB := hstar false
    dsimp [C,cap,geometryCap]; omega
  have hside (d : Bool) := plans_ok d (q-2) G S T C (by omega) (by omega) hd
  exact (seq (f:=assemble) hctx (pair (hside false) (hside true))).mono (by dsimp [work]; omega) le_rfl

def dimensions : Prog false LinearFreeMembersRAM.Input (p w w) :=
  (fst (.atom .fst)).fork (((lit 2).fork (op .add (snd (.atom .fst)) (lit 1))).comp LinearCoverInitialRAM.power)

/-- The full numeric chart join consumes one descriptor and its live cover
family. No endpoint letter, chart ordering, or projection set is supplied. -/
def prepare : Prog false LinearFreeMembersRAM.Input Output :=
  (dimensions.fork LinearFreeMembersRAM.prepare).comp fromMembers

def fullWork (L s k : ℕ) := LinearFreeMembersRAM.work L s k+
  work L (2^(k+1)) (2^(s*k)) (2^(s*k))+25*(k+2)+50
def fullCap (L s k : ℕ) := max (LinearFreeMembersRAM.cap L s k)
  (cap L (2^(k+1)) (2^(s*k)) (2^(s*k)))+k+2^(k+1)+10

theorem pieces (a b k q : ℕ) : a≤ max a b+k+q+10 ∧ b≤ max a b+k+q+10 ∧
    2≤ max a b+k+q+10 ∧ k+1≤ max a b+k+q+10 ∧ q≤ max a b+k+q+10 := by omega

theorem prepare_ok {s k : ℕ} (L m f c : ℕ) (j : Fin (AdaptiveLinearCondition.roundBudget (k+1) s))
    (hj : (LinearCoverLiveSpectrumRAM.active j).Nonempty) (hs : s≤L) (hm : m<2^L)
    (hf : f≤(2^(k+1))^L) (hc : c<2^s) :
    let d : LinearFreeDescriptorsRAM.Descriptor.T := ((m,j.val),f,c)
    let z := LinearFreeMembersRAM.Z j hj
    let q := 2^(k+1)
    let S := LinearFreeMembersRAM.endpoint false q L m f c z
    let T := LinearFreeMembersRAM.endpoint true q L m f c z
    (run prepare ((L,k),(LinearCoverLiveSpectrumRAM.colours s k,LinearCoverLiveSpectrumRAM.spectra s k),d)).OK
      (banks L q S T) (fullWork L s k) (fullCap L s k) := by
  intro d z q S T
  let x : LinearFreeMembersRAM.Input.T := ((L,k),(LinearCoverLiveSpectrumRAM.colours s k,LinearCoverLiveSpectrumRAM.spectra s k),d)
  let C := fullCap L s k
  obtain ⟨h₁,h₂,hmin,hk,hq⟩ := pieces (LinearFreeMembersRAM.cap L s k) (cap L q S.len T.len) k q
  change 2≤C at hmin
  change k+1≤C at hk
  change q≤C at hq
  have hL : (run (fst (.atom .fst) : Prog false LinearFreeMembersRAM.Input w) x).OK L 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hd : (run ((lit 2).fork (op .add (snd (.atom .fst)) (lit 1)) : Prog false LinearFreeMembersRAM.Input (p w w)) x).OK (2,k+1) 16 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [lit,op,snd,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hpow := seq hd (LinearCoverInitialRAM.power_ok 2 (k+1) C (by decide) (by omega) (show q≤C by omega))
  have hh := (LinearFreeMembersRAM.prepare_ok L m f c j hj hs hm hf hc).mono le_rfl h₁
  have hinput := pair (f:=dimensions) (x:=x) (pair hL hpow) hh
  exact (seq hinput ((fromMembers_ok L q S T (Nat.two_pow_pos _)).mono le_rfl h₂)).mono
    (by change _+work L q (2^(s*k)) (2^(s*k))+1≤_; dsimp [fullWork,q]; omega) le_rfl

end
end AdaptiveDFT.LinearFreeChartSetupRAM


