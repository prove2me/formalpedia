-- Prove2me | Definitions.hex_2d.hex_c4.Def_DSubmissionAdaptiveNativeLinearPhysicalChartsRAM
-- name    : DSubmissionAdaptiveNativeLinearPhysicalChartsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:51:30.758379+00:00
-- url     : https://prove2.me/theorems/2dc43782-6cfb-5d30-82b7-9367dc5d2769
-- title:
--   D module Submission.AdaptiveNative.LinearPhysicalChartsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ab.hex_d3.Def_DSubmissionAdaptiveNativeMiddleGaugeTableRAM
import Definitions.hex_b1.hex_58.Def_DSubmissionAdaptiveNativeNewtonFrequencyDecodeRAM
import Definitions.hex_f3.hex_95.Def_DSubmissionAdaptiveNativeLinearAdaptedPivot

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Signed alignment of a free endpoint

In adapted order the low bit is the endpoint coefficient, the next h bits are
frequencies, and the rest are the nonprefix, nonpivot coefficients. Inserting
one zero at the pivot restores canonical slots. Addition of the endpoint changes
the representative by a rank-one correction. Its low canonical bits give the
phase of the frequency translation.
-/

namespace AdaptiveDFT.LinearPhysicalChartsRAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGaugeTableRAM (parity)
open AdaptiveSignedRoutingRAM (Cell bounded injectiveAddress liftColumns)
noncomputable section

/-- Insert a zero bit at the position whose stride is R. -/
def insertZero (R z : ℕ) := z%R + R*(2*(z/R))

def scalar (F g i : ℕ) := (i%2 + parity (i/2/F) g)%2

def representative (F R v g i : ℕ) :=
  (F*insertZero R (i/2/F)) ^^^ (scalar F g i*v)

/-- Source half of `route_map.align`, in the runtime's low-frequency order. -/
def align (F R v g i : ℕ) : ℕ × ℕ :=
  let c := representative F R v g i
  (i/2%F + F*(c/F), parity (i/2%F) (c%F))

/-- The representative formula before packing. B is the canonical chart and z
is the canonical vector with zero pivot and zero frequency prefix. -/
theorem canonical_representative {ι E : Type*} [AddCommGroup E] [Module AdaptiveLabelFrames.Bit E]
    (B : (ι → AdaptiveLabelFrames.Bit) ≃ₗ[AdaptiveLabelFrames.Bit] E) (v : E)
    (c : E →ₗ[AdaptiveLabelFrames.Bit] AdaptiveLabelFrames.Bit) (p : ι)
    (t : AdaptiveLabelFrames.Bit) (z : LinearAdaptedPivot.Rest p) :
    B.symm (LinearAdaptedPivot.synth B v c p (t,z)) = z.val + (t+c (B z.val)) • B.symm v := by
  simp [LinearAdaptedPivot.synth]

theorem insert_lt {R T z : ℕ} (hR : 0<R) (hz : z<R*T) : insertZero R z<2*(R*T) := by
  have h1 := Nat.mod_lt z hR
  have h2 : z/R<T := (Nat.div_lt_iff_lt_mul hR).mpr (by simpa [mul_comm] using hz)
  have h3 := Nat.mul_le_mul_left (2*R) (show z/R+1≤T by omega)
  dsimp [insertZero]
  nlinarith

theorem insert_div {R : ℕ} (hR : 0<R) (z : ℕ) : insertZero R z/R=2*(z/R) := by
  simp [insertZero,Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt (Nat.mod_lt z hR)]

theorem insert_inj {R : ℕ} (hR : 0<R) {x y : ℕ} (e : insertZero R x=insertZero R y) : x=y := by
  have hm := congrArg (·%R) e
  have hd := congrArg (·/R) e
  simp only [insert_div hR] at hd
  simp [insertZero] at hm
  have he : x/R=y/R := by omega
  have hx := Nat.mod_add_div x R
  have hy := Nat.mod_add_div y R
  rw [he] at hx
  omega

theorem high_bit (h r v i g : ℕ) (hp : (v/2^h).testBit r=true) :
    ((representative (2^h) (2^r) v g i)/2^h).testBit r = decide (scalar (2^h) g i=1) := by
  have hzero (z : ℕ) : (insertZero (2^r) z).testBit r=false := by
    rw [Nat.testBit_eq_decide_div_mod_eq,insert_div (by positivity)]
    simp
  have hs := Nat.mod_two_eq_zero_or_one (i%2+parity (i/2/2^h) g)
  change scalar (2^h) g i=0 ∨ scalar (2^h) g i=1 at hs
  rcases hs with hs|hs <;> simp [representative,hs,Nat.xor_div_two_pow,hzero,hp]

theorem split_scalar {F g x y : ℕ}
    (hq : x/2/F=y/2/F) (hf : x/2%F=y/2%F) (hs : scalar F g x=scalar F g y) : x=y := by
  have hx := Nat.mod_add_div (x/2) F
  have hy := Nat.mod_add_div (y/2) F
  rw [hq,hf] at hx
  dsimp [scalar] at hs
  rw [hq] at hs
  omega

theorem align_injective (h r v g : ℕ) (hp : (v/2^h).testBit r=true) :
    Function.Injective (fun i => (align (2^h) (2^r) v g i).1) := by
  intro x y e
  let F := 2^h
  let R := 2^r
  have hF : 0<F := by dsimp [F]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  let C := representative F R v g
  change x/2%F + F*(C x/F) = y/2%F + F*(C y/F) at e
  have hf := congrArg (·%F) e
  simp at hf
  have hc := congrArg (·/F) e
  simp only [Nat.add_mul_div_left _ _ hF,Nat.div_eq_of_lt (Nat.mod_lt _ hF),zero_add] at hc
  have hb := congrArg (fun z => z.testBit r) hc
  change ((representative (2^h) (2^r) v g x)/2^h).testBit r = _ at hb
  rw [high_bit h r v x g hp, high_bit h r v y g hp] at hb
  have hsx := Nat.mod_lt (x%2+parity (x/2/F) g) (by decide : 0<2)
  have hsy := Nat.mod_lt (y%2+parity (y/2/F) g) (by decide : 0<2)
  change scalar F g x<2 at hsx
  change scalar F g y<2 at hsy
  have hs : scalar F g x=scalar F g y := by
    change decide (scalar F g x=1)=decide (scalar F g y=1) at hb
    simp at hb
    omega
  change (F*insertZero R (x/2/F) ^^^ scalar F g x*v)/2^h = (F*insertZero R (y/2/F) ^^^ scalar F g y*v)/2^h at hc
  rw [hs,Nat.xor_div_two_pow,Nat.xor_div_two_pow] at hc
  simp only [show F=2^h from rfl,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.xor_left_inj] at hc
  exact split_scalar (insert_inj hR hc) hf hs

structure Layout where
  h : ℕ
  r : ℕ
  tailBits : ℕ
  endpoint : ℕ
  covector : ℕ
  deriving Inhabited

namespace Layout

def F (l : Layout) := 2^l.h
def R (l : Layout) := 2^l.r
def d (l : Layout) := l.h+l.r+l.tailBits+1
def N (l : Layout) := 2^l.d

def Valid (l : Layout) := l.endpoint<l.N ∧ l.covector<l.N ∧ (l.endpoint/l.F).testBit l.r=true

def cells (l : Layout) := Tape.tab l.N (align l.F l.R l.endpoint l.covector)

theorem size_formula (l : Layout) : l.N=2*l.F*(l.R*2^l.tailBits) := by
  dsimp [N,d,F,R]; rw [pow_succ,pow_add,pow_add]; ring

theorem rep_bound (l : Layout) (hv : l.Valid) {i : ℕ} (hi : i<l.N) :
    l.F*insertZero l.R (i/2/l.F)<l.N ∧ scalar l.F l.covector i*l.endpoint<l.N := by
  have hF := Nat.two_pow_pos l.h
  have hR := Nat.two_pow_pos l.r
  change 0<l.F at hF
  change 0<l.R at hR
  have hq : i/2/l.F < l.R*2^l.tailBits := by
    apply (Nat.div_lt_iff_lt_mul hF).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    simpa [size_formula,mul_assoc,mul_comm,mul_left_comm] using hi
  have h1 := Nat.mul_lt_mul_of_pos_left (insert_lt hR hq) hF
  have hs := Nat.mod_two_eq_zero_or_one (i%2+parity (i/2/l.F) l.covector)
  change scalar l.F l.covector i=0 ∨ scalar l.F l.covector i=1 at hs
  refine ⟨by simpa [size_formula,mul_assoc,mul_comm,mul_left_comm] using h1,?_⟩
  rcases hs with hs|hs <;> simp [hs,hv.1,show 0<l.N from Nat.two_pow_pos _]

theorem cells_bounded (l : Layout) (hv : l.Valid) : bounded l.cells := by
  intro i hi
  change i < l.N at hi
  have hF : 0<l.F := Nat.two_pow_pos _
  obtain ⟨h1,h2⟩ := rep_bound l hv hi
  let c := representative l.F l.R l.endpoint l.covector i
  have hc : c<l.N := Nat.xor_lt_two_pow h1 h2
  have hq : c/l.F < 2*(l.R*2^l.tailBits) := (Nat.div_lt_iff_lt_mul hF).mpr (by simpa [size_formula,mul_assoc,mul_comm,mul_left_comm] using hc)
  have hq' := Nat.mul_le_mul_left l.F (Nat.succ_le_of_lt hq)
  have hf := Nat.mod_lt (i/2) hF
  rw [Nat.mul_succ] at hq'
  rw [cells,Tape.look_tab,if_pos hi,Tape.len_tab]
  refine ⟨?_,Nat.mod_lt _ (by decide)⟩
  change i/2%l.F + l.F*(c/l.F) < l.N
  rw [size_formula]; nlinarith

theorem cells_injective (l : Layout) (hv : l.Valid) : injectiveAddress l.cells := by
  intro i hi j hj e
  change i<l.N at hi
  change j<l.N at hj
  simp only [cells,Tape.look_tab,if_pos hi,if_pos hj] at e
  exact align_injective _ _ _ _ hv.2.2 e

end Layout

abbrev Gauge := a Cell
abbrev Words := p (p w w) (p (p w w) (p w w))
abbrev Prepared := p Words Gauge
abbrev Row := p Prepared w
abbrev Dot := p (p w Gauge) (p w w)

def Layout.words (l : Layout) : Words.T := ((l.d,l.N),(l.F,l.R),l.endpoint,l.covector)

def fst {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .fst)
def snd {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .snd)
def op {s : Ty} (f : NOp) (x y : Prog false s w) := (x.fork y).comp (.atom (.int f))
def get {s t : Ty} (v : Prog false s (a t)) (i : Prog false s w) := (v.fork i).comp (.atom .look)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g x).OK z B P) :
    (run (f.fork g) x).OK (y,z) (A+(B+1)) P := hf.pass (hg.pass (Bill.one_ok _ _))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g y).OK z B P) :
    (run (f.comp g) x).OK z (A+B+1) P := (hf.pass hg).pay (Nat.zero_le P)

def dotRead : Prog false Dot w := snd (get (snd (.atom .fst))
  (op .add (fst (.atom .snd)) (op .mul (fst (.atom .fst)) (snd (.atom .snd)))))

theorem dot_ok (d x y P : ℕ) (hx : x<2^d) (hy : y<2^d) (hP : (2^d)*(2^d)+4≤P) :
    (run dotRead ((2^d,MiddleGaugeTableRAM.digits d),x,y)).OK (parity x y) 30 P := by
  have he := MiddleGaugeTableRAM.digit_at hx hy
  have hm := Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at hm
  refine ⟨?_,?_,?_,?_⟩ <;> simp [dotRead,get,op,fst,snd,Code.run,Atom.run,NOp.run,Bill.pay,
    Bill.pass,Bill.one,Bill.word,Ty.blank,he]
  omega

def dim : Prog false Row w := fst (fst (fst (.atom .fst)))
def size : Prog false Row w := snd (fst (fst (.atom .fst)))
def freqStride : Prog false Row w := fst (fst (snd (fst (.atom .fst))))
def pivotStride : Prog false Row w := snd (fst (snd (fst (.atom .fst))))
def vWord : Prog false Row w := fst (snd (snd (fst (.atom .fst))))
def gWord : Prog false Row w := snd (snd (snd (fst (.atom .fst))))
def gauges : Prog false Row Gauge := snd (.atom .fst)
def half : Prog false Row w := op .div (.atom .snd) (.atom (.lit 2))
def freq : Prog false Row w := op .mod half freqStride
def tail : Prog false Row w := op .div half freqStride
def insertion : Prog false Row w := op .mul freqStride
  (op .add (op .mod tail pivotStride) (op .mul pivotStride (op .mul (.atom (.lit 2)) (op .div tail pivotStride))))
def dotPrep : Prog false Row (p w Gauge) := size.fork gauges
def phaseArg : Prog false Row Dot := dotPrep.fork (tail.fork gWord)
def activation : Prog false Row w := op .mod
  (op .add (op .mod (.atom .snd) (.atom (.lit 2))) (phaseArg.comp dotRead)) (.atom (.lit 2))
def xorArgs : Prog false Row (p w (p w w)) := dim.fork (insertion.fork (op .mul activation vWord))
def computeRep : Prog false Row w := fst (xorArgs.comp NewtonFrequencyDecodeRAM.decode)

abbrev Found := p Row w
def finishArgs : Prog false Found Dot := ((Code.comp (.atom .fst) dotPrep).fork
  ((Code.comp (.atom .fst) freq).fork (op .mod (.atom .snd) (.comp (.atom .fst) freqStride))))
def target : Prog false Found w :=
  let F := Code.comp (.atom .fst) freqStride
  op .add (.comp (.atom .fst) freq) (op .mul F (op .div (.atom .snd) F))
def finish : Prog false Found Cell := target.fork (finishArgs.comp dotRead)
def cell : Prog false Row Cell := (Code.fork (.atom .id) computeRep).comp finish
def tablePrepared : Prog false Prepared Gauge := .tab (snd (fst (.atom .fst))) cell
def prepare : Prog false Words Prepared := Code.fork (.atom .id) ((fst (.atom .fst)).comp MiddleGaugeTableRAM.build)

/-- Build the signed half-digit chart directly from its endpoint and pairing masks. -/
def compileHalf : Prog false Words Gauge := prepare.comp tablePrepared

def Layout.peak (l : Layout) := l.N*l.N+l.d+10

def Layout.work (l : Layout) := 720*(l.N*l.N+1)+700*(l.d+1)*(l.N+1)

theorem stride_bounds (l : Layout) : 0<l.F ∧ l.F≤l.N ∧ 0<l.R ∧ l.R≤l.N ∧ l.N≤l.N*l.N := by
  have hf : l.h≤l.d := by dsimp [Layout.d]; omega
  have hr : l.r≤l.d := by dsimp [Layout.d]; omega
  exact ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (by decide) hf, Nat.two_pow_pos _,
    Nat.pow_le_pow_right (by decide) hr,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩

theorem cell_ok (l : Layout) (hv : l.Valid) {i : ℕ} (hi : i<l.N) :
    let u : Row.T := ((l.words,MiddleGaugeTableRAM.digits l.d),i)
    (run cell u).OK (align l.F l.R l.endpoint l.covector i) (148*l.d+450) l.peak := by
  intro u
  obtain ⟨hF,hFN,hR,hRN,hNN⟩ := stride_bounds l
  obtain ⟨hb,hm⟩ := Layout.rep_bound l hv hi
  let F := l.F
  let R := l.R
  let Q := i/2/F
  let activated := scalar F l.covector i
  let c := representative F R l.endpoint l.covector i
  have hQ : Q<l.N := (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt hi)
  have hQa : i/2/l.F<l.N := hQ
  have hfreq : i/2%F<l.N := (Nat.mod_lt _ hF).trans_le hFN
  have hpeak : l.N*l.N+4≤l.peak := by dsimp [Layout.peak]; omega
  have h2 : 2≤l.peak := by omega
  have hpar := Nat.mod_lt (Q &&& l.covector).bitIndices.length (by decide : 0<2)
  change parity Q l.covector<2 at hpar
  have ha : (run phaseArg u).OK ((l.N,MiddleGaugeTableRAM.digits l.d),Q,l.covector) 64 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [phaseArg,dotPrep,size,gauges,tail,half,freqStride,gWord,op,fst,snd,u,Layout.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hdot := seq ha (dot_ok l.d Q l.covector l.peak hQ hv.2.1 hpeak)
  have hlo : (run (op .mod (.atom .snd) (.atom (.lit 2)) : Prog false Row w) u).OK (i%2) 5 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have ha' := (pair hlo hdot).pass (f:=fun v => NOp.run .add v) (Bill.word_ok (show i%2+parity Q l.covector≤l.peak by dsimp [Layout.peak]; omega))
  have hadd := ha'.pay (t:=1) (Nat.zero_le l.peak)
  have hmod := (pair (f:=op .add (op .mod (.atom .snd) (.atom (.lit 2))) (phaseArg.comp dotRead)) hadd
    (g:=(.atom (.lit 2) : Prog false Row w)) (Bill.word_ok h2)).pass (f:=fun v => NOp.run .mod v)
      (Bill.word_ok (show (i%2+parity Q l.covector)%2≤l.peak by omega))
  have hw : (run activation u).OK activated 112 l.peak := (hmod.pay (t:=1) (Nat.zero_le l.peak)).mono (by omega) le_rfl
  have hvread : (run vWord u).OK l.endpoint 10 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [vWord,snd,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hmask : (run (op .mul activation vWord) u).OK (activated*l.endpoint) 128 l.peak :=
    (((pair hw hvread).pass (f:=fun v => NOp.run .mul v) (Bill.word_ok (show activated*l.endpoint≤l.peak from hm.le.trans (by dsimp [Layout.peak]; omega)))).pay (t:=1) (Nat.zero_le l.peak)).mono (by omega) le_rfl
  have hins : insertZero R Q ≤ F*insertZero R Q := Nat.le_mul_of_pos_left _ hF
  have hmul : R*(2*(Q/R)) ≤ insertZero R Q := by dsimp [insertZero]; omega
  have hsmall : 2*(Q/R)≤R*(2*(Q/R)) := Nat.le_mul_of_pos_left _ hR
  have hraw : (run insertion u).OK (F*insertZero R Q) 110 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp only [insertion,tail,half,freqStride,pivotStride,op,fst,snd,u,Layout.words,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,max_le_iff,and_true]
    all_goals change F*insertZero R Q < l.N at hb
    all_goals dsimp [Q,F,R,insertZero] at hQ hins hmul hsmall hb ⊢
    all_goals have := Nat.mod_lt (i/2/l.F) hR; have := Nat.div_le_self (i/2/l.F) l.R; omega
  have hd : (run dim u).OK l.d 7 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dim,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hdecode : (run NewtonFrequencyDecodeRAM.decode (l.d,F*insertZero R Q,activated*l.endpoint)).OK
      (NewtonFrequencyDecodeRAM.fields _ _) (148*l.d+7) l.peak := (NewtonFrequencyDecodeRAM.decode_ok l.d _ _ hb hm).mono le_rfl (show _≤l.peak by change l.N+l.d+4≤_; dsimp [Layout.peak]; omega)
  have hrep : (run computeRep u).OK c (148*l.d+258) l.peak := by
    have hr := seq (seq (pair hd (pair hraw hmask)) hdecode) (g:=(.atom .fst)) (Bill.one_ok c l.peak)
    exact hr.mono (by omega) le_rfl
  have hc : c<l.N := Nat.xor_lt_two_pow hb hm
  have hcF : c%F<l.N := (Nat.mod_lt _ hF).trans_le hFN
  have hfreqA : i/2%l.F<l.N := hfreq
  have hcFA : c%l.F<l.N := hcF
  have haout : (run finishArgs (u,c)).OK ((l.N,MiddleGaugeTableRAM.digits l.d),i/2%F,c%F) 64 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [finishArgs,dotPrep,size,gauges,freq,half,freqStride,op,fst,snd,u,Layout.words,Code.run,Atom.run,NOp.run,Bill.one,Bill.pay,Bill.word,Bill.pass]
    omega
  have hsign := seq haout (dot_ok l.d _ _ l.peak hfreq hcF hpeak)
  have hout := (l.cells_bounded hv i hi).1
  change (l.cells.look i (0,0)).1<l.N at hout
  simp only [Layout.cells,Tape.look_tab,if_pos hi] at hout
  change i/2%F+F*(c/F)<l.N at hout
  have haddr : (run target (u,c)).OK (i/2%F+F*(c/F)) 60 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [target,freq,half,freqStride,op,fst,snd,u,Layout.words,Code.run,Atom.run,NOp.run,Bill.one,Bill.pay,Bill.word,Bill.pass]
    all_goals dsimp [F] at hout; have := Nat.div_le_self c l.F; omega
  have hh := seq (pair (f:=(.atom .id)) (Bill.one_ok u l.peak) hrep) (pair haddr hsign)
  exact hh.mono (by omega) le_rfl


theorem compileHalf_ok (l : Layout) (hv : l.Valid) :
    (run compileHalf l.words).OK l.cells l.work l.peak := by
  obtain ⟨_,_,_,_,hNN⟩ := stride_bounds l
  let u : Prepared.T := (l.words,MiddleGaugeTableRAM.digits l.d)
  have hd : (run (fst (.atom .fst) : Prog false Words w) l.words).OK l.d 3 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hg := (MiddleGaugeTableRAM.build_ok l.d).mono (Nat.le_refl _)
    (show MiddleGaugeTableRAM.volume l.d+4≤l.peak by change l.N*l.N+4≤_; dsimp [Layout.peak]; omega)
  have hp := pair (f:=(.atom .id)) (Bill.one_ok l.words l.peak) (seq hd hg)
  have hl : (run (snd (fst (.atom .fst)) : Prog false Prepared w) u).OK l.N 5 l.peak := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have ht := Bill.tab_ok (fun _ => 148*l.d+450) l.N l.peak ((0,0):ℕ×ℕ)
    (by dsimp [Layout.peak]; omega) (fun i hi => cell_ok l hv hi)
  have htab := (hl.pass ht).pay (t:=1) (Nat.zero_le l.peak)
  have ho := seq hp (g:=tablePrepared) htab
  apply ho.mono _ le_rfl
  simp [Layout.work,show MiddleGaugeTableRAM.volume l.d=l.N*l.N from rfl]
  nlinarith [Nat.zero_le (l.N*l.d)]

end
end AdaptiveDFT.LinearPhysicalChartsRAM


