-- Prove2me | Definitions.hex_05.hex_f4.Def_DSubmissionAdaptiveNativeLinearAuxiliaryTransposeRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryTransposeRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:07:42.675036+00:00
-- url     : https://prove2.me/theorems/05f45a28-d83b-5995-bc44-9209940ef9db
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryTransposeRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_91.hex_ac.Def_DSubmissionAdaptiveNativeLinearAuxiliaryEndpointRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Transpose the short chart for shared auxiliary readout

The row mask at i of the transpose consists of bit i of every input row.
After this short conversion the ordinary physical compiler supplies the
unsigned forward permutation required by shared Fourier readout. -/

namespace AdaptiveDFT.LinearAuxiliaryTransposeRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (Vec Mat masks pack seq pair tabulate)
open LinearChartDescriptorRAM (word)
open Matrix
noncomputable section

def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))

abbrev Short := a w
abbrev Row := p Short w
abbrev Point := p Row w
def bit : Prog false Point w :=
  op .mod (op .div (get (fst (.atom .fst)) (.atom .snd)) (snd (.atom .fst))) (.atom (.lit 2))
def pre : Prog false Row Row :=
  .fork (.atom .fst) ((Code.fork (.atom (.lit 2)) (.atom .snd)).comp LinearCoverInitialRAM.power)
def bits : Prog false Row Short := .tab (len (.atom .fst)) bit
def permute : Prog false Row w := snd (((len (.atom .fst)).fork bits).comp LinearChartDescriptorRAM.encode)
def transpose : Prog false Short Short := .tab (.atom .len) (pre.comp permute)

def rowBits {n : ℕ} (M : Mat n) (j : Fin n) : Tape ℕ := ⟨n, fun k => (M k j).val⟩

theorem encoded {n : ℕ} (M : Mat n) (j : Fin n) : word (rowBits M j) n = pack (Mᵀ j) := by
  rw [pack,Binary.bits_loc]
  have hh (t : ℕ) : word (rowBits M j) t = ∑ i : Fin t, (rowBits M j).look i 0*2^i.val := by
    induction t with
    | zero => simp [word]
    | succ t ih => rw [word,ih,Fin.sum_univ_castSucc]; simp [mul_comm]
  rw [hh]
  apply sum_congr rfl
  intro i _
  rw [Tape.look_of_lt _ _ i.isLt]; rfl

theorem transpose_ok {n : ℕ} (M : Mat n) (cap : ℕ) (hc : 2^n+n+4≤cap) :
    (run transpose (masks M)).OK (masks Mᵀ) (155*(n+1)^2) cap := by
  let R := masks M
  have hpos := Nat.two_pow_pos n
  have hl : (run (.atom .len : Prog false Short w) R).OK n 1 cap := Bill.word_ok (show n≤cap by omega)
  have hcell (t : ℕ) (ht : t<n) : (run (pre.comp permute) (R,t)).OK ((masks Mᵀ).look t 0) (140*(n+1)) cap := by
    let j : Fin n := ⟨t,ht⟩
    let y : Row.T := (R,2^t)
    have hp := Nat.pow_le_pow_right (by decide : 0<2) ht.le
    have he := LinearCoverInitialRAM.power_ok 2 t cap (by decide) (by omega) (by omega)
    have harg : (run (Code.fork (.atom (.lit 2)) (.atom .snd) : Prog false Row (p w w)) (R,t)).OK (2,t) 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.word,Bill.one,Bill.pass]; omega
    have hpre := pair (s:=Row) (x:=(R,t)) (f:=.atom .fst) (Bill.one_ok R cap) (seq harg he)
    have hs : (run (len (.atom .fst) : Prog false Row w) y).OK n 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,y,R,masks,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay]; omega
    have hb (i : ℕ) (hi : i<n) : (run bit (y,i)).OK ((rowBits M j).look i 0) 32 cap := by
      let k : Fin n := ⟨i,hi⟩
      have hrow : R.look i 0=pack (M k) := Tape.look_of_lt _ _ hi
      have hread : (rowBits M j).look i 0=(M k j).val := Tape.look_of_lt _ _ hi
      have hbit : pack (M k)/2^t%2=(M k j).val := Binary.bits_div n (M k) j
      have hfit := LinearAuxiliaryMatrixRAM.pack_bound (M k)
      have hdiv := Nat.div_le_self (pack (M k)) (2^t)
      have hmod := Nat.mod_lt (pack (M k)/2^t) (by decide : 0<2)
      refine ⟨?_,?_,?_,?_⟩ <;> simp [bit,get,op,fst,snd,y,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
        Bill.pay,Ty.blank,hrow,hread,hbit]
      omega
    have htab := tabulate (len (.atom .fst)) bit y n 3 32 cap _ (by omega) hs hb
    have htabEq : Tape.tab n (fun i => (rowBits M j).look i 0)=rowBits M j := by
      apply Tape.ext_look (by rfl) 0; intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
    rw [htabEq] at htab
    have hbinary : LinearChartDescriptorRAM.Binary (rowBits M j) := by
      intro i hi
      rw [Tape.look_of_lt _ _ hi]
      exact (M ⟨i,hi⟩ j).val_lt
    have hpack := (LinearChartDescriptorRAM.encode_ok (rowBits M j) hbinary n le_rfl).mono le_rfl (by omega : 2^n+3≤cap)
    have hrest := seq (seq (pair hs htab) hpack) (g:=.atom .snd) (Bill.one_ok (word (rowBits M j) n) cap)
    rw [Tape.look_of_lt _ _ ht]; change (run (pre.comp permute) (R,t)).OK (pack (Mᵀ j)) _ _
    rw [←encoded M j]
    exact (seq hpre hrest).mono (by omega) le_rfl
  have h := tabulate (.atom .len) (pre.comp permute) R n 1 (140*(n+1)) cap _ (by omega) hl hcell
  have e : Tape.tab n (fun i => (masks Mᵀ).look i 0)=masks Mᵀ := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
  rw [e] at h
  exact h.mono (by ring_nf; omega) le_rfl

theorem transpose_injective {n : ℕ} (M : Mat n) (h : Function.Injective M.mulVec) :
    Function.Injective Mᵀ.mulVec := by
  have hs := (Finite.injective_iff_surjective (f:=M.mulVec)).mp h
  intro u v he
  ext i
  obtain ⟨w,hw⟩ := hs (Pi.single i 1)
  have hh := congrArg (fun z => dotProduct w z) he
  rw [M.dotProduct_transpose_mulVec,M.dotProduct_transpose_mulVec,hw,dotProduct_single_one,dotProduct_single_one] at hh
  exact hh

def addressPerm {n : ℕ} (M : Mat n) (h : Function.Injective M.mulVec) : Vec n ≃ Vec n :=
  Equiv.ofBijective M.mulVec ⟨h,(Finite.injective_iff_surjective (f:=M.mulVec)).mp h⟩

theorem fourier_readout {n : ℕ} (M : Mat n) (hi : Function.Injective M.mulVec)
    (f : Vec n → ℂ) (y : Vec n) :
    let T := addressPerm Mᵀ (transpose_injective M hi)
    (∑ x : Vec n, AdaptiveLinearCover.sign (dotProduct x y)*f (M.mulVec x)) =
      ∑ x : Vec n, AdaptiveLinearCover.sign (dotProduct x (T.symm y))*f x := by
  intro T
  apply SharedAuxiliaryChart.fourier_reindex (fun x y => AdaptiveLinearCover.sign (dotProduct x y))
    (addressPerm M hi) T
  intro x z
  have hz : Mᵀ.mulVec (T.symm z)=z := T.apply_symm_apply z
  apply congrArg AdaptiveLinearCover.sign
  change dotProduct x z = dotProduct (M.mulVec x) (T.symm z)
  calc _ = dotProduct x (Mᵀ.mulVec (T.symm z)) := congrArg (dotProduct x) hz.symm
       _ = _ := (M.dotProduct_transpose_mulVec x (T.symm z)).trans (dotProduct_comm _ _)

def converted : Prog false LinearAuxiliaryEndpointRAM.Input LinearAuxiliaryEndpointRAM.Input :=
  .fork (.fork (fst (.atom .fst))
    (((fst (snd (.atom .fst))).comp transpose).fork ((snd (snd (.atom .fst))).comp transpose))) (.atom .snd)

/-- Shared output uses the unsigned physical transpose, in forward-scatter orientation. -/
def compile : Prog false LinearAuxiliaryEndpointRAM.Input MiddleGaugeTableRAM.Gauge :=
  converted.comp (LinearAuxiliaryEndpointRAM.compile false)

theorem compile_ok {n : ℕ} (m f : ℕ) (M N : Mat n) (hn : 0 < m+n) :
    (run compile (((2^m,2^n),masks M,masks N),f)).OK
      (LinearAuxiliaryEndpointRAM.table false m f Mᵀ Nᵀ)
      (LinearAuxiliaryEndpointRAM.Work m n f+310*(n+1)^2+30) (LinearAuxiliaryEndpointRAM.Cap m n f) := by
  let x : LinearAuxiliaryEndpointRAM.Input.T := (((2^m,2^n),masks M,masks N),f)
  let S := 2^m
  let A := 2^n
  let B := S*A
  let cap := LinearAuxiliaryEndpointRAM.Cap m n f
  have hA : 0<A := Nat.two_pow_pos _
  have hS : 0<S := Nat.two_pow_pos _
  have hB : 0<B := Nat.mul_pos hS hA
  have hAB : A≤B := Nat.le_mul_of_pos_left _ hS
  have hnA : n<A := Nat.lt_two_pow_self
  have h : A+n+4≤cap := by
    by_cases h2 : 2≤B
    · have h3 := Nat.mul_le_mul_left B h2
      change A+n+4≤B*B+(B*B)^f+8; omega
    · have h3 : n=0 := by omega
      change A+n+4≤B*B+(B*B)^f+8; omega
  have hL : (run (fst (snd (.atom .fst)) : Prog false LinearAuxiliaryEndpointRAM.Input Short) x).OK (masks M) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hR : (run (snd (snd (.atom .fst)) : Prog false LinearAuxiliaryEndpointRAM.Input Short) x).OK (masks N) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hD : (run (fst (.atom .fst) : Prog false LinearAuxiliaryEndpointRAM.Input (p w w)) x).OK (S,A) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hrows := pair (seq hL (transpose_ok M cap h)) (seq hR (transpose_ok N cap h))
  have hpre := pair (pair hD hrows) (g:=.atom .snd) (Bill.one_ok f cap)
  exact (seq hpre (LinearAuxiliaryEndpointRAM.compile_ok false m f Mᵀ Nᵀ hn)).mono (by omega) le_rfl

end
end AdaptiveDFT.LinearAuxiliaryTransposeRAM


