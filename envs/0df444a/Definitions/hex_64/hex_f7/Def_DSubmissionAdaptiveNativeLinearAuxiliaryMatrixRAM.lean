-- Prove2me | Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:40:08.16377+00:00
-- url     : https://prove2.me/theorems/64f7f593-5e72-5278-9e81-73eace4d2c5a
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryMatrixRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_f7.hex_72.Def_DSubmissionAdaptiveNativeLinearChartDescriptorRAM
import Definitions.hex_9f.hex_24.Def_DSubmissionRippleRoleMoves
import Definitions.hex_ba.hex_5b.Def_DSubmissionAdaptiveNativeSharedAuxiliaryChart

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Short, packed binary matrices for auxiliary endpoint charts

A matrix stores one integer per output coordinate. The bit at position j
is the coefficient of the j-th input bit. Each table entry packs the
parities of the input against all row masks, least significant bit first. -/

namespace AdaptiveDFT.LinearAuxiliaryMatrixRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames (Bit unit)
open MiddleGaugeTableRAM (parity)
open LinearChartDescriptorRAM (word)
open LinearPhysicalChartCorrectness (bit)
noncomputable section

abbrev Vec (n : ℕ) := Fin n → Bit
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) Bit
def pack {n : ℕ} (v : Vec n) := (Binary.bits n).loc v
def masks {n : ℕ} (M : Mat n) : Tape ℕ := ⟨n,fun j => pack (M j)⟩
def rowBits (R : Tape ℕ) (x : ℕ) := Tape.tab R.len fun j => parity (R.look j 0) x
def image (R : Tape ℕ) (x : ℕ) := word (rowBits R x) R.len
def bank (R : Tape ℕ) := Tape.tab (2^R.len) (image R)

theorem bits_pack {n : ℕ} (v : Vec n) (j : Fin n) : bit (pack v) j=v j := by
  unfold bit pack
  rw [Nat.testBit_eq_decide_div_mod_eq,Binary.bits_div]
  rcases (show ∀ z : Bit, z=0 ∨ z=1 by decide) (v j) with h|h <;> rw [h] <;> decide

theorem pack_bound {n : ℕ} (v : Vec n) : pack v<2^n := (Binary.bits n).bd _

theorem word_sum (R : Tape ℕ) (n : ℕ) : word R n = ∑ j : Fin n, R.look j 0*2^j.val := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,ih,Fin.sum_univ_castSucc]; simp [mul_comm]

/-- Packed parity equals the binary dot product in the verifier's layout. -/
theorem parity_pack {n : ℕ} (u v : Vec n) :
    parity (pack u) (pack v) = (∑ j, u j*v j).val := by
  have h := LinearPhysicalChartCorrectness.parity_eq_dot n (pack u) (pack v) (pack_bound u)
  simp only [bits_pack] at h
  have h2 : parity (pack u) (pack v) < 2 := Nat.mod_lt _ (by decide)
  rw [←h,ZMod.val_natCast,Nat.mod_eq_of_lt h2]

/-- A lookup in the generated half-table is the packed matrix-vector product. -/
theorem image_pack {n : ℕ} (M : Mat n) (v : Vec n) : image (masks M) (pack v) = pack (M.mulVec v) := by
  rw [image,word_sum]
  conv_rhs => rw [pack,Binary.bits_loc]
  apply sum_congr rfl
  intro j _
  have hr : (masks M).look j.val 0=pack (M j) := Tape.look_of_lt _ _ j.isLt
  simp only [rowBits,Tape.look_tab,show j.val<(masks M).len from j.isLt,ite_true,hr,parity_pack]
  rfl

def coefficients {n : ℕ} (F : Vec n →ₗ[Bit] Vec n) : Mat n := fun i j => F (unit j) i

theorem matrix_action {n : ℕ} (F : Vec n →ₗ[Bit] Vec n) (v : Vec n) :
    (coefficients F).mulVec v = F v := by
  have e : ∑ j, v j • unit j = v := by
    funext i
    simp [Finset.sum_apply,unit,Pi.smul_apply,smul_eq_mul,mul_ite]
  ext i
  change (∑ j, F (unit j) i * v j) = F v i
  conv_rhs => rw [←e,map_sum]
  simp [Finset.sum_apply,mul_comm]

abbrev Gauge := MiddleGaugeTableRAM.Gauge
abbrev Prep := p (p w Gauge) (a w)
abbrev At := p Prep w
abbrev Index := p At w
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

theorem tabulate {s t : Ty} (d : Prog false s w) (f : Prog false (p s w) t)
    (x : s.T) (n a b cap : ℕ) (out : ℕ → t.T) (hc : n≤cap)
    (hd : (run d x).OK n a cap) (hf : ∀ i<n, (run f (x,i)).OK (out i) b cap) :
    (run (.tab d f) x).OK (Tape.tab n out) (a+(b+4)*n+4) cap := by
  have h := (hd.pass (f:=fun l => Bill.tab l t.blank fun i => run f (x,i))
    (Bill.tab_ok (fun _ => b) n cap t.blank hc hf)).pay (t:=1) (Nat.zero_le cap)
  exact h.mono (by simp; ring_nf; omega) le_rfl

def prep : Prog false Index Prep := fst (.atom .fst)
def stride : Prog false Index w := fst (fst prep)
def scalar : Prog false Index w :=
  let mask := get (snd prep) (.atom .snd)
  let input := snd (.atom .fst)
  snd (get (snd (fst prep)) (op .add mask (op .mul stride input)))
def dimension : Prog false At w := len (snd (.atom .fst))
def columnBits : Prog false At (a w) := .tab dimension scalar
def column : Prog false At w := snd ((dimension.fork columnBits).comp LinearChartDescriptorRAM.encode)

/-- Expand a short row-mask description using the shared parity table. -/
def expand : Prog false Prep (a w) := .tab (fst (.atom .fst)) column

def Fits (R : Tape ℕ) := ∀ i<R.len, R.look i 0 < 2^R.len
theorem masks_fit {n : ℕ} (M : Mat n) : Fits (masks M) := by
  intro i hi
  rw [Tape.look_of_lt _ _ hi]
  exact pack_bound _

theorem expand_ok (R : Tape ℕ) (hR : Fits R) (cap : ℕ) (hc : MiddleGaugeTableRAM.volume R.len+5≤cap) :
    (run expand ((2^R.len,MiddleGaugeTableRAM.digits R.len),R)).OK (bank R) (180*(R.len+1)*(2^R.len+1)) cap := by
  let n := R.len
  let B := 2^n
  let G := MiddleGaugeTableRAM.digits n
  let x : Prep.T := ((B,G),R)
  have hB : 0<B := Nat.two_pow_pos _
  have hn : n<B := Nat.lt_two_pow_self
  change B*B+5≤cap at hc
  have hB2 : B≤B*B := Nat.le_mul_of_pos_right _ hB
  have hl : (run (fst (.atom .fst) : Prog false Prep w) x).OK B 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  apply (tabulate _ column x B 3 (140*(n+1)) cap (image R) (by omega) hl ?_).mono
    (by change _+_*B+4≤180*(n+1)*(B+1); ring_nf; omega) le_rfl
  intro t ht
  have hd : (run dimension (x,t)).OK n 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dimension,len,snd,x,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
    change R.len≤cap; change R.len<B at hn; omega
  have hs (j : ℕ) (hj : j<n) : (run scalar ((x,t),j)).OK (parity (R.look j 0) t) 60 cap := by
    have hmask := hR j hj
    have hg := MiddleGaugeTableRAM.digit_at hmask ht
    have hmul := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hmul
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp [scalar,prep,stride,get,fst,snd,op,x,G,B,n,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,Ty.blank,hg]
    dsimp [B,n] at hmul hc
    omega
  have hb := tabulate dimension scalar (x,t) n 5 60 cap _ (by omega) hd hs
  have hbits : LinearChartDescriptorRAM.Binary (rowBits R t) := by
    intro j hj
    change j<n at hj
    rw [rowBits,Tape.look_tab,if_pos hj]
    exact Nat.mod_lt _ (by decide)
  have he := (LinearChartDescriptorRAM.encode_ok (rowBits R t) hbits n le_rfl).mono le_rfl (by change B+3≤cap; omega)
  have hcode := seq (pair hd hb) he
  exact (seq hcode (g:=.atom .snd) (Bill.one_ok (image R t) cap)).mono (by omega) le_rfl

end
end AdaptiveDFT.LinearAuxiliaryMatrixRAM


