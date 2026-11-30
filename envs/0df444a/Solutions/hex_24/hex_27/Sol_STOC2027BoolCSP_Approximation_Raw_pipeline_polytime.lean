-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.Raw.pipeline_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:58:35.329067+00:00
-- url     : https://prove2.me/submissions/8631f954-cb21-4861-89f9-159e214bb06e

import Theorems.hex_6f.hex_c9.Thm_STOC2027BoolCSP_Approximation_Raw_sdp_polytime
import Theorems.hex_ca.hex_ed.Thm_STOC2027BoolCSP_Approximation_Raw_factor_polytime
import Theorems.hex_a8.hex_10.Thm_STOC2027BoolCSP_Approximation_Raw_sampler_polytime
import Theorems.hex_5c.hex_fe.Thm_STOC2027BoolCSP_Approximation_Raw_parse_polytime
import Theorems.hex_04.hex_b5.Thm_STOC2027BoolCSP_Approximation_Raw_expand_polytime
import Theorems.hex_9a.hex_7b.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_correct
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open STOC2027BoolCSP.Approximation

namespace STOC2027BoolCSP.Approximation.Raw.Asm

open Encoding (encRat)

section wrappers
variable {α : Type} {input : α ↪ List Bool}

theorem tR_add {f g : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat)
    (hg : ComputableTidilyInPolyTime g input encRat) :
    ComputableTidilyInPolyTime (fun a => f a + g a) input encRat :=
  (ComputableInPolyTime.rat_add' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tR_mul {f g : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat)
    (hg : ComputableTidilyInPolyTime g input encRat) :
    ComputableTidilyInPolyTime (fun a => f a * g a) input encRat :=
  (ComputableInPolyTime.rat_mul' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tR_div {f g : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat)
    (hg : ComputableTidilyInPolyTime g input encRat) :
    ComputableTidilyInPolyTime (fun a => f a / g a) input encRat :=
  (ComputableInPolyTime.rat_div' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tR_min {f g : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat)
    (hg : ComputableTidilyInPolyTime g input encRat) :
    ComputableTidilyInPolyTime (fun a => min (f a) (g a)) input encRat :=
  (ComputableInPolyTime.rat_min' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tR_le {f g : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat)
    (hg : ComputableTidilyInPolyTime g input encRat) :
    ComputableTidilyInPolyTime (fun a => decide (f a ≤ g a)) input encBool :=
  (ComputableInPolyTime.rat_le' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tR_sum {f : α → List ℚ} (hf : ComputableTidilyInPolyTime f input (encList encRat)) :
    ComputableTidilyInPolyTime (fun a => (f a).sum) input encRat :=
  (ComputableInPolyTime.rat_sum' (.of_tidy hf)).tidy
theorem tR_natCast {f : α → ℕ} (hf : ComputableTidilyInPolyTime f input encNat) :
    ComputableTidilyInPolyTime (fun a => (f a : ℚ)) input encRat :=
  (ComputableInPolyTime.rat_natCast' (.of_tidy hf)).tidy
theorem tR_num {f : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat) :
    ComputableTidilyInPolyTime (fun a => (f a).num) input encIntBin :=
  (ComputableInPolyTime.rat_num' (.of_tidy hf)).tidy
theorem tR_den {f : α → ℚ} (hf : ComputableTidilyInPolyTime f input encRat) :
    ComputableTidilyInPolyTime (fun a => (f a).den) input encNat :=
  (ComputableInPolyTime.rat_den' (.of_tidy hf)).tidy
theorem tN_size {f : α → ℕ} (hf : ComputableTidilyInPolyTime f input encNat) :
    ComputableTidilyInPolyTime (fun a => Nat.size (f a)) input encUnary :=
  ComputableInPolyTime.binary_size.tidy.comp hf
theorem tN_minU {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encNat) :
    ComputableTidilyInPolyTime (fun a => min (f a) (g a)) input encUnary :=
  (ComputableInPolyTime.binary_min_unary' (.of_tidy hf) (.of_tidy hg)).tidy
theorem tU_add {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a + g a) input encUnary :=
  unary_add.comp (hf.prod hg)
theorem tU_mul {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a * g a) input encUnary :=
  unary_mul.comp (hf.prod hg)

end wrappers

/-! ## The glue functions -/

/-- Total weight of a raw instance. -/
def totW (r : RawInst) : ℚ := (r.2.map fun c => c.2).sum
/-- Divide all weights by `W`. -/
def normRaw (r : RawInst) (W : ℚ) : RawInst := (r.1, r.2.map fun c => (c.1, c.2 / W))
/-- Top-left `N × N` block. -/
def blockOf (G : RawMat) (N : ℕ) : RawMat := (G.take N).map fun row => row.take N
/-- Dot product. -/
def dot (row Z : List ℚ) : ℚ := ((row.zip Z).map fun p => p.1 * p.2).sum
/-- Block `j` of `b` tape bits (missing bits read `false`). -/
def blk (tape : List Bool) (b j : ℕ) : List Bool :=
  (List.range b).map fun i => tape.getD (j * b + i) false
/-- The precision `p`, computed from numerator and denominator. -/
def pb (ε : ℚ) : ℕ := Nat.size ((ε.den + ε.num.toNat - 1) / ε.num.toNat - 1)
/-- The output assignment from a score list. -/
def assignOf (S : List ℚ) (n : ℕ) : List Bool :=
  (List.range n).map fun i => signQ (S.getD (i + 1) 0) == signQ (S.getD 0 0)

/-- The child computations. -/
structure Kit where
  fp : List Bool → RawInst × ℚ
  fe : RawInst → RawInst
  fsdp : RawInst × ℚ → RawMat
  ffac : RawMat × ℚ → RawMat
  fsamp : List Bool → ℚ

structure KitPT (K : Kit) : Prop where
  fp : ComputableTidilyInPolyTime K.fp encBits (encPair encRawInst encRat)
  fe : ComputableTidilyInPolyTime K.fe encRawInst encRawInst
  fsdp : ComputableTidilyInPolyTime K.fsdp (encPair encRawInst encRat) encRawMat
  ffac : ComputableTidilyInPolyTime K.ffac (encPair encRawMat encRat) encRawMat
  fsamp : ComputableTidilyInPolyTime K.fsamp encBits encRat

variable (k : ℕ) (K : Kit)

def tpOf (x : List Bool) : List Bool := (dropFrame x).reverse
def qOf (x : List Bool) : RawInst × ℚ := K.fp (unframe x)
def nOf (x : List Bool) : ℕ := min (unframe x).length (qOf K x).1.1
def rcOf (x : List Bool) : RawInst := K.fe (qOf K x).1
def WOf (x : List Bool) : ℚ := totW (rcOf K x)
def nuX (x : List Bool) : ℚ := min (qOf K x).2 1 / 2 ^ (k + 1)
def GOf (x : List Bool) : RawMat := K.fsdp (normRaw (rcOf K x) (WOf K x), nuX k K x)
def NOf (x : List Bool) : ℕ := (rcOf K x).1 + 1
def mOf (x : List Bool) : ℕ := min (GOf k K x).length (NOf K x)
def muX (x : List Bool) : ℚ := muOf (nuX k K x) (NOf K x)
def AOf (x : List Bool) : RawMat := K.ffac (blockOf (GOf k K x) (mOf k K x), muX k K x)
def bOf (x : List Bool) : ℕ := 8 * (Nat.size (NOf K x) + pb (qOf K x).2 + k + 8)
def ZOf (x : List Bool) : List ℚ :=
  (List.range (AOf k K x).length).map fun j => K.fsamp (blk (tpOf x) (bOf k K x) j)
def SOf (x : List Bool) : List ℚ := (AOf k K x).map fun row => dot row (ZOf k K x)
def Fm (x : List Bool) : List Bool :=
  if WOf K x = 0 then List.replicate (nOf K x) false else assignOf (SOf k K x) (nOf K x)

theorem encRawInst_eq : encRawInst =
    encPair encUnary (encList (encPair (encPair (encList encNat) encBits) encRat)) := rfl
theorem encRawMat_eq : encRawMat = encList (encList encRat) := rfl

section pt
variable {K} (hK : KitPT K)
include hK

omit hK in
theorem tpOf_pt : ComputableTidilyInPolyTime tpOf encBits encBits :=
  bitsReverse.comp dropFrame

theorem qOf_pt : ComputableTidilyInPolyTime (qOf K) encBits (encPair encRawInst encRat) :=
  hK.fp.comp unframe

theorem rcOf_pt : ComputableTidilyInPolyTime (rcOf K) encBits encRawInst :=
  hK.fe.comp ((fst _ _).comp (qOf_pt hK))

theorem nOf_pt : ComputableTidilyInPolyTime (nOf K) encBits encUnary := by
  have h1 : ComputableTidilyInPolyTime (fun x : List Bool => (qOf K x).1.1) encBits encUnary := by
    have := (fst _ _).comp (qOf_pt hK)
    rw [encRawInst_eq] at this
    exact (fst _ _).comp this
  exact unary_min.comp ((length_bits_comp unframe).prod h1)

theorem rc1_pt : ComputableTidilyInPolyTime (fun x => (rcOf K x).1) encBits encUnary := by
  have := rcOf_pt hK
  rw [encRawInst_eq] at this
  exact (fst _ _).comp this

theorem rc2_pt : ComputableTidilyInPolyTime (fun x => (rcOf K x).2) encBits
    (encList (encPair (encPair (encList encNat) encBits) encRat)) := by
  have := rcOf_pt hK
  rw [encRawInst_eq] at this
  exact (snd _ _).comp this

theorem WOf_pt : ComputableTidilyInPolyTime (WOf K) encBits encRat := by
  unfold WOf totW
  exact tR_sum ((map (snd _ _)).comp (rc2_pt hK))

theorem nuX_pt : ComputableTidilyInPolyTime (nuX k K) encBits encRat := by
  unfold nuX
  exact tR_div (tR_min ((snd _ _).comp (qOf_pt hK)) (const 1)) (const _)

theorem norm_pt : ComputableTidilyInPolyTime (fun x => normRaw (rcOf K x) (WOf K x))
    encBits encRawInst := by
  unfold normRaw
  rw [encRawInst_eq]
  refine (rc1_pt hK).prod ?_
  refine mapWithInput (f := fun x (c : (List ℕ × List Bool) × ℚ) => (c.1, c.2 / WOf K x))
    (rc2_pt hK) ?_
  exact ((fst _ _).comp (snd _ _)).prod
    (tR_div ((snd _ _).comp (snd _ _)) ((WOf_pt hK).comp (fst _ _)))

theorem GOf_pt : ComputableTidilyInPolyTime (GOf k K) encBits encRawMat :=
  hK.fsdp.comp ((norm_pt hK).prod (nuX_pt k hK))

theorem NOf_pt : ComputableTidilyInPolyTime (NOf K) encBits encNat :=
  computableTidilyInPolyTime_succ.comp (unary_to_binary.comp (rc1_pt hK))

theorem mOf_pt : ComputableTidilyInPolyTime (mOf k K) encBits encUnary := by
  have := GOf_pt k hK
  rw [encRawMat_eq] at this
  exact tN_minU ((length_list _).comp this) (NOf_pt hK)

theorem muX_pt : ComputableTidilyInPolyTime (muX k K) encBits encRat := by
  have hN := tR_natCast (NOf_pt hK)
  have hν := nuX_pt k hK
  have h : ComputableTidilyInPolyTime
      (fun x => nuX k K x * nuX k K x / (32 * ((NOf K x : ℚ) * (NOf K x : ℚ) * (NOf K x : ℚ))))
      encBits encRat :=
    tR_div (tR_mul hν hν) (tR_mul (const _) (tR_mul (tR_mul hN hN) hN))
  have heq : muX k K = fun x =>
      nuX k K x * nuX k K x / (32 * ((NOf K x : ℚ) * (NOf K x : ℚ) * (NOf K x : ℚ))) := by
    funext x; simp only [muX, muOf]; ring
  rw [heq]; exact h

theorem AOf_pt : ComputableTidilyInPolyTime (AOf k K) encBits encRawMat := by
  refine hK.ffac.comp (ComputableTidilyInPolyTime.prod ?_ (muX_pt k hK))
  have hG := GOf_pt k hK
  rw [encRawMat_eq] at hG ⊢
  unfold blockOf
  refine mapWithInput (f := fun x (row : List ℚ) => row.take (mOf k K x))
    (listTakeWithInput hG (mOf_pt k hK)) ?_
  exact listTakeWithInput (snd _ _) ((mOf_pt k hK).comp (fst _ _))

omit hK in
theorem pb_pt : ComputableTidilyInPolyTime pb encRat encUnary := by
  unfold pb
  have hd := tR_den (id' (encIn := encRat))
  have ha := intBin_toNat.comp (tR_num (id' (encIn := encRat)))
  exact tN_size (binary_sub' (binary_div' (binary_sub' (binary_add' hd ha) (const 1)) ha) (const 1))

theorem bOf_pt : ComputableTidilyInPolyTime (bOf k K) encBits encUnary := by
  unfold bOf
  exact tU_mul (const 8) (tU_add (tU_add (tU_add (tN_size (NOf_pt hK))
    (pb_pt.comp ((snd _ _).comp (qOf_pt hK)))) (const k)) (const 8))

omit hK in
theorem blk_pt {γ : Type} {encIn : γ ↪ List Bool} {t : γ → List Bool} {b j : γ → ℕ}
    (ht : ComputableTidilyInPolyTime t encIn encBits) (hb : ComputableTidilyInPolyTime b encIn encUnary)
    (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => blk (t a) (b a) (j a)) encIn encBits := by
  unfold blk
  refine listToBits.comp ?_
  refine mapWithInput (f := fun a (i : ℕ) => (t a).getD (j a * b a + i) false) (range.comp hb) ?_
  exact bitsGetDWithInput (ht.comp (fst _ _))
    (tU_add (tU_mul (hj.comp (fst _ _)) (hb.comp (fst _ _))) (snd _ _)) false

theorem ZOf_pt : ComputableTidilyInPolyTime (ZOf k K) encBits (encList encRat) := by
  unfold ZOf
  have hA := AOf_pt k hK
  rw [encRawMat_eq] at hA
  refine mapWithInput (f := fun x (j : ℕ) => K.fsamp (blk (tpOf x) (bOf k K x) j))
    (range.comp ((length_list _).comp hA)) ?_
  exact hK.fsamp.comp (blk_pt (tpOf_pt.comp (fst _ _)) ((bOf_pt k hK).comp (fst _ _)) (snd _ _))

omit hK in
theorem dot_pt : ComputableTidilyInPolyTime (fun p : List ℚ × List ℚ => dot p.1 p.2)
    (encPair (encList encRat) (encList encRat)) encRat := by
  unfold dot
  exact tR_sum ((map (tR_mul (fst _ _) (snd _ _))).comp (zip encRat encRat))

theorem SOf_pt : ComputableTidilyInPolyTime (SOf k K) encBits (encList encRat) := by
  have hA := AOf_pt k hK
  rw [encRawMat_eq] at hA
  have hZ := ZOf_pt k hK
  have hb : ComputableTidilyInPolyTime (fun p : List Bool × List ℚ => (p.2, ZOf k K p.1))
      (encPair encBits (encList encRat)) (encPair (encList encRat) (encList encRat)) :=
    (snd _ _).prod (hZ.comp (fst _ _))
  have hd : ComputableTidilyInPolyTime (fun p : List Bool × List ℚ => dot p.2 (ZOf k K p.1))
      (encPair encBits (encList encRat)) encRat := by
    have h := dot_pt.comp hb
    exact h
  exact mapWithInput (f := fun x (row : List ℚ) => dot row (ZOf k K x)) hA hd

omit hK in
theorem assignOf_pt {γ : Type} {encIn : γ ↪ List Bool} {S : γ → List ℚ} {n : γ → ℕ}
    (hS : ComputableTidilyInPolyTime S encIn (encList encRat))
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => assignOf (S a) (n a)) encIn (encList encBool) := by
  unfold assignOf signQ
  refine mapWithInput (f := fun a (i : ℕ) =>
    decide (0 ≤ (S a).getD (i + 1) 0) == decide (0 ≤ (S a).getD 0 0)) (range.comp hn) ?_
  refine beq (tR_le (const 0) ((listGetD 0).comp ((hS.comp (fst _ _)).prod
    (tU_add (snd _ _) (const 1))))) (tR_le (const 0) ((listGetD 0).comp ((hS.comp (fst _ _)).prod
    (const 0))))

theorem Fm_pt : ComputableTidilyInPolyTime (Fm k K) encBits encBits := by
  unfold Fm
  refine listToBits.comp ?_
  exact ite_decide (decide_eq' (WOf_pt hK) (const 0)) (replicate (nOf_pt hK) (const false))
    (assignOf_pt (SOf_pt k hK) (nOf_pt hK))

end pt

end STOC2027BoolCSP.Approximation.Raw.Asm

namespace STOC2027BoolCSP.Approximation.Raw.Asm
open Encoding (encRat)

/-! ## The random-bit budget -/

def c0 (k : ℕ) : ℕ := 8 * (1 + k * 2 ^ k) * ((1 + k * 2 ^ k) + k + 9)

def Bf (k : ℕ) (fp : List Bool → RawInst × ℚ) (w : List Bool) : ℕ :=
  c0 k * (1 + w.length + pb (fp w).2) ^ 2

theorem Bf_pt (k : ℕ) {fp : List Bool → RawInst × ℚ}
    (hfp : ComputableTidilyInPolyTime fp encBits (encPair encRawInst encRat)) :
    ComputableInPolyTime (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode (Bf k fp w) ++ w)
      (Function.Embedding.refl _) (Function.Embedding.refl _) := by
  have hB : ComputableTidilyInPolyTime (Bf k fp) encBits encNat := by
    unfold Bf
    exact binary_mul' (const _) (binary_pow' (binary_add' (binary_add' (const 1)
      (unary_to_binary.comp length_bits))
      (unary_to_binary.comp (pb_pt.comp ((snd _ _).comp hfp)))) (const 2))
  have hF : ComputableTidilyInPolyTime (fun w => frame ((Bf k fp w).bits.reverse)) encBits encBits :=
    (bitsFrame encBits).comp (bitsReverse.comp (natBits.comp hB))
  have h := bitsAppend hF id'
  exact ComputableInPolyTime.of_tidy h

theorem randPoly_eval (k x : ℕ) : (randPoly k).eval x = c0 k * x ^ 2 := by
  simp [randPoly, c0]

theorem clog_two_eq_size (m : ℕ) : Nat.clog 2 m = Nat.size (m - 1) := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (m - 1); omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) m
    have : 1 ≤ 2 ^ Nat.clog 2 m := Nat.one_le_two_pow
    omega

theorem ceil_div_eq (d a : ℕ) (ha : 0 < a) : ⌈(d : ℚ) / a⌉₊ = (d + a - 1) / a := by
  have key : ∀ c : ℕ, ⌈(d : ℚ) / a⌉₊ ≤ c ↔ (d + a - 1) / a ≤ c := by
    intro c
    rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast ha), Nat.div_le_iff_le_mul_add_pred ha]
    rw [show (c : ℚ) * a = ((c * a : ℕ) : ℚ) by push_cast; ring, Nat.cast_le]
    rw [Nat.mul_comm a c]
    constructor <;> intro h <;> omega
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

theorem precBits_eq (ε : ℚ) (hε : 0 < ε) : precBits ε = pb ε := by
  unfold precBits pb
  have ha : 0 < ε.num := Rat.num_pos.mpr hε
  have ha' : ((ε.num.toNat : ℕ) : ℤ) = ε.num := Int.toNat_of_nonneg ha.le
  have hapos : 0 < ε.num.toNat := by omega
  have hinv : 1 / ε = (ε.den : ℚ) / (ε.num.toNat : ℕ) := by
    have h1 : ((ε.num.toNat : ℕ) : ℚ) = (ε.num : ℚ) := by exact_mod_cast ha'
    rw [h1, one_div]
    nth_rewrite 1 [← Rat.num_div_den ε]
    rw [inv_div]
  have hc : ⌈1 / ε⌉₊ = (ε.den + ε.num.toNat - 1) / ε.num.toNat := by
    rw [hinv]; exact ceil_div_eq _ _ hapos
  rw [← hc, ← clog_two_eq_size]
  rcases le_or_gt 1 (1 / ε) with h | h
  · rw [Int.clog_of_one_le_right _ h]; simp
  · have h1 : ⌈1 / ε⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h.le)
    have h2 : Nat.clog 2 ⌈1 / ε⌉₊ = 0 := Nat.clog_of_right_le_one h1 _
    rw [h2, Int.clog_of_right_le_one _ h.le]
    simp

end STOC2027BoolCSP.Approximation.Raw.Asm

namespace STOC2027BoolCSP.Approximation.Raw.Asm

/-! ## Correctness of the glue -/

theorem bridgeInput_eq (w tape : List Bool) :
    HypergraphUnreliability.FPRAS.bridgeInput w tape = frame w ++ tape.reverse := by
  simp [HypergraphUnreliability.FPRAS.bridgeInput, HypergraphUnreliability.FPRAS.doubledCode, frame]

theorem n_le_requestCode (I : Instance) (ε : ℚ) : I.n ≤ (requestCode I ε).length := by
  simp [requestCode, instanceCode, unaryCode]

theorem rawAux_w (n k : ℕ) : ∀ (cs : List (Constraint n)) (t : ℕ) (r : RawClause),
    r ∈ rawAux n k t cs → ∃ c ∈ cs, r.w = c.weight
  | [], _, r, h => by simp [rawAux] at h
  | c :: cs, t, r, h => by
    simp only [rawAux, List.mem_append] at h
    rcases h with h | h
    · refine ⟨c, List.mem_cons_self .., ?_⟩
      unfold constraintRaw at h
      dsimp only at h
      split_ifs at h
      · simp only [List.mem_flatMap, List.mem_range] at h
        obtain ⟨v, _, hv⟩ := h
        split_ifs at hv
        · simp only [List.mem_map] at hv
          obtain ⟨f, _, rfl⟩ := hv
          rfl
        · simp at hv
      · simp at h
    · obtain ⟨c', hc', hw⟩ := rawAux_w n k cs (t + 1) r h
      exact ⟨c', List.mem_cons_of_mem _ hc', hw⟩

theorem expandInst_w_nonneg (k : ℕ) (I : Instance) (hI : I.IsMaxkCSP k) (c : Fin (expandInst k I).M) :
    0 ≤ (expandInst k I).w c := by
  show 0 ≤ ((expandList k I).get c).2
  have hm : (expandList k I).get c ∈ expandList k I := List.get_mem _ _
  generalize (expandList k I).get c = p at hm ⊢
  unfold expandList at hm
  obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp hm
  obtain ⟨c', hc', hw⟩ := rawAux_w _ k _ _ r hr
  unfold RawClause.toConj at hsome
  split_ifs at hsome
  rw [← Option.some_inj.mp hsome]
  simp only
  rw [hw]; exact (hI c' hc').2

theorem totW_rawConj {k : ℕ} (C : ConjInstance k) : totW (rawConj C) = C.totalWeight := by
  simp [totW, rawConj, ConjInstance.totalWeight, List.sum_ofFn, Function.comp_def]

theorem normRaw_rawConj {k : ℕ} (C : ConjInstance k) :
    normRaw (rawConj C) C.totalWeight = rawConj C.normalize := by
  simp [normRaw, rawConj, ConjInstance.normalize, List.map_ofFn, Function.comp_def]

theorem normalize_normalized {k : ℕ} (C : ConjInstance k) (hw : ∀ c, 0 ≤ C.w c)
    (h0 : C.totalWeight ≠ 0) : C.normalize.Normalized := by
  refine ⟨fun c => ?_, ?_⟩
  · have : 0 ≤ C.totalWeight := Finset.sum_nonneg fun c _ => hw c
    exact div_nonneg (hw c) this
  · show ∑ c, C.w c / C.totalWeight = 1
    rw [← Finset.sum_div]; exact div_self h0

theorem rawGram_length {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) ℚ) :
    (rawGram G).length = n + 1 + M := by
  simp [rawGram, idxList]

theorem blockOf_rawGram {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) ℚ) :
    blockOf (rawGram G) (n + 1) = rawMat (sharedBlock G) := by
  have hl : ((List.finRange (n + 1)).map (Sum.inl : Fin (n + 1) → Idx n M)).length = n + 1 := by simp
  simp only [blockOf, rawGram, idxList, List.map_append]
  rw [List.take_left' (by simp)]
  simp only [List.map_map, rawMat, List.ofFn_eq_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [List.take_left' (by simp)]
  simp [sharedBlock, Function.comp_def]

theorem sharedBlock_psd {k : ℕ} (C : ConjInstance k) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ)
    (hG : C.Feasible (ratToReal G)) :
    (ratToReal (sharedBlock G)).PosSemidef ∧ ∀ i, sharedBlock G i i = 1 := by
  refine ⟨?_, fun i => ?_⟩
  · have := hG.2.submatrix (Sum.inl : Fin (C.n + 1) → Idx C.n C.M)
    convert this using 1
    ext i j; rfl
  · have h := hG.1.2.1 i
    simp only [ratToReal, Matrix.map_apply] at h
    exact_mod_cast h

theorem dot_ofFn {N : ℕ} (f g : Fin N → ℚ) : dot (List.ofFn f) (List.ofFn g) = ∑ j, f j * g j := by
  have hz : (List.ofFn f).zip (List.ofFn g) = List.ofFn fun j => (f j, g j) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [dot, hz, List.map_ofFn, List.sum_ofFn]
  rfl

theorem blk_eq (tape : List Bool) (b j : ℕ) : blk tape b j = List.ofFn (tapeBlock tape b j) := by
  apply List.ext_getElem (by simp [blk])
  intro i h1 h2
  simp [blk, tapeBlock]

theorem range_map_eq_ofFn {β : Type} (N : ℕ) (f : ℕ → β) :
    (List.range N).map f = List.ofFn fun j : Fin N => f j := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

end STOC2027BoolCSP.Approximation.Raw.Asm

namespace STOC2027BoolCSP.Approximation.Raw.Asm

structure KitSpec (k : ℕ) (K : Kit) : Prop where
  fp : ∀ (I : Instance) (ε : ℚ), K.fp (requestCode I ε) = (rawInst I, ε)
  fe : ∀ I : Instance, I.IsMaxkCSP k → K.fe (rawInst I) = rawConj (expandInst k I)
  fsdp : ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
    K.fsdp (rawConj C, τ) = rawGram (SDPSolver.sdpSolve C τ)
  ffac : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ), (ratToReal B).PosSemidef → (∀ i, B i i = 1) →
    ∀ μ : ℚ, 0 < μ → μ ≤ 1 → K.ffac (rawMat B, μ) = rawMat (scoreFactor k N B μ)
  fsamp : ∀ (b : ℕ), 2 ≤ b → ∀ s : Fin b → Bool, K.fsamp (List.ofFn s) = Sampler.sampleOut b s

theorem nuOf_pos (k : ℕ) (ε : ℚ) (hε : 0 < ε) : 0 < nuOf k ε ∧ nuOf k ε ≤ 1 := by
  unfold nuOf
  have h1 : 0 < min ε 1 := lt_min hε one_pos
  have h2 : min ε 1 ≤ 1 := min_le_right _ _
  have h3 : (1 : ℚ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

theorem muOf_pos (ν : ℚ) (N : ℕ) (h0 : 0 < ν) (h1 : ν ≤ 1) (hN : 1 ≤ N) :
    0 < muOf ν N ∧ muOf ν N ≤ 1 := by
  unfold muOf
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have h3 : (1 : ℚ) ≤ (N : ℚ) ^ 3 := one_le_pow₀ hN'
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

theorem Fm_correct (k : ℕ) (hk : 5 ≤ k) (K : Kit) (hS : KitSpec k K) (I : Instance) (ε : ℚ)
    (hI : I.IsMaxkCSP k) (hε : 0 < ε) (tape : List Bool) :
    Fm k K (frame (requestCode I ε) ++ tape.reverse) =
      pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k) Sampler.sampleOut I ε tape := by
  set x := frame (requestCode I ε) ++ tape.reverse with hx
  have hw : unframe x = requestCode I ε := unframe_frame_append _ _
  have htp : tpOf x = tape := by simp [tpOf, hx, dropFrame_frame_append]
  have hq : qOf K x = (rawInst I, ε) := by rw [qOf, hw, hS.fp]
  have hn : nOf K x = I.n := by
    rw [nOf, hw, hq]; exact min_eq_right (by simpa [rawInst] using n_le_requestCode I ε)
  have hrc : rcOf K x = rawConj (expandInst k I) := by rw [rcOf, hq]; exact hS.fe I hI
  have hW : WOf K x = (expandInst k I).totalWeight := by rw [WOf, hrc, totW_rawConj]
  unfold Fm pipelineOut
  simp only [hW]
  split_ifs with h0
  · rw [hn]
  · set C := (expandInst k I).normalize with hC
    have hCn : C.Normalized := normalize_normalized _ (expandInst_w_nonneg k I hI) h0
    obtain ⟨hν0, hν1⟩ := nuOf_pos k ε hε
    have hνx : nuX k K x = nuOf k ε := by rw [nuX, hq]; rfl
    have hG : GOf k K x = rawGram (SDPSolver.sdpSolve C (nuOf k ε)) := by
      rw [GOf, hrc, hW, normRaw_rawConj, hνx]; exact hS.fsdp C hCn _ hν0 hν1
    have hN : NOf K x = C.n + 1 := by rw [NOf, hrc]; rfl
    have hm : mOf k K x = C.n + 1 := by rw [mOf, hG, hN, rawGram_length]; omega
    have hμx : muX k K x = muOf (nuOf k ε) (C.n + 1) := by rw [muX, hνx, hN]
    obtain ⟨hμ0, hμ1⟩ := muOf_pos (nuOf k ε) (C.n + 1) hν0 hν1 (by omega)
    obtain ⟨hpsd, hdiag⟩ := sharedBlock_psd C _ (eq_32_solver_correct k hk C hCn _ hν0 hν1).1
    have hA : AOf k K x = rawMat (scoreFactor k (C.n + 1)
        (sharedBlock (SDPSolver.sdpSolve C (nuOf k ε))) (muOf (nuOf k ε) (C.n + 1))) := by
      rw [AOf, hG, hm, blockOf_rawGram, hμx]; exact hS.ffac _ _ hpsd hdiag _ hμ0 hμ1
    have hb : bOf k K x = sampleBits k (C.n + 1) (precBits ε) := by
      rw [bOf, hN, hq, precBits_eq ε hε]; rfl
    have hb2 : 2 ≤ sampleBits k (C.n + 1) (precBits ε) := by unfold sampleBits; omega
    have hZ : ZOf k K x = List.ofFn (fun j : Fin (C.n + 1) => Sampler.sampleOut
        (sampleBits k (C.n + 1) (precBits ε))
        (tapeBlock tape (sampleBits k (C.n + 1) (precBits ε)) j)) := by
      rw [ZOf, hA, htp, hb]
      simp only [rawMat, List.length_ofFn]
      rw [range_map_eq_ofFn]
      congr 1; funext j
      rw [blk_eq, hS.fsamp _ hb2]
    have hSx : SOf k K x = List.ofFn (Matrix.mulVec (scoreFactor k (C.n + 1)
        (sharedBlock (SDPSolver.sdpSolve C (nuOf k ε))) (muOf (nuOf k ε) (C.n + 1)))
        (fun j : Fin (C.n + 1) => Sampler.sampleOut
        (sampleBits k (C.n + 1) (precBits ε))
        (tapeBlock tape (sampleBits k (C.n + 1) (precBits ε)) j))) := by
      rw [SOf, hZ, hA, rawMat, List.map_ofFn]
      congr 1; funext i
      simp only [Function.comp_apply]
      rw [dot_ofFn]; rfl
    rw [hSx, hn]
    have hIn : I.n ≤ C.n := le_expandInst_n k I
    apply List.ext_getElem (by simp [assignOf])
    intro i h1 h2
    simp only [List.length_ofFn] at h2
    have hi1 : i + 1 < C.n + 1 := by omega
    simp only [assignOf, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, scoreAssign]
    simp [hi1, Fin.succ]
    rfl

end STOC2027BoolCSP.Approximation.Raw.Asm

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw Turing.MultiTapeTM in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (B : List Bool → ℕ) (F : List Bool → List Bool),
      ComputableInPolyTime (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode (B w) ++ w)
        (Function.Embedding.refl _) (Function.Embedding.refl _) ∧
      ComputableInPolyTime F (Function.Embedding.refl _) (Function.Embedding.refl _) ∧
      ∀ (I : Instance) (ε : ℚ), I.IsMaxkCSP k → 0 < ε →
        B (requestCode I ε) = (randPoly k).eval (1 + (requestCode I ε).length + precBits ε) ∧
        ∀ tape : List Bool, tape.length = B (requestCode I ε) →
          F (HypergraphUnreliability.FPRAS.bridgeInput (requestCode I ε) tape) =
            pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
              Sampler.sampleOut I ε tape := by
  obtain ⟨fp, hfp, sp⟩ := parse_polytime
  obtain ⟨fe, hfe, se⟩ := expand_polytime k hk
  obtain ⟨fs, hfs, ss⟩ := sdp_polytime k hk
  obtain ⟨ff, hff, sf⟩ := factor_polytime k hk
  obtain ⟨fz, hfz, sz⟩ := sampler_polytime
  let K : Asm.Kit := ⟨fp, fe, fs, ff, fz⟩
  have hK : Asm.KitPT K := ⟨hfp.tidy, hfe.tidy, hfs.tidy, hff.tidy, hfz.tidy⟩
  have hS : Asm.KitSpec k K := ⟨sp, se, ss, sf, sz⟩
  refine ⟨Asm.Bf k fp, Asm.Fm k K, Asm.Bf_pt k hfp.tidy,
    ComputableInPolyTime.of_tidy (Asm.Fm_pt k hK), ?_⟩
  intro I ε hI hε
  refine ⟨?_, fun tape _ => ?_⟩
  · rw [Asm.randPoly_eval, Asm.Bf, sp, Asm.precBits_eq ε hε]
  · rw [Asm.bridgeInput_eq]
    exact Asm.Fm_correct k hk K hS I ε hI hε tape
