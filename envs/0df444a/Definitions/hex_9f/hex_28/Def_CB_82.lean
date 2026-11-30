-- Prove2me | Definitions.hex_9f.hex_28.Def_CB_82
-- name    : CB_82
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:18.863949+00:00
-- url     : https://prove2.me/theorems/9f288993-1dc6-4dca-8f5b-5b420a45d10d
-- title:
--   Coordinating Boundaries library, part 82
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Poly3` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_81`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_60.hex_7e.Def_CB_81

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
local notation "CT" => ComputableTidilyInPolyTime
abbrev encCC : (ℕ × ℕ × ℕ × LInst × List Bool) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encUnary (encPair encL encBits)))
theorem wtC_poly : ComputableInPolyTime (fun x : ℕ × List ℕ => wtC x.1 x.2)
    (encPair encUnary (encList encNat)) (encList encNat) := by
  apply ComputableInPolyTime.of_tidy
  show CT (fun x : ℕ × List ℕ => List.replicate (max x.1 1) 1) _ _
  have hid := ComputableTidilyInPolyTime.id' (encIn := encPair encUnary (encList encNat))
  exact ComputableTidilyInPolyTime.replicate
    (ComputableTidilyInPolyTime.unary_max.comp ((fstT hid).prod (ComputableTidilyInPolyTime.const 1)))
    (ComputableTidilyInPolyTime.const 1)
theorem runSeqC_tidy : CT (fun y : ℕ × (ℕ × ℕ) × List Bool => runSeq (wtC y.1) y.2.1.1 y.2.1.2 [] y.2.2)
    (encPair encUnary (encPair (encPair encUnary encUnary) encBits)) (encList encNat) :=
  (runSeq_polytime' encUnary wtC wtC_poly (fun p => p + 1)
    (PolyBounded.of_forall_le 2 1 (fun p => by simp))
    (fun p hist => by simp [wtC])).tidy
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem solveRepT {L : γ → LInst} {K N : γ → ℕ} {col : γ → List ℕ} (hL : CT L enc encL)
    (hK : CT K enc encUnary) (hcol : CT col enc (encList encNat)) (hN : CT N enc encUnary) :
    CT (fun x => solveRep (L x) (K x) (col x) (N x)) enc encS := by
  have h := solveRep_tidy.comp (hL.prod (hK.prod (hcol.prod hN)))
  exact h
theorem betterT {L : γ → LInst} {a b : γ → LSched} (hL : CT L enc encL) (ha : CT a enc encS)
    (hb : CT b enc encS) : CT (fun x => better (L x) (a x) (b x)) enc encS := by
  have h := Alg.better_polytime'.tidy.comp (hL.prod (ha.prod hb))
  exact h
end
abbrev X := ℕ × ℕ × ℕ × LInst × List Bool
def Kf (x : X) : ℕ := kk x.2.1 x.2.2.1
def rf (x : X) : ℕ := reps x.1 (Kf x) x.2.2.1
def nf (x : X) : ℕ := x.2.2.2.1.2.length
def Tf (x : X) : ℕ := draws (rf x) (nf x) x.2.2.1
def bf (x : X) : ℕ := bits (Tf x) x.2.2.1
def Nf (x : X) : ℕ := masks (Kf x) x.2.2.1
def histf (x : X) : List ℕ := runSeq (wtC (Kf x)) (bf x) (Tf x) [] x.2.2.2.2
def colf (x : X) (ℓ : ℕ) : List ℕ := ((histf x).drop (ℓ * nf x)).take (nf x)
def stepf (x : X) (acc : LSched) (ℓ : ℕ) : LSched :=
  better x.2.2.2.1 acc (solveRep x.2.2.2.1 (Kf x) (colf x ℓ) (Nf x))
theorem ccAlg_eq' (x : X) : ccAlg x = clean x.2.2.2.1 ((List.range (rf x)).foldl (stepf x) []) := rfl
section
variable (hid : CT (fun x : X => x) encCC encCC)
include hid
theorem hfu_t : CT (fun x : X => x.2.2.1) encCC encUnary := fstT (sndT (sndT hid))
theorem hL_t : CT (fun x : X => x.2.2.2.1) encCC encL := fstT (sndT (sndT (sndT hid)))
theorem hfb_t : CT (fun x : X => x.2.2.1) encCC encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (hfu_t hid)
theorem hK_t : CT Kf encCC encUnary := by
  unfold Kf kk
  exact minUT (ComputableInPolyTime.binary_size.tidy.comp (hfb_t hid)) (fstT (sndT hid))
theorem hr_t : CT rf encCC encUnary := by
  unfold rf reps
  exact minUT (hfu_t hid) (ComputableTidilyInPolyTime.binary_mul'
      (ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 2) (fstT hid))
      (ComputableTidilyInPolyTime.binary_pow' (ComputableTidilyInPolyTime.const 3) (hK_t hid)))
theorem hn_t : CT nf encCC encUnary := by
  unfold nf
  exact (ComputableTidilyInPolyTime.length_list _).comp (sndT (hL_t hid))
theorem hT_t : CT Tf encCC encUnary := by
  unfold Tf draws
  exact minUT (hfu_t hid) (ComputableTidilyInPolyTime.binary_mul'
      (ComputableTidilyInPolyTime.unary_to_binary.comp (hr_t hid))
      (ComputableTidilyInPolyTime.unary_to_binary.comp (hn_t hid)))
theorem hb_t : CT bf encCC encUnary := by
  unfold bf bits
  exact minUT (hfu_t hid) (ComputableTidilyInPolyTime.binary_div' (hfb_t hid)
      (ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.unary_to_binary.comp (hT_t hid))
        (ComputableTidilyInPolyTime.const 1)))
theorem hN_t : CT Nf encCC encUnary := by
  have h2f : CT (fun x : X => 2 * x.2.2.1 + 1) encCC encUnary := by
    have h := ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.unary_add.comp ((hfu_t hid).prod (hfu_t hid))).prod
        (ComputableTidilyInPolyTime.const (encMid := encUnary) 1))
    have e : ∀ a : ℕ, a + a + 1 = 2 * a + 1 := fun a => by omega
    simpa only [Function.comp_def, e] using h
  unfold Nf masks
  exact minUT h2f (ComputableTidilyInPolyTime.binary_two_pow.comp (hK_t hid))
theorem hhist_t : CT histf encCC (encList encNat) := by
  have h := runSeqC_tidy.comp ((hK_t hid).prod (((hb_t hid).prod (hT_t hid)).prod
    (sndT (sndT (sndT (sndT hid))))))
  exact h
end
abbrev encP3 : ((X × LSched) × ℕ) ↪ List Bool := encPair (encPair encCC encS) encUnary
theorem stepf_tidy : CT (fun p : (X × LSched) × ℕ => stepf p.1.1 p.1.2 p.2) encP3 encS := by
  have hid := ComputableTidilyInPolyTime.id' (encIn := encCC)
  have hid2 := ComputableTidilyInPolyTime.id' (encIn := encP3)
  have hx : CT (fun p : (X × LSched) × ℕ => p.1.1) encP3 encCC := fstT (fstT hid2)
  have ha : CT (fun p : (X × LSched) × ℕ => p.1.2) encP3 encS := sndT (fstT hid2)
  have hl : CT (fun p : (X × LSched) × ℕ => p.2) encP3 encUnary := sndT hid2
  have hn := (hn_t hid).comp hx
  have hcount : CT (fun p : (X × LSched) × ℕ => p.2 * nf p.1.1) encP3 encUnary :=
    ComputableTidilyInPolyTime.unary_mul.comp (hl.prod hn)
  have hcol : CT (fun p : (X × LSched) × ℕ => colf p.1.1 p.2) encP3 (encList encNat) := by
    unfold colf
    exact ComputableTidilyInPolyTime.listTakeWithInput
      (ComputableTidilyInPolyTime.listDropWithInput ((hhist_t hid).comp hx) hcount) hn
  have hLx := (hL_t hid).comp hx
  have hsr := solveRepT hLx ((hK_t hid).comp hx) hcol ((hN_t hid).comp hx)
  unfold stepf
  exact betterT hLx ha hsr
theorem len_encL_le_CC (x : X) : (encL x.2.2.2.1).length ≤ (encCC x).length := by
  have a := enc_le_pair_right encNat (encPair encNat (encPair encUnary (encPair encL encBits))) x
  have b := enc_le_pair_right encNat (encPair encUnary (encPair encL encBits)) x.2
  have c := enc_le_pair_right encUnary (encPair encL encBits) x.2.2
  have d := enc_le_pair_left encL encBits x.2.2.2
  change _ ≤ (encPair encNat (encPair encNat (encPair encUnary (encPair encL encBits))) x).length
  omega
theorem ccAlg_poly : ComputableInPolyTime ccAlg encCC encS := by
  apply ComputableInPolyTime.of_tidy
  have hid := ComputableTidilyInPolyTime.id' (encIn := encCC)
  have hfold : CT (fun x : X => (List.range (rf x)).foldl (stepf x) []) encCC encS := by
    refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary)
      (list := fun x : X => List.range (rf x)) (init := fun _ => []) (step := stepf)
      (ComputableTidilyInPolyTime.const _) ⟨ComputableTidilyInPolyTime.range.comp (hr_t hid),
        stepf_tidy, inferInstance, inferInstance⟩
      (growth := fun x => sbound x.2.2.2.1) ⟨?_, ?_⟩
    · refine PolyBounded.of_forall_le 20 2 (fun x => ?_)
      have h2 := len_encL_le_CC x
      have : sbound x.2.2.2.1 ≤ 20 * ((encL x.2.2.2.1).length + 1) ^ 2 := by unfold sbound; nlinarith
      calc sbound x.2.2.2.1 ≤ 20 * ((encL x.2.2.2.1).length + 1) ^ 2 := this
        _ ≤ 20 * ((encCC x).length + 1) ^ 2 := by gcongr
    · intro x acc ℓ _
      have := feasB_size x.2.2.2.1 _ (Alg.Exact.feasB_better' x.2.2.2.1 acc
        (solveRep x.2.2.2.1 (Kf x) (colf x ℓ) (Nf x)))
      unfold stepf
      omega
  have h := clean_poly (hL_t hid) hfold
  exact (show ccAlg = fun x : X => clean x.2.2.2.1 ((List.range (rf x)).foldl (stepf x) []) from
    funext ccAlg_eq') ▸ h
end CoordBoundaries.Throughput.CC
end


