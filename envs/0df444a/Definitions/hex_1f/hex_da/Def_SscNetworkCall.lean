-- Prove2me | Definitions.hex_1f.hex_da.Def_SscNetworkCall
-- name    : SscNetworkCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:14.843352+00:00
-- url     : https://prove2.me/theorems/1fda1ee4-8715-59c9-b2a9-ebbde44a6ddb
-- title:
--   Calling a network evaluator within a workflow
-- statement:
--   Bounds on encoded arguments allow a native contraction run to be composed with polynomial preparation and recovery.

import Definitions.hex_6d.hex_9d.Def_SscNativeTask
import Definitions.hex_b3.hex_24.Def_SscTapeFolds
import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork

namespace Ssc.NetworkCall

open D1 WordCode WordFunction Resources TapeTask

theorem fieldsBound {f : State→State} (A : Columns f) : ∃k,∀B (s : State),2≤B → Fits s B → Fits (f s) (B^k) := by
  choose d bound using fun i=>outputBound (A i)
  refine ⟨Finset.univ.sup d,?_⟩
  intro B s big fit i
  exact (bound i B s big fit).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i)))

theorem header (I : D1.Input) : I.s+I.prec≤(D1.encode I).length := by
  simp only [D1.encode,encodePortNetwork,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem space {B k : ℕ} (big : 2≤B) : B^k+2≤B^(k+2) ∧ B≤B^(k+2) := by
  have pos := Nat.pow_pos (show 0<B by omega) (n:=k)
  have quad : 4≤B^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left big _)
  have paid := Nat.mul_le_mul_left (B^k) quad
  refine ⟨by rw [pow_add]; omega,?_⟩
  simpa only [pow_one] using (Nat.pow_le_pow_right (n:=B) (by omega) (show 1≤k+2 by omega))

variable {f g : State→State} (A : Columns f) (Z : Columns g) (P : Program)

def program := sequence (transform A) (sequence P (transform Z))

theorem run (d : ℕ) (b : PredicateVertex.Predicate) (c C D : ℕ)
    (solve : ∀(I : D1.Input) (ctx : List Bool) (B : ℕ),Admissible C D I → I.ell=1 →
      2≤B → ctx.length≤B → I.s+(D1.encode I).length+2≤B → (NativeStack.bodyBits (D1.encode I)).length≤B →
      Executes P d B (2^⌈(c:ℝ)*cspExponent I.s⌉₊) (threeWords ctx (NativeStack.bodyBits (D1.encode I)) [])
        (threeWords ctx (PascalTape.digit I.prec (PredicateNetwork.count b I)) [])) :
    ∃e,∀(I : D1.Input) (s : State) (memo : List Bool) (B : ℕ),Admissible C D I → I.ell=1 → 2≤B → Fits s B →
      f s=threeWords memo (NativeStack.bodyBits (D1.encode I)) [] →
      Executes (program A Z P) e B (2^⌈(c:ℝ)*cspExponent I.s⌉₊) s
        (g (threeWords memo (PascalTape.digit I.prec (PredicateNetwork.count b I)) [])) := by
  obtain ⟨k,sz⟩ := fieldsBound A
  obtain ⟨a,enter⟩ := transformRun A
  obtain ⟨b',leave⟩ := transformRun Z
  obtain ⟨v,second⟩ := sequenceRun P (transform Z) d b'
  obtain ⟨e,both⟩ := sequenceRun (transform A) (sequence P (transform Z)) a v
  refine ⟨(k+2)*(e+2),?_⟩
  intro I x memo B ok ell big fit eq
  let H := B^(k+2)
  let w := D1.encode I
  let bytes := NativeStack.bodyBits w
  let out := PascalTape.digit I.prec (PredicateNetwork.count b I)
  let fee := 2^⌈(c:ℝ)*cspExponent I.s⌉₊
  have first := sz B x big fit
  rw [eq] at first
  have memoSize : memo.length≤B^k := first 0
  have raw : bytes.length≤B^k := first 1
  have len : bytes.length=2*w.length := VertexProof.stream_length w
  have headerSize := header I
  change I.s+I.prec≤w.length at headerSize
  obtain ⟨slack,wide⟩ := space (k:=k) big
  change B^k+2≤H at slack
  change B≤H at wide
  have high := big.trans wide
  have xf : Fits x H := fits_mono fit wide
  have cf : Fits (threeWords memo bytes []) H := RecursiveDriver.fit3 (by omega) (by omega) (Nat.zero_le _)
  have outputSize : out.length=I.prec := PascalTape.digitWidth ..
  have df : Fits (threeWords memo out []) H := RecursiveDriver.fit3 (by omega) (by omega) (Nat.zero_le _)
  have go := enter H x high xf
  rw [eq] at go
  have call := solve I memo H ok ell high (by omega) (by change I.s+w.length+2≤H;omega) (by change bytes.length≤H;omega)
  have tr := both high xf cf go (second high cf df call (leave H _ high df))
  apply rescale
  apply charge tr (by omega)
  have paid := Nat.mul_le_mul_right fee (Nat.pow_le_pow_left high 2)
  have positive : 0<fee := Nat.two_pow_pos _
  change 1+(fee+1)≤H^2*fee
  omega

end Ssc.NetworkCall


