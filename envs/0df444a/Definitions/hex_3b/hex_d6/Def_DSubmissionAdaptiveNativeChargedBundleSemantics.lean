-- Prove2me | Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
-- name    : DSubmissionAdaptiveNativeChargedBundleSemantics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:39:02.237147+00:00
-- url     : https://prove2.me/theorems/3bd64c5b-fc5f-510e-a4c1-12b7360213f7
-- title:
--   D module Submission.AdaptiveNative.ChargedBundleSemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_26.hex_41.Def_DSubmissionAdaptiveNativeChargedFrameChartRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The charged executor as a sum of crossed signed-frame kernels

The common-source rows are summed before the recursive Walsh. This proof
distributes that actual child output over the input rows, then changes the
summation coordinates using the generated signed permutations. It applies
to arbitrary data and assigns zero to a missing rank.
-/

namespace AdaptiveDFT.ChargedBundleSemantics
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveAxisPassRAM (ChildPort)
open LinearBundleRAM (selected axes)
open BundleFiberSemantics (entry routed_kernel)
open RectangleCallbackLedgerRAM (AtWidth)
open ChargedRectangleQueriesRAM (Query inputImage queryImage)
open ChargedRectangleSourceRAM (Descriptor)
open FreeRectangleEndpointsRAM (signed)
open MiddleGradeInjectionRAM (Data)
noncomputable section

structure Chart (k : ℕ) where
  tape : Tape (ℕ×ℕ)
  length : tape.len=2^k
  bounded : AdaptiveSignedRoutingRAM.bounded tape
  injective : AdaptiveSignedRoutingRAM.injectiveAddress tape

def code {k : ℕ} (C : Chart k) (x : Bits k) := C.tape.look ((bits k).loc x) (0,0)

theorem inside {k : ℕ} (C : Chart k) (x : Bits k) : (code C x).1<2^k :=
  (C.bounded _ ((bits k).bd x |>.trans_eq C.length.symm)).1.trans_eq C.length

def wordAt {k : ℕ} (C : Chart k) (x : Bits k) : Bits k :=
  (bits k).index.symm ⟨(code C x).1,inside C x⟩

theorem wordAt_loc {k : ℕ} (C : Chart k) (x : Bits k) : (bits k).loc (wordAt C x)=(code C x).1 :=
  congrArg Fin.val ((bits k).index.apply_symm_apply ⟨(code C x).1,inside C x⟩)

theorem wordAt_injective {k : ℕ} (C : Chart k) : Function.Injective (wordAt C) := by
  intro x y h
  apply (bits k).inj
  apply C.injective _ ((bits k).bd x |>.trans_eq C.length.symm) _ ((bits k).bd y |>.trans_eq C.length.symm)
  rw [show (C.tape.look ((bits k).loc x) (0,0)).1=(bits k).loc (wordAt C x) from (wordAt_loc C x).symm,
    show (C.tape.look ((bits k).loc y) (0,0)).1=(bits k).loc (wordAt C y) from (wordAt_loc C y).symm,h]

def reindex {k : ℕ} (C : Chart k) : Equiv.Perm (Bits k) := Equiv.ofBijective _
  ⟨wordAt_injective C,Finite.injective_iff_surjective.mp (wordAt_injective C)⟩

theorem signed_eq (flip : ℕ) (z : ℂ) : signed flip z=signed flip 1*z := by
  unfold signed
  split <;> ring

/-- Kernel evaluated on the original source and destination words. The
addresses and signs are read from the actual signed charts. -/
def crossed {k : ℕ} (pick : ℕ → Bool) (S T : Chart k) (y x : Bits k) : ℂ :=
  signed (code T y).2 1 * entry pick (wordAt T y) (wordAt S x) * signed (code S x).2 1

def scalar (U : Data) (label rank ix : ℕ) : ℂ :=
  ((U.look label (Tape.empty _)).look (rank-1) (Tape.empty _)).look ix 0

/-- A charged query executes the Walsh of the shared source row once.
Its readout equals the sum of each source endpoint's crossed entries. -/
theorem readout {n : ℕ} (h : Handler ChildPort) (f : ℕ) (U : Data) (q : Query.T)
    (S : Fin n → Chart (f*q.1.1.len)) (T : Chart (f*q.1.1.len)) (labels : Fin n → ℕ)
    (r : ℕ) (hr : r<q.2.1.len) (y : Bits (f*q.1.1.len)) (price cap : ℕ)
    (hF : 0<q.1.1.len) (hu : 0<f*(axes q.1.1).card)
    (hp : AtWidth h (f*(axes q.1.1).card) price cap)
    (hs : q.2.2.len=n)
    (hterm : ∀ (l : Fin n) x,
      ChargedRectangleSourceRAM.term (q.2.2.look l.val Descriptor.blank) U (q.2.1.look r 0)
        (code (S l) x).1 = signed (code (S l) x).2 (scalar U (labels l) (q.2.1.look r 0) ((bits _).loc x))) :
    let z := q.2.1.look r 0
    let V := 2^(f*q.1.1.len)
    signed (code T y).2 (((queryImage h f V U q).look r (Tape.empty _)).look (code T y).1 0) =
      if z=0 then 0 else
        ∑ l : Fin n, ∑ x : Bits (f*q.1.1.len),
          crossed (selected q.1.1) (S l) T y x * scalar U (labels l) z ((bits _).loc x) := by
  let k := f*q.1.1.len
  let V := 2^k
  let z := q.2.1.look r 0
  let X := inputImage V U q
  let R := ChargedRectangleBundlesRAM.lane X r
  have hR : R=(z,if z=0 then Tape.tab V (fun _ => 0) else ChargedRectangleSourceRAM.sumRow V q.2.2 U z) := by
    simp only [R,X,inputImage,ChargedRectangleBundlesRAM.lane,ChargedRectangleSourceRAM.image,
      Tape.look_tab,if_pos hr,z]
  change signed (code T y).2 (((queryImage h f V U q).look r (Tape.empty _)).look (code T y).1 0) = _
  unfold queryImage
  rw [Tape.look_tab,if_pos hr,ChargedRectangleBundlesRAM.result]
  change signed (code T y).2 ((if R.1=0 then R.2 else ChargedRectangleBundlesRAM.routed h q.1.1 f R.2).look
    (code T y).1 0)=if z=0 then 0 else ∑ l : Fin n, ∑ x : Bits k,
      crossed (selected q.1.1) (S l) T y x * scalar U (labels l) z ((bits k).loc x)
  rw [hR]
  by_cases hz : z=0
  · simp [hz,Tape.look_tab,signed]
  · simp only [hz,ite_false]
    let Z := ChargedRectangleSourceRAM.sumRow V q.2.2 U z
    have hZ : Z.len=2^(f*q.1.1.len) := rfl
    rw [←wordAt_loc T y]
    change signed (code T y).2 ((ChargedRectangleBundlesRAM.routed h q.1.1 f Z).look
      ((bits k).loc (wordAt T y)) 0)=_
    rw [routed_kernel h q.1.1 f Z hF hZ price cap hu hp (wordAt T y),signed_eq]
    have hbound (x : Bits (f*q.1.1.len)) : (bits (f*q.1.1.len)).loc x<V := (bits k).bd x
    simp only [Z,ChargedRectangleSourceRAM.sumRow,Tape.look_tab,if_pos (hbound _),
      ChargedRectangleSourceRAM.scalarSum,hs]
    simp_rw [sum_range,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [←Equiv.sum_comp (reindex (S l))]
    apply sum_congr rfl
    intro x _
    change _ * (_ * ChargedRectangleSourceRAM.term (q.2.2.look l.val Descriptor.blank) U z
      ((bits k).loc (wordAt (S l) x))) = _
    rw [wordAt_loc,hterm,signed_eq (code (S l) x).2 (scalar U (labels l) z ((bits k).loc x))]
    rw [show reindex (S l) x=wordAt (S l) x from rfl]
    unfold crossed
    ring

end
end AdaptiveDFT.ChargedBundleSemantics


