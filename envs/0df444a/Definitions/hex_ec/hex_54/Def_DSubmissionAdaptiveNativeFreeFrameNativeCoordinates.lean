-- Prove2me | Definitions.hex_ec.hex_54.Def_DSubmissionAdaptiveNativeFreeFrameNativeCoordinates
-- name    : DSubmissionAdaptiveNativeFreeFrameNativeCoordinates
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:46:53.230398+00:00
-- url     : https://prove2.me/theorems/ec54be7f-7a95-5238-82cd-0032d8ad53bf
-- title:
--   D module Submission.AdaptiveNative.FreeFrameNativeCoordinates
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_07.hex_c8.Def_DSubmissionAdaptiveNativeFreeFramePhysicalKernel

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The actual short auxiliary charts on full native addresses

Both native frame heads synthesize to the label. Their remaining columns
are orthogonal to it. The short matrices therefore compute exactly the
adapted tail of the entire native word and the count bit passes unchanged. -/

namespace AdaptiveDFT.FreeFrameNativeCoordinates
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit gram ungram label unit primal dual)
open AdaptiveProductChart (Anchors Ambient)
open LinearAuxiliaryMatrixRAM (Vec)
open LinearAuxiliaryNativeRAM (width)
open ChargedFrameMasksRAM (d matrix)
open FreeFramePhysicalKernel (native)
noncomputable section
variable {L a : ℕ}

def unnumber : Vec (d L a) →ₗ[Bit] Ambient L a where
  toFun x := x ∘ (AdaptiveLabelFrames.RAM.layout L a).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def synth (ha : Even a) (v : Anchors L a) (r : Bool) : Vec (d L a) →ₗ[Bit] Ambient L a :=
  let M := unnumber.comp (matrix ha v r).mulVecLin
  if r then (LinearAdaptedPivot.gramEquiv ha).symm.toLinearMap.comp M else M
theorem synth_apply (ha : Even a) (v : Anchors L a) (r : Bool) (x : Vec (d L a)) : synth ha v r x=native ha v r x := by
  cases r <;> rfl

def fullColumn (ha : Even a) (v : Anchors L a) (r : Bool) (j : Fin (d L a)) :=
  let e := AdaptiveLabelFrames.RAM.layout L a
  if r then dual ha (label v) (unit (e j)) else primal (label v) (gram (label v)) (unit (e j))

theorem column_eq (ha : Even a) (v : Anchors L a) (r : Bool) (i : Fin (d L a)) :
    synth ha v r (unit i)=fullColumn ha v r i := by
  let e := AdaptiveLabelFrames.RAM.layout L a
  have hM (t : Bool) (j : Fin (d L a)) : (matrix ha v t).mulVec (unit i) j=matrix ha v t j i := by
    simp [Matrix.mulVec,dotProduct,unit,mul_ite]
  cases r with
  | false =>
    funext j
    change (matrix ha v false).mulVec (unit i) (e.symm j)=_
    rw [hM]; simp [matrix,fullColumn,e]
  | true =>
    change ungram (unnumber ((matrix ha v true).mulVec (unit i)))=_
    rw [←AdaptiveLabelFrames.ungram_gram ha (fullColumn ha v true i)]
    apply congrArg ungram
    funext j
    change (matrix ha v true).mulVec (unit i) (e.symm j)=_
    rw [hM]; simp [matrix,fullColumn,e]

theorem native_decompose (ha : Even a) (v : Anchors L a) (r : Bool) (x : Vec (d L a)) :
    native ha v r x=x 0 • label v + ∑ j : Fin (width L a), x j.succ • LinearAuxiliaryNativeRAM.native ha v j r := by
  have hsum : ∑ i, x i • unit i=x := by
    funext j; simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unit,mul_ite]
  have h0 : fullColumn ha v r 0=label v := by
    cases r
    · exact (AdaptiveLabelFrames.label_frames_first ha v).1
    · exact (AdaptiveLabelFrames.label_frames_first ha v).2
  calc
    _ = synth ha v r (∑ i, x i • unit i) := by rw [hsum,synth_apply]
    _ = ∑ i, x i • fullColumn ha v r i := by simp [map_sum,map_smul,column_eq]
    _ = _ := by rw [Fin.sum_univ_succ,h0]; rfl

def c (v : Anchors L a) := LinearAdaptedPivot.pairing (gram (label v))
theorem c_tail (ha : Even a) (v : Anchors L a) (r : Bool) (j : Fin (width L a)) :
    c v (LinearAuxiliaryNativeRAM.native ha v j r)=0 := by
  let e := AdaptiveLabelFrames.RAM.layout L a
  have hzero : e 0=none := rfl
  have hne : e j.succ≠none := by rw [←hzero,e.injective.ne_iff]; exact Fin.succ_ne_zero _
  obtain ⟨hp,hd⟩ := AdaptiveLabelFrames.label_frames_first ha v
  cases r with
  | false =>
    change AdaptiveLabelFrames.dot (gram (label v)) (primal (label v) (gram (label v)) (unit (e j.succ)))=0
    conv_lhs => arg 1; arg 1; rw [←hd]
    simp [AdaptiveLabelFrames.frame_columns,Ne.symm hne]
  | true =>
    change AdaptiveLabelFrames.dot (gram (label v)) (dual ha (label v) (unit (e j.succ)))=0
    rw [FreeFramePhysicalKernel.gram_symm]
    conv_lhs => arg 2; rw [←hp]
    simp [AdaptiveLabelFrames.frame_columns,hne]

theorem native_head (ha : Even a) (v : Anchors L a) (r : Bool) (x : Vec (d L a)) :
    AdaptiveLabelFrames.dot (gram (label v)) (native ha v r x)=x 0 := by
  change c v (native ha v r x)=_
  rw [native_decompose,map_add,map_sum,map_smul]
  have h : c v (label v)=1 := AdaptiveLabelFrames.label_norm ha v
  simp [map_smul,c_tail,h,smul_eq_mul]

/-- The count word and all the generated short-matrix output bits agree with
the adapted reader on the same physical vector as the charged kernel. -/
theorem chart_word (ha : Even a) (v : Anchors L a) (r : Bool) (D : Vec (d L a) ≃ₗ[Bit] Ambient L a)
    (p : Fin (d L a)) (hp : D.symm (label v) p=1) (x : Vec (d L a)) :
    let R := LinearAdaptedPivot.read D (label v) (LinearAdaptedPivot.pairing (gram (label v))) p hp (native ha v r x)
    R.1=x 0 ∧ ∀ j : Fin (width L a), R.2.val (p.succAbove j)=
      (LinearAuxiliaryChartCompilerRAM.matrix ha v D p r).mulVec (fun k => x k.succ) j := by
  intro R
  refine ⟨native_head ha v r x,?_⟩
  intro j
  rw [LinearAuxiliaryChartBijection.action _ _ _ _ _ _ _ hp]
  let z := ∑ k : Fin (width L a), x k.succ • LinearAuxiliaryNativeRAM.native ha v k r
  change D.symm (native ha v r x) (p.succAbove j) +D.symm (native ha v r x) p*(D.symm (label v) (p.succAbove j))=
    D.symm z (p.succAbove j)+D.symm z p*(D.symm (label v) (p.succAbove j))
  rw [native_decompose]
  change D.symm (x 0 • label v+z) _+D.symm (x 0 • label v+z) p*_ = _
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,mul_one,add_mul]
  have cancel (u v w : Bit) : u+v+(u+w)=v+w := by rw [show u+v+(u+w)=(u+u)+(v+w) by ac_rfl,CharTwo.add_self_eq_zero,zero_add]
  exact cancel _ _ _

open LinearAuxiliaryMatrixRAM (pack parity_pack)
open ChargedFrameKernel (column aux)
open PairedWalshProduct (Address Active phase left right)

/-- The auxiliary compiler supplies the tail chirp, and the physical middle
route supplies the selected count-bit chirp. Their sum is the native phase. -/
theorem phase_split (x y : Vec (d L a)) : dot x y=x 0*y 0+
    (MiddleGaugeTableRAM.parity (pack (fun j : Fin (width L a) => x j.succ))
      (pack (fun j : Fin (width L a) => y j.succ)):Bit) := by
  rw [parity_pack,ZMod.natCast_zmod_val]
  exact Fin.sum_univ_succ _

theorem packed_phase {f : ℕ} (x : Address (Active (aux L a) f)) :
    phase x=∑ i, ((column (left x) i 0)*(column (right x) i 0)+
      (MiddleGaugeTableRAM.parity (pack (fun j : Fin (width L a) => column (left x) i j.succ))
        (pack (fun j : Fin (width L a) => column (right x) i j.succ)):Bit)) := by
  rw [phase,ChargedFrameKernel.columns_dot]
  exact sum_congr rfl fun i _ => phase_split _ _

end
end AdaptiveDFT.FreeFrameNativeCoordinates


