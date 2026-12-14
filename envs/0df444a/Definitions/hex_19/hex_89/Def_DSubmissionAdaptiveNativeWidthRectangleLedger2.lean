-- Prove2me | Definitions.hex_19.hex_89.Def_DSubmissionAdaptiveNativeWidthRectangleLedger2
-- name    : DSubmissionAdaptiveNativeWidthRectangleLedger2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:17:04.938096+00:00
-- url     : https://prove2.me/theorems/1989090f-ea91-520b-8ab7-bb4495f5d8dd
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleLedger
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_67.hex_59.Def_DSubmissionAdaptiveNativeChargedPreparedLedger2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Price the exact rectangles read by the width-specific traversal

The sum ranges over the emitted plan tapes. Its tariff can be a recursive
work bound, physical cell volume, or a normalized recurrence weight. -/

namespace AdaptiveDFT.WidthRectangleLedger
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearMiddleWidthPlanRAM (f t)
open WidthRectanglePlansRAM (planAt plans size)
open PreparedBoundaryAssemblyRAM (Fragment)
open PreparedRectangleInvoice (price boundaryWidths pieceWidths traversalWidths)
noncomputable section

def tapeSum {α A : Type*} [AddCommMonoid A] (z : α) (P : Tape α) (value : α → A) : A :=
  ∑ i ∈ range P.len, value (P.look i z)

theorem tapeSum_append {α A : Type*} [AddCommMonoid A] (z : α) (S T : Tape α) (value : α → A) :
    tapeSum z (TapeConcatRAM.appended z S T) value = tapeSum z S value+tapeSum z T value := by
  change (∑ i ∈ range (S.len+T.len), value ((TapeConcatRAM.appended z S T).look i z)) = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => congrArg value (TapeConcatRAM.appended_left z S T i (mem_range.mp hi))
  · exact sum_congr rfl fun i hi => congrArg value (TapeConcatRAM.appended_right z S T i (mem_range.mp hi))

theorem tapeSum_prefix {α A : Type*} [AddCommMonoid A] (z : α) (T : Tape (Tape α))
    (value : α → A) (n : ℕ) :
    tapeSum z (TapeConcatRAM.prefixTape z T n) value =
      ∑ i ∈ range n, tapeSum z (T.look i (Tape.empty _)) value := by
  induction n with
  | zero =>
    change (∑ i ∈ range 0, value ((Tape.empty α).look i z)) = _
    simp only [range_zero,sum_empty]
  | succ n ih => rw [TapeConcatRAM.prefixTape,tapeSum_append,ih,sum_range_succ]

theorem price_parts (f W B V : ℕ) (id : Tape ℕ) (S T : Tape Fragment.T) (p : ℕ → ℕ) :
    price p (boundaryWidths f (PreparedBoundaryAssemblyRAM.output W B V id
      (TapeConcatRAM.appended Fragment.blank S T))) =
      tapeSum Fragment.blank S (fun X => price p (pieceWidths f X.1)) +
      tapeSum Fragment.blank T (fun X => price p (pieceWidths f X.1)) := by
  rw [PreparedRectangleInvoice.boundary_price]
  let P := TapeConcatRAM.appended Fragment.blank S T
  have h := tapeSum_append Fragment.blank S T (fun X => price p (pieceWidths f X.1))
  rw [←h]
  change (∑ i ∈ range P.len, price p (pieceWidths f ((PreparedBoundaryAssemblyRAM.pieces P).look i _))) =
    tapeSum Fragment.blank P _
  exact sum_congr rfl fun i hi => by
    rw [PreparedBoundaryAssemblyRAM.pieces,Tape.look_tab,if_pos (mem_range.mp hi)]

def charged (k src dst : ℕ) (p : ℕ → ℕ) : ℕ :=
  let L := LinearMiddleWidthPlanRAM.L k
  let a := WidthRectangleCacheRAM.alpha k
  let m := LinearMiddleWidthPlanRAM.m k
  let V := LinearMiddleWidthPlanRAM.volume k
  let ha := WidthRectangleCacheRAM.alpha_even k
  let R := LinearMiddleTraversalSetupRAM.rankTable (LinearMiddleTraversalSetupRAM.bits k) src dst
  ∑ s ∈ range (L/2+1), ∑ i ∈ range (LinearChargedDescriptorsRAM.total (a+2) L s),
    let M := LinearChargedDescriptorsRAM.members (a+2) L s i
    let G := ChargedPreparedPlanRAM.geometry L a m (f k) ha M
    let scale := (((2:ℂ)^((L*a+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff L s
    price p (PreparedRectangleInvoice.Charged.widths (f k) (ChargedPreparedPlanRAM.plan G (size k dst) V scale R))

def free (k src dst : ℕ) (p : ℕ → ℕ) : ℕ :=
  let F := WidthRectangleCacheRAM.free k
  let R := LinearMiddleTraversalSetupRAM.rankTable (LinearMiddleTraversalSetupRAM.bits k) src dst
  ∑ s ∈ range F.len, ∑ i ∈ range (FreePlanFragmentsRAM.atLayer F s).len,
    let X := FreePlanFragmentsRAM.atRow F s i
    let P := (run FreeRectangleCacheRAM.fragment (X,(size k src,size k dst),R)).val
    price p (pieceWidths (f k) P.1)

set_option maxHeartbeats 1000000 in
/-- A directed boundary's recursive bill partitions into the charged family
and the shared free family actually present in the plan tape. -/
theorem boundary (k src dst : ℕ) (hs : src≤t k) (hd : dst≤t k)
    (he : src+1=dst ∨ dst+1=src) (p : ℕ → ℕ) :
    price p (boundaryWidths (f k) (GradeBoundaryLinkRAM.planAt (plans k) src dst)) =
      charged k src dst p+free k src dst p := by
  rw [GradeBoundaryLinkRAM.planAt,WidthRectanglePlansRAM.plan_read k src dst (by omega) (by omega),
    planAt,if_pos (show WidthRectanglePlansRAM.adjacent src dst from he),
    GradeBoundaryPlanRAM.output,GradeBoundaryPlanRAM.fragments,price_parts]
  refine congrArg₂ Nat.add ?_ ?_
  · unfold ChargedPlanFragmentsRAM.output
    rw [tapeSum_prefix]
    unfold charged
    apply sum_congr rfl
    intro s hs
    rw [ChargedPlanFragmentsRAM.emitted,Tape.look_tab,if_pos (mem_range.mp hs)]
    apply sum_congr rfl
    intro i hi
    simp only [Tape.len_tab,mem_range] at hi
    simp only [Tape.look_tab,if_pos hi,pieceWidths,ite_true]
  · unfold FreePlanFragmentsRAM.output
    rw [tapeSum_prefix]
    unfold free
    apply sum_congr rfl
    intro s hs
    rw [FreePlanFragmentsRAM.emitted,Tape.look_tab,if_pos (mem_range.mp hs)]
    apply sum_congr rfl
    intro i hi
    simp only [Tape.len_tab,mem_range] at hi
    simp only [Tape.look_tab,if_pos hi]

theorem price_append (p : ℕ → ℕ) (x y : List ℕ) :
    price p (x++y) = price p x+price p y := by simp only [price,List.map_append,List.sum_append]

theorem price_flatMap_range (p : ℕ → ℕ) (F : ℕ → List ℕ) (n : ℕ) :
    price p ((List.range n).flatMap F) = ∑ j ∈ range n, price p (F j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,price_append,ih,sum_range_succ]; simp [price]

/-- Traverse both orientations using the exact plan order and the same cost
per recursive width that is passed to the driver's handler. -/
theorem traversal (k : ℕ) (p : ℕ → ℕ) :
    price p (traversalWidths (f k) (t k) (plans k)) =
      ∑ i ∈ range (t k),
        (charged k (t k-i) (t k-i-1) p + free k (t k-i) (t k-i-1) p +
          (charged k i (i+1) p + free k i (i+1) p)) := by
  rw [PreparedRectangleInvoice.traversalWidths, price_flatMap_range]
  apply sum_congr rfl
  intro i hi
  have hit := mem_range.mp hi
  rw [PreparedRectangleInvoice.iterationWidths, price_append,
    boundary k (t k-i) (t k-i-1) (by omega) (by omega) (Or.inr (by omega)),
    boundary k i (i+1) (by omega) (by omega) (Or.inl rfl)]

open LinearMiddleWidthPlanRAM (B slots groups)
open PreparedFlatMiddleBatchRAM (Traversal)

def prepared (k : ℕ) : Traversal.T := (plans k,LinearMiddleTraversalSetupRAM.params k)

/-- The callback widths attached to the exact width-only planner. -/
def callbacks (k : ℕ) : List ℕ :=
  AdaptivePreparedStepRAM.visits (f k) (t k) (B k) (slots k) (groups k) (prepared k)

/-- Use this planner in the existing open Walsh step so that its child
handler is invoiced from the very plans prepared by the width program. -/
def step : AdaptiveRootFreeDriver.OpenWalsh :=
  AdaptivePreparedStepRAM.step WidthRectanglePlansRAM.prepare

theorem callback_price (k : ℕ) (p : ℕ → ℕ) :
    price p (callbacks k) =
      groups k * FlatMiddleSchedulerRAM.chunks (B k) (slots k) *
        (∑ i ∈ range (t k),
          (charged k (t k-i) (t k-i-1) p + free k (t k-i) (t k-i-1) p +
            (charged k i (i+1) p + free k i (i+1) p))) := by
  unfold callbacks
  rw [AdaptivePreparedStepRAM.visits_price]
  exact congrArg (_ * ·) (traversal k p)

open LinearMiddleWidthPlanRAM (m L volume low arity d)
open LinearMiddleTraversalSetupRAM (bits)
open WidthRectangleCacheRAM (alpha)

theorem physical_volume (k : ℕ) :
    ChargedPreparedLedger.volume (L k) (alpha k) (m k) (f k)=volume k := by
  have H : ChargedPreparedPlanRAM.half (L k) (alpha k) (m k)=m k+d k-1 := by
    rw [ChargedPreparedPlanRAM.half,WidthRectangleCacheRAM.dim]
    omega
  simp only [ChargedPreparedLedger.volume,LinearMiddleWidthPlanRAM.volume,low,arity,H]

/-- Each charged rectangle pays once per real query and occupied grade
edge, independently of its number of destination labels. -/
theorem charged_edge_volume (k r : ℕ) (up : Bool) (hf : 0 < f k) :
    charged k (if up then r else r+1) (if up then r+1 else r) (fun u => 2^u) =
      ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*((bits k-1).choose r)*volume k := by
  have hm : m k≤bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  unfold charged
  simp only
  have he (s i : ℕ) :
      let M := LinearChargedDescriptorsRAM.members (alpha k+2) (L k) s i
      let scale := (((2:ℂ)^((L k*alpha k+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff (L k) s
      price (fun u => 2^u) (PreparedRectangleInvoice.Charged.widths (f k)
        (ChargedPreparedPlanRAM.plan
          (ChargedPreparedPlanRAM.geometry (L k) (alpha k) (m k) (f k) (WidthRectangleCacheRAM.alpha_even k) M)
          (size k (if up then r+1 else r)) (volume k) scale
          (LinearMiddleTraversalSetupRAM.rankTable (bits k) (if up then r else r+1) (if up then r+1 else r)))) =
        m k*((bits k-1).choose r)*volume k := by
    intro M scale
    rw [←physical_volume k]
    exact ChargedPreparedLedger.grade_volume (L k) (alpha k) (m k) (f k) (bits k) r up
      (WidthRectangleCacheRAM.alpha_even k) M scale hf hm
  simp_rw [he]
  simp only [sum_const,card_range,Nat.nsmul_eq_mul]
  rw [ChargedPlanFragmentsRAM.count,←sum_mul]
  ring

/-- The exact total charged-cell multiplicity of both traversals after
reindexing the descending boundary by its lower grade. -/
theorem charged_traversal_volume (k : ℕ) (hf : 0 < f k) :
    (∑ i ∈ range (t k),
      (charged k (t k-i) (t k-i-1) (fun u => 2^u) +
        charged k i (i+1) (fun u => 2^u))) =
      ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*2^(2*t k-1)*volume k := by
  let F := fun r => charged k (r+1) r (fun u => 2^u)
  have hdown :
      (∑ i ∈ range (t k), charged k (t k-i) (t k-i-1) (fun u => 2^u)) =
        ∑ r ∈ range (t k), F r := by
    calc
      _ = ∑ i ∈ range (t k), F (t k-i-1) := by
        apply sum_congr rfl
        intro i hi
        have hit := mem_range.mp hi
        simp only [F,show t k-i-1+1=t k-i by omega]
      _ = _ := by simpa only [Nat.sub_sub,Nat.add_comm 1] using sum_range_reflect F (t k)
  rw [sum_add_distrib,hdown,←sum_add_distrib]
  have hd (r : ℕ) : F r =
      ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*((bits k-1).choose r)*volume k :=
    charged_edge_volume k r false hf
  have hu (r : ℕ) : charged k r (r+1) (fun u => 2^u) =
      ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*((bits k-1).choose r)*volume k :=
    charged_edge_volume k r true hf
  simp_rw [hd,hu]
  have ht : 0 < t k := by
    have hh := LinearMiddleWidthPlanRAM.twice_t k
    omega
  calc
    _ = ∑ r ∈ range (t k),
        (ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k)*
          (2*((2*t k-1).choose r))*volume k := by
      apply sum_congr rfl
      intro r _
      rw [bits]
      ring
    _ = _ := by rw [←sum_mul,←mul_sum,←mul_sum,GradeBankLedger.query_traversal (t k) ht]

theorem fragment_volume (m aux f V count rin rout : ℕ) (Y : FreeRectangleCacheRAM.Result.T)
    (R : FreePreparedPlanRAM.Ranks.T) (hf : 0 < f) (hV : V=2^(f*(2*(m+aux))))
    (hY : FreeRectangleCacheRAM.BundleShape m aux f V count Y) :
    price (fun u => 2^u) (pieceWidths f (run FreeRectangleCacheRAM.fragment (Y,(rin,rout),R)).val.1) =
      (rin+rout)*count*V := by
  obtain ⟨I,⟨⟨⟨⟨⟨H,m'⟩,hs,hd⟩,⟨f',ell⟩,V'⟩,scale⟩,⟨S,D⟩,spec,A,B⟩⟩ := Y
  change H=m+aux ∧ m'=m ∧ f'=f ∧ V'=V ∧
    0 < hs ∧ hs≤aux ∧ 0 < hd ∧ hd≤aux ∧ S.len=count ∧ D.len=count at hY
  obtain ⟨hH,hm,hf',hV',hs0,hsa,hd0,hda,hS,hD⟩ := hY
  subst H m' f' V'
  change price (fun u => 2^u) (pieceWidths f (run FreeRectangleCacheRAM.fragment
    ((I,FreePreparedPlanRAM.cache (m+aux) m hs hd f ell V scale S D spec A B),(rin,rout),R)).val.1)=_
  rw [(FreeRectangleCacheRAM.fragment_ok (m+aux) m hs hd f ell V rin rout scale S D spec A B I R).result]
  change price (fun u => 2^u) (PreparedRectangleInvoice.Free.widths
    (FreeRectangleBoundaryRAM.plan (m+aux) m hs hd f rin rout ell V scale S D spec
      (FreePreparedPlanRAM.queries m R A B))) = _
  have hH : 0 < m+aux := (hs0.trans_le hsa).trans_le (Nat.le_add_left aux m)
  rw [hV,FreePreparedPlanRAM.recursive_volume _ _ _ _ _ _ _ _ _ _ _ _ _
    hH (Nat.add_le_add_left hsa m) (Nat.add_le_add_left hda m) hf hs0 hd0,hS,hD]
  ring

/-- Total incidence count on either side of the actual free cover. -/
def freeIncidences (k : ℕ) :=
  let F := WidthRectangleCacheRAM.free k
  ∑ u ∈ range F.len, (FreePlanFragmentsRAM.atLayer F u).len * 2^((2*u+1)*WidthRectangleCacheRAM.colorBits k)

theorem free_edge_volume (k src dst : ℕ) (hf : 0 < f k) :
    free k src dst (fun u => 2^u) = (size k src+size k dst)*freeIncidences k*volume k := by
  let F := WidthRectangleCacheRAM.free k
  let R := LinearMiddleTraversalSetupRAM.rankTable (bits k) src dst
  have hH : m k+(d k-1)=ChargedPreparedPlanRAM.half (L k) (alpha k) (m k) := by
    rw [WidthRectangleCacheRAM.dim,ChargedPreparedPlanRAM.half]
    omega
  have hV : volume k=2^(f k*(2*(m k+(d k-1)))) := by
    rw [hH,←physical_volume k]
    rfl
  unfold free freeIncidences
  simp only
  calc
    _ = ∑ u ∈ range F.len,
      ∑ i ∈ range (FreePlanFragmentsRAM.atLayer F u).len,
        (size k src+size k dst)*2^((2*u+1)*WidthRectangleCacheRAM.colorBits k)*volume k := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro i hi
      exact fragment_volume (m k) (d k-1) (f k) (volume k) _ (size k src) (size k dst)
        (FreePlanFragmentsRAM.atRow F u i) R hf hV
        (WidthRectangleCacheRAM.free_geometry k (mem_range.mp hu) (mem_range.mp hi)).2
    _ = _ := by
      simp only [sum_const,card_range,Nat.nsmul_eq_mul,mul_sum,sum_mul]
      apply sum_congr rfl
      intro u _
      ring

theorem free_traversal_volume (k : ℕ) (hf : 0 < f k) :
    (∑ i ∈ range (t k),
      (free k (t k-i) (t k-i-1) (fun u => 2^u) + free k i (i+1) (fun u => 2^u))) =
      (2*freeIncidences k)*(2^(2*t k)-1)*volume k := by
  let G (i : ℕ) := (size k i+size k (i+1))*freeIncidences k*volume k
  rw [sum_add_distrib]
  simp_rw [free_edge_volume _ _ _ hf]
  have hdown :
      (∑ i ∈ range (t k), (size k (t k-i)+size k (t k-i-1))*freeIncidences k*volume k) =
        ∑ r ∈ range (t k), G r := by
    calc
      _ = ∑ i ∈ range (t k), G (t k-i-1) := by
        apply sum_congr rfl
        intro i hi
        have hit := mem_range.mp hi
        simp only [G,show t k-i-1+1=t k-i by omega,add_comm]
      _ = _ := by simpa only [Nat.sub_sub,Nat.add_comm 1] using sum_range_reflect G (t k)
  rw [hdown]
  change (∑ i ∈ range (t k), G i)+(∑ i ∈ range (t k), G i) = _
  rw [←two_mul]
  unfold G size bits
  rw [←sum_mul,←sum_mul,GradeBankLedger.shared_traversal]
  ring

/-- Every paid fiber is counted with its complete cell volume. The free
endpoint term has no query multiplier. -/
theorem traversal_volume (k : ℕ) (hf : 0 < f k) :
    price (fun u => 2^u) (traversalWidths (f k) (t k) (plans k)) =
      (ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*2^(2*t k-1) +
        (2*freeIncidences k)*(2^(2*t k)-1))*volume k := by
  rw [traversal]
  calc
    _ = (∑ i ∈ range (t k),
          (charged k (t k-i) (t k-i-1) (fun u => 2^u) + charged k i (i+1) (fun u => 2^u))) +
        (∑ i ∈ range (t k),
          (free k (t k-i) (t k-i-1) (fun u => 2^u) + free k i (i+1) (fun u => 2^u))) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ac_rfl
    _ = _ := by rw [charged_traversal_volume k hf,free_traversal_volume k hf,add_mul]

theorem callback_volume (k : ℕ) (hf : 0 < f k) :
    price (fun u => 2^u) (callbacks k) =
      groups k * FlatMiddleSchedulerRAM.chunks (B k) (slots k) *
        ((ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*2^(2*t k-1) +
          (2*freeIncidences k)*(2^(2*t k)-1))*volume k) := by
  unfold callbacks
  rw [AdaptivePreparedStepRAM.visits_price]
  exact congrArg (_ * ·) (traversal_volume k hf)

end
end AdaptiveDFT.WidthRectangleLedger


