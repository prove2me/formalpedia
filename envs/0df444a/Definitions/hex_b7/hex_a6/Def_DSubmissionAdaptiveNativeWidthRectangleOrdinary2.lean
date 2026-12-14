-- Prove2me | Definitions.hex_b7.hex_a6.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinary2
-- name    : DSubmissionAdaptiveNativeWidthRectangleOrdinary2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:19:03.657324+00:00
-- url     : https://prove2.me/theorems/b7a6b0b2-a1a4-5929-aacc-fc682d5115fd
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleOrdinary
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6d.hex_81.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinaryShape2
import Definitions.hex_19.hex_89.Def_DSubmissionAdaptiveNativeWidthRectangleLedger2
import Definitions.hex_8a.hex_60.Def_DSubmissionAdaptiveNativeAdaptivePreparedOrdinaryBudget2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Ordinary invoices for the width-generated rectangle plan tapes -/

namespace AdaptiveDFT.WidthRectangleOrdinary
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearMiddleWidthPlanRAM (m L b f t d volume W B)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (size)
open LinearMiddleTraversalSetupRAM (rankTable bits)
open PreparedGradeBoundaryRAM (Rect)
open PreparedBoundaryAssemblyRAM (Fragment)
noncomputable section
set_option maxHeartbeats 1200000

/-- The ordinary part of a physical tagged rectangle invoice, including branch dispatch. -/
def item (X : Rect.T) : ℕ :=
  (if X.1=0 then
    let C := X.2.1
    ChargedRectangleBoundaryRAM.localWork C.1.1.1 C.1.1.2.1 C.1.1.2.2 C.2
  else
    let F := X.2.2
    let M := F.2.1
    FreeRectangleBoundaryRAM.ordinary F.1.1.1.1.1.1 M.1.1.2 M.1.1.1
      F.1.2.len F.2.2.2.len F.1.1.2 F.2.2.1.2 M.2.2.len M.2.1.len)+18

def fragments (k src dst : ℕ) :=
  GradeBoundaryPlanRAM.fragments (L k) (alpha k) (m k) (f k) (size k src) (size k dst)
    (volume k) (WidthRectangleCacheRAM.alpha_even k) (rankTable (bits k) src dst) (WidthRectangleCacheRAM.free k)

def unitCost (k src dst : ℕ) := (m k+1)*(max (size k src) (size k dst)+1)*(volume k+1)
def stages (k : ℕ) := L k*b k
def incidenceFactor (k : ℕ) := 2^(L k)+3^(L k)*(1+stages k)^2

theorem charged_item (k src dst : ℕ) (M : Tape ℕ) (scale : ℂ) (hM : 0 < M.len) :
    let G := ChargedPreparedPlanRAM.geometry (L k) (alpha k) (m k) (f k) (WidthRectangleCacheRAM.alpha_even k) M
    let R := rankTable (bits k) src dst
    let C := ChargedPreparedPlanRAM.plan G (size k dst) (volume k) scale R
    item (0,C,FreeRectangleBoundaryRAM.Plan.blank) ≤ 6020*unitCost k src dst*M.len := by
  intro G R C
  have hm := WidthRectangleCacheRAM.queries_pos k
  have hbits : m k ≤ bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  have hW := ChargedPreparedPlanRAM.local_labels (L k) (alpha k) (m k) (f k)
    (WidthRectangleCacheRAM.alpha_even k) M (size k dst) (volume k) scale R hm
  have hread (j : ℕ) (hj : j < m k) := ChargedPreparedPlanRAM.query_read G R (size k dst) (volume k) scale (j:=j) hj
  have hr (j : ℕ) (hj : j < C.2.len) : (ChargedRectangleQueriesRAM.atQuery C.2 j).2.1.len=size k dst := by
    rw [hread j hj]
    change (R.look j (Tape.empty _)).len=_
    rw [LinearMiddleTraversalSetupRAM.rank_query k src dst j (show j < bits k from lt_of_lt_of_le hj hbits)]
    exact SparseMiddleGradesRAM.grade_len ..
  have hc (j : ℕ) (hj : j < C.2.len) : (ChargedRectangleQueriesRAM.atQuery C.2 j).2.2.len=M.len := by
    rw [hread j hj]
    let S := G.2.1
    change (S.look j (Tape.empty _)).len=M.len
    rw [Tape.look_of_lt S _ (show j < S.len from hj)]
    rfl
  change ChargedRectangleBoundaryRAM.localWork C.1.1.1 (size k dst) (volume k) C.2+18≤_
  change C.1.1.1=M.len at hW
  rw [hW]
  have h := RectangleOrdinaryLedger.charged (V:=volume k) C.2 hM (show C.2.len=m k from rfl) hr hc
  let U := unitCost k src dst
  have hh : 6000*(m k+1)*(size k dst+1)*(volume k+1)*M.len ≤ 6000*U*M.len := by
    dsimp only [U,unitCost]
    calc
      _ ≤ 6000*(m k+1)*(max (size k src) (size k dst)+1)*(volume k+1)*M.len := by gcongr; exact le_max_right ..
      _ = _ := by ring
  have hU : 0 < U := by dsimp [U,unitCost]; positivity
  have hp := Nat.mul_pos hU hM
  change _ ≤ 6020*U*M.len
  nlinarith only [h,hh,hp]

theorem free_item (k src dst u i : ℕ) (hf : 0 < f k)
    (hu : u < (WidthRectangleCacheRAM.free k).len) (hi : i < (FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u).len) :
    let ell := (2*u+1)*colorBits k
    let X := FreePlanFragmentsRAM.atRow (WidthRectangleCacheRAM.free k) u i
    let Z := (run FreeRectangleCacheRAM.fragment (X,(size k src,size k dst),rankTable (bits k) src dst)).val
    Z.2.len=2^ell ∧ item Z.1 ≤ 16020*unitCost k src dst*(stages k+1)*2^ell := by
  intro ell X Z
  let R := rankTable (bits k) src dst
  have hu' : u < LinearFreeDescriptorsRAM.oddCount (L k) := hu
  have hx := WidthRectangleOrdinaryShape.cache_extra k hu hi
  change X.1.len=2^ell ∧ X.2.1.1.2.1.2=ell ∧ X.2.2.2.1.len=2^ell at hx
  have hshape := (WidthRectangleCacheRAM.free_geometry k hu hi).2
  change FreeRectangleCacheRAM.BundleShape (m k) (d k-1) (f k) (volume k) (2^ell) X at hshape
  have hH : m k+(d k-1)=ChargedPreparedPlanRAM.half (L k) (alpha k) (m k) := by
    rw [WidthRectangleCacheRAM.dim,ChargedPreparedPlanRAM.half]; omega
  have hV : volume k=2^(f k*(2*(m k+(d k-1)))) := by
    rw [hH,←WidthRectangleLedger.physical_volume k]; rfl
  let Y := (run FreeRectangleCacheRAM.fragment (X,(size k src,size k dst),R)).val
  change Y.2.len=2^ell ∧ item Y.1≤_
  obtain ⟨I,⟨⟨⟨⟨⟨H,m'⟩,hs,hd⟩,⟨f',n⟩,V'⟩,scale⟩,⟨S,D⟩,spec,A,B⟩⟩ := X
  change H=m k+(d k-1) ∧ m'=m k ∧ f'=f k ∧ V'=volume k ∧ _ ∧ _ ∧ _ ∧ _ ∧ S.len=2^ell ∧ D.len=2^ell at hshape
  obtain ⟨h₁,h₂,h₃,h₄,_,_,_,_,hS,hD⟩ := hshape
  change I.len=2^ell ∧ n=ell ∧ spec.len=2^ell at hx
  obtain ⟨hI,hN,hSpec⟩ := hx
  subst H m' f' V' n
  let cache := FreePreparedPlanRAM.cache (m k+(d k-1)) (m k) hs hd (f k) ell (volume k) scale S D spec A B
  change (run FreeRectangleCacheRAM.fragment ((I,cache),(size k src,size k dst),R)).val.2.len=_ ∧
    item (run FreeRectangleCacheRAM.fragment ((I,cache),(size k src,size k dst),R)).val.1≤_
  dsimp only [cache]
  rw [(FreeRectangleCacheRAM.fragment_ok (m k+(d k-1)) (m k) hs hd (f k) ell (volume k) (size k src) (size k dst) scale S D spec A B I R).result]
  refine ⟨hI,?_⟩
  change FreeRectangleBoundaryRAM.ordinary (m k+(d k-1)) (volume k) ell S.len D.len (size k src) (size k dst) (m k) spec.len+18≤_
  rw [hS,hD,hSpec]
  have huL : 2*u+1 ≤ L k := by dsimp [LinearFreeDescriptorsRAM.oddCount] at hu'; omega
  have he : ell ≤ stages k := Nat.mul_le_mul huL (Nat.sub_le ..)
  have h := RectangleOrdinaryLedger.free (H:=m k+(d k-1)) (rin:=size k src) (rout:=size k dst)
    (m:=m k) hf (Nat.two_pow_pos ell) he
  rw [←hV] at h
  have hU : 0 < unitCost k src dst := by dsimp only [unitCost]; positivity
  have hn := Nat.mul_pos (Nat.mul_pos hU (Nat.succ_pos (stages k))) (Nat.two_pow_pos ell)
  change _ ≤ 16020*unitCost k src dst*(stages k+1)*2^ell
  unfold unitCost at *
  nlinarith only [h,hn]

def toll (U : ℕ) (X : Fragment.T) := item X.1 + 400*U*(X.2.len+1)

def total (P : Tape Fragment.T) (g : Fragment.T → ℕ) := ∑ i ∈ range P.len, g (P.look i Fragment.blank)

theorem total_append (S T : Tape Fragment.T) (g : Fragment.T → ℕ) :
    total (TapeConcatRAM.appended Fragment.blank S T) g=total S g+total T g := by
  change (∑ i ∈ range (S.len+T.len), _) = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => congrArg g (TapeConcatRAM.appended_left _ S T i (mem_range.mp hi))
  · exact sum_congr rfl fun i hi => congrArg g (TapeConcatRAM.appended_right _ S T i (mem_range.mp hi))

theorem total_prefix (T : Tape (Tape Fragment.T)) (g : Fragment.T → ℕ) (n : ℕ) :
    total (TapeConcatRAM.prefixTape Fragment.blank T n) g =
      ∑ i ∈ range n, total (T.look i (Tape.empty _)) g := by
  induction n with
  | zero => simp [total,TapeConcatRAM.prefixTape,Tape.empty]
  | succ n ih => rw [TapeConcatRAM.prefixTape,total_append,ih,sum_range_succ]

theorem charged_total (k src dst : ℕ) :
    let U := unitCost k src dst
    let R := rankTable (bits k) src dst
    let C := ChargedPlanFragmentsRAM.output (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
      (WidthRectangleCacheRAM.alpha_even k) R
    total C (toll U) ≤ 7000*U*(W k*2^(L k)) := by
  intro U R C
  let q := alpha k+2
  let n := L k
  let K := 7000*U
  have hl (s : ℕ) (hs : s < n/2+1) :
      let T := (ChargedPlanFragmentsRAM.emitted (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
        (WidthRectangleCacheRAM.alpha_even k) R).look s (Tape.empty _)
      total T (toll U) ≤ K*(n.choose s*W k) := by
    intro T
    have hsL : s < L k/2+1 := hs
    unfold total
    simp only [T,ChargedPlanFragmentsRAM.emitted,Tape.look_tab,if_pos hsL,Tape.len_tab]
    let M := LinearChargedDescriptorsRAM.members q n s
    have hinc := LinearChargedDescriptorsRAM.incidence q n s (by omega)
    change (∑ i ∈ range (LinearChargedDescriptorsRAM.total q n s), (M i).len)=n.choose s*q^n at hinc
    rw [show q^n=W k from WidthRectangleCacheRAM.labels k] at hinc
    rw [←hinc,mul_sum]
    apply sum_le_sum
    intro i hi
    simp only [if_pos (mem_range.mp hi)]
    have hM : 0 < (M i).len := Nat.pow_pos (by dsimp [q]; omega)
    let c := (((2:ℂ)^((L k*alpha k+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff (L k) s
    have h := charged_item k src dst (M i) c hM
    change _ + 400*U*((M i).len+1) ≤ K*(M i).len
    change _ ≤ 6020*U*(M i).len at h
    dsimp only [K]
    have hh := Nat.mul_le_mul_left U (show 1 ≤ (M i).len from hM)
    nlinarith only [h,hh]
  change total (TapeConcatRAM.prefixTape _ _ _) _≤_
  rw [total_prefix]
  calc
    _ ≤ ∑ s ∈ range (n/2+1), K*(n.choose s*W k) := sum_le_sum fun s hs => hl s (mem_range.mp hs)
    _ ≤ ∑ s ∈ range (n+1), K*(n.choose s*W k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [←mul_sum,←sum_mul,Nat.sum_range_choose]; ring

theorem free_total (k src dst : ℕ) (hf : 0 < f k) :
    let U := unitCost k src dst
    let F := WidthRectangleCacheRAM.free k
    let R := rankTable (bits k) src dst
    total (FreePlanFragmentsRAM.output F (size k src) (size k dst) R) (toll U) ≤ 17000*U*(stages k+1)*WidthRectangleLedger.freeIncidences k := by
  intro U F R
  let K := 17000*U*(stages k+1)
  rw [FreePlanFragmentsRAM.output,total_prefix,WidthRectangleLedger.freeIncidences,mul_sum]
  apply sum_le_sum
  intro u hu
  have hu' := mem_range.mp hu
  simp only [FreePlanFragmentsRAM.emitted,Tape.look_tab,if_pos hu',total,Tape.len_tab]
  let count := 2^((2*u+1)*colorBits k)
  let N := (FreePlanFragmentsRAM.atLayer F u).len
  calc
    _ ≤ ∑ _i ∈ range N, K*count := by
      apply sum_le_sum
      intro i hi
      simp only [if_pos (mem_range.mp hi)]
      obtain ⟨he,h⟩ := free_item k src dst u i hf hu' (mem_range.mp hi)
      let z := (run FreeRectangleCacheRAM.fragment
        (FreePlanFragmentsRAM.atRow F u i,(size k src,size k dst),R)).val
      change z.2.len=count at he
      change item z.1 ≤ 16020*U*(stages k+1)*count at h
      change item z.1+400*U*(z.2.len+1) ≤ K*count
      rw [he]
      have hc : 0 < count := Nat.two_pow_pos _
      have hh := Nat.mul_le_mul_left U (show 1 ≤ count from hc)
      dsimp only [K]
      nlinarith only [h,hh,Nat.zero_le (U*stages k*count)]
    _ = _ := by simp only [sum_const,card_range,Nat.nsmul_eq_mul,K,N,count]; ring

theorem free_incidence (k : ℕ) :
    WidthRectangleLedger.freeIncidences k ≤ W k*(3^L k*(1+stages k)) := by
  have h := LinearFreeDescriptorsRAM.total_incidence (L k) (colorBits k)
  have hp : 0 < b k := (RectangleOrdinaryLedger.cover_setup_budget k 0 (Nat.zero_le _)).1
  have hb : colorBits k+1=b k := by unfold colorBits; omega
  rw [←WidthRectangleCacheRAM.alphabet,WidthRectangleCacheRAM.labels,hb] at h
  let F := WidthRectangleCacheRAM.free k
  have hread (u : ℕ) (hu : u < LinearFreeDescriptorsRAM.oddCount (L k)) :
      (FreePlanFragmentsRAM.atLayer F u).len =
        (LinearFreeDescriptorsRAM.layer (L k) (colorBits k) (2*u+1)).len := by
    simp only [F,FreePlanFragmentsRAM.atLayer,WidthRectangleCacheRAM.free,FreePlanBankRAM.bank,Tape.look_tab,
      if_pos hu,Tape.len_tab,FreePlanBankRAM.rowCount]
  unfold WidthRectangleLedger.freeIncidences
  change (∑ u ∈ range (LinearFreeDescriptorsRAM.oddCount (L k)), (FreePlanFragmentsRAM.atLayer F u).len*_)≤_
  exact (sum_congr rfl (fun u hu => congrArg (·*2^((2*u+1)*colorBits k)) (hread u (mem_range.mp hu)))).le.trans
    (h.trans_eq (by unfold stages; ring))

theorem fragments_bound (k src dst : ℕ) (hf : 0 < f k) :
    total (fragments k src dst) (toll (unitCost k src dst)) ≤ 17000*unitCost k src dst*W k*incidenceFactor k := by
  let U := unitCost k src dst
  unfold fragments GradeBoundaryPlanRAM.fragments
  rw [total_append]
  have hh := Nat.add_le_add (charged_total k src dst) ((free_total k src dst hf).trans
    (Nat.mul_le_mul_left _ (free_incidence k)))
  apply hh.trans
  unfold incidenceFactor
  ring_nf
  omega

/-- The size of the rectangle and destination-incidence allocations before
any physical row is evaluated. The grade and column factors cancel here. -/
theorem fragment_size (k src dst : ℕ) (hf : 0 < f k) :
    let P := fragments k src dst
    (PreparedBoundaryAssemblyRAM.records P).len+P.len ≤ 17000*W k*incidenceFactor k := by
  intro P
  let u := unitCost k src dst
  let S := ∑ i ∈ range P.len, item (P.look i Fragment.blank).1
  let N := (PreparedBoundaryAssemblyRAM.records P).len+P.len
  have hlin : total P (toll u)=S+400*u*N := by
    simp only [total,toll,S,N,PreparedBoundaryAssemblyRAM.records_len,PreparedBoundaryAssemblyRAM.labels,
      sum_add_distrib,←mul_sum,sum_const,card_range,Nat.nsmul_eq_mul,mul_one]
  have h := fragments_bound k src dst hf
  change total P (toll u) ≤ 17000*u*W k*incidenceFactor k at h
  rw [hlin] at h
  have hu : 0 < u := by dsimp only [u,unitCost]; positivity
  apply Nat.le_of_mul_le_mul_left (c:=u) _ hu
  change u*N ≤ _
  nlinarith only [h,Nat.zero_le (u*N),Nat.zero_le S]

theorem dir_incidence (W : ℕ) (P : Tape Fragment.T)
    (h : ∀ i < P.len, ∀ j < (PreparedBoundaryAssemblyRAM.labels P i).len,
      (PreparedBoundaryAssemblyRAM.labels P i).look j 0 < W) :
    RectangleBankAccumulationRAM.incidenceCount (RectangleIncidenceDirectoryRAM.image W (PreparedBoundaryAssemblyRAM.records P))=
      ∑ i ∈ range P.len, (P.look i Fragment.blank).2.len := by
  rw [RectangleIncidenceDirectoryRAM.incidenceCount_image,PreparedBoundaryAssemblyRAM.records_len]
  · rfl
  · intro i hi
    obtain ⟨u,hu,j,hj,he⟩ := PreparedBoundaryAssemblyRAM.record_origin P i hi
    rw [he]
    exact h u hu j hj

theorem label_bound (k src dst : ℕ) {i j : ℕ} (hi : i < (fragments k src dst).len)
    (hj : j < (PreparedBoundaryAssemblyRAM.labels (fragments k src dst) i).len) :
    (PreparedBoundaryAssemblyRAM.labels (fragments k src dst) i).look j 0 < W k := by
  let R := rankTable (bits k) src dst
  let F := WidthRectangleCacheRAM.free k
  let S := ChargedPlanFragmentsRAM.output (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
    (WidthRectangleCacheRAM.alpha_even k) R
  let T := FreePlanFragmentsRAM.output F (size k src) (size k dst) R
  by_cases h : i < S.len
  · have hh := congrArg Prod.snd (TapeConcatRAM.appended_left Fragment.blank S T i h)
    change PreparedBoundaryAssemblyRAM.labels (fragments k src dst) i=PreparedBoundaryAssemblyRAM.labels S i at hh
    rw [hh] at hj ⊢
    exact (ChargedPlanFragmentsRAM.labels_bound _ _ _ _ _ _ _ _ h hj).trans_le (WidthRectangleCacheRAM.labels k).le
  · have ht : i-S.len < T.len := by change i < S.len+T.len at hi; omega
    have hh := congrArg Prod.snd (TapeConcatRAM.appended_right Fragment.blank S T (i-S.len) ht)
    rw [Nat.add_sub_of_le (show S.len ≤ i by omega)] at hh
    change PreparedBoundaryAssemblyRAM.labels (fragments k src dst) i=PreparedBoundaryAssemblyRAM.labels T (i-S.len) at hh
    rw [hh] at hj ⊢
    exact FreePlanFragmentsRAM.labels_bound F (m k) (W k) _ _ R
      (fun _ hu _ hi => WidthRectangleCacheRAM.free_fits k hu hi) ht hj

theorem directory_size (k src dst : ℕ) :
    let P := fragments k src dst
    RectangleBankAccumulationRAM.incidenceCount
      (RectangleIncidenceDirectoryRAM.image (W k) (PreparedBoundaryAssemblyRAM.records P)) =
      (PreparedBoundaryAssemblyRAM.records P).len := by
  intro P
  rw [dir_incidence (W k) P (fun _ hi _ hj => label_bound k src dst hi hj),
    PreparedBoundaryAssemblyRAM.records_len]
  rfl

/-- The plan-directed ordinary line item for the linked traversal invoice. -/
def line (k src dst : ℕ) (_ : MiddleGradeInjectionRAM.Data) (i : ℕ) :=
  item ((GradeBoundaryLinkRAM.planAt (WidthRectanglePlansRAM.plans k) src dst).2.2.2.look i Rect.blank)

def charge (k src dst : ℕ) (U : MiddleGradeInjectionRAM.Data) :=
  PreparedRectangleInvoice.ordinaryBoundary (GradeBoundaryLinkRAM.planAt (WidthRectanglePlansRAM.plans k) src dst)
    U (line k src dst U)

/-- One emitted edge, including identity gather, destination-incidence accumulation,
the rectangle dispatcher, charged queries and both short Walsh passes on every free query. -/
theorem edge (k src dst : ℕ) (Z : MiddleGradeInjectionRAM.Data) (hz : Z.len=W k)
    (hf : 0 < f k) (hs : src ≤ t k) (hd : dst ≤ t k) (he : WidthRectanglePlansRAM.adjacent src dst) :
    charge k src dst Z ≤ 20000*unitCost k src dst*W k*incidenceFactor k := by
  let P := fragments k src dst
  let R := rankTable (bits k) src dst
  let U := unitCost k src dst
  have hw : 0 < W k := Nat.two_pow_pos _
  have hu : 0 < U := by dsimp [U,unitCost]; positivity
  have hi : 0 < incidenceFactor k := by dsimp [incidenceFactor]; positivity
  have hm := WidthRectangleCacheRAM.queries_pos k
  have hbits : m k < bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  have hr : (R.look (m k) (Tape.empty _)).len=size k dst := by
    dsimp only [R]; rw [LinearMiddleTraversalSetupRAM.rank_query _ _ _ _ hbits]
    exact SparseMiddleGradesRAM.grade_len ..
  have hinc := dir_incidence (W k) P (fun _ hi _ hj => label_bound k src dst hi hj)
  let N := ∑ i ∈ range P.len, (P.look i Fragment.blank).2.len
  let A := ∑ i ∈ range P.len, item (P.look i Fragment.blank).1
  have hcharge : charge k src dst Z =
      36*(P.len+1)+96*(W k+1)*(size k dst+1)+12*(volume k+1)+
      350*(size k dst+1)*(volume k+1)*(W k+N+1)+82+A := by
    unfold charge PreparedRectangleInvoice.ordinaryBoundary line
    rw [GradeBoundaryLinkRAM.planAt,WidthRectanglePlansRAM.plan_read k src dst (by omega) (by omega),
      WidthRectanglePlansRAM.planAt,if_pos he]
    change GradeBoundaryLinkRAM.localWork (PreparedBoundaryAssemblyRAM.output _ _ _ (R.look (m k) (Tape.empty _)) P) Z+_=_
    unfold GradeBoundaryLinkRAM.localWork
    change 36*(P.len+1)+96*(Z.len+1)*((R.look (m k) (Tape.empty _)).len+1)+12*(volume k+1)+
      350*(size k dst+1)*(volume k+1)*(W k+RectangleBankAccumulationRAM.incidenceCount
        (RectangleIncidenceDirectoryRAM.image (W k) (PreparedBoundaryAssemblyRAM.records P))+1)+82+
        (∑ i ∈ range P.len,item ((PreparedBoundaryAssemblyRAM.pieces P).look i Rect.blank))=_
    rw [hz,hr,hinc]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [PreparedBoundaryAssemblyRAM.pieces,Tape.look_tab,if_pos (mem_range.mp hi)]
  have htoll : total P (toll U)=A+400*U*(N+P.len) := by
    simp only [total,toll,A,N,sum_add_distrib,←mul_sum,sum_const,card_range,Nat.nsmul_eq_mul,mul_one]
  have hsum := fragments_bound k src dst hf
  change total P (toll U) ≤ 17000*U*W k*incidenceFactor k at hsum
  rw [htoll] at hsum
  have hd' : (size k dst+1)*(volume k+1) ≤ U := by
    dsimp only [U,unitCost]
    calc
      _ ≤ 1*(max (size k src) (size k dst)+1)*(volume k+1) := by rw [one_mul]; gcongr; exact le_max_right ..
      _ ≤ _ := by gcongr; omega
  have hv : volume k+1 ≤ U := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hd'
  have hb : size k dst+1 ≤ U := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hd'
  rw [hcharge]
  have ha := Nat.mul_le_mul_right (W k+N+1) hd'
  have ha' := Nat.mul_le_mul_left (W k+1) hb
  have hb' := Nat.mul_le_mul_left P.len (show 1 ≤ U from hu)
  have huW := Nat.mul_le_mul_left U (show 1 ≤ W k from hw)
  have hUF := Nat.mul_le_mul_left (U*W k) (show 1 ≤ incidenceFactor k from hi)
  change _ ≤ 20000*U*W k*incidenceFactor k
  nlinarith only [ha,ha',hb',huW,hUF,hsum,hu,hv]

/-- Sum the emitted boundary invoices after reversing the descending grade order.
The two arguments are the actual intermediate banks passed to the handlers.
Only their numbers of labels enter the bill. -/
theorem traversal_edges (k : ℕ) (hf : 0 < f k) (down up : ℕ → MiddleGradeInjectionRAM.Data)
    (hd : ∀ i < t k, (down i).len=W k) (hu : ∀ i < t k, (up i).len=W k) :
    ((∑ i ∈ range (t k), (charge k (t k-i) (t k-i-1) (down i)+charge k i (i+1) (up i)) : ℕ) : ℝ) ≤ 2880000*AdaptivePreparedOrdinaryBudget.factor k*((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1)) := by
  let T := t k
  let U := fun r => unitCost k r (r+1)
  let F := incidenceFactor k
  let K := 20000*W k*F
  have he (r : ℕ) (hr : r < T) :
      U r=(m k+1)*((2*T).choose (r+1)+1)*(volume k+1) := by
    have hh := Nat.choose_le_succ_of_lt_half_left (n:=2*T) (r:=r) (by omega)
    change (m k+1)*(max ((2*T).choose r) ((2*T).choose (r+1))+1)*(volume k+1)=_
    rw [max_eq_right hh]
  have hld (i : ℕ) (hi : i < T) : charge k (T-i) (T-i-1) (down i) ≤ K*U (T-i-1) := by
    refine (edge k _ _ _ (hd i hi) hf (by dsimp only [T]; omega) (by dsimp only [T]; omega) (Or.inr (by omega))).trans_eq ?_
    have heq : T-i-1+1=T-i := by omega
    dsimp only [K,U,unitCost,F]
    rw [heq,max_comm (size k (T-i))]
    ring
  have hlu (i : ℕ) (hi : i < T) : charge k i (i+1) (up i) ≤ K*U i :=
    (edge k _ _ _ (hu i hi) hf hi.le (Nat.succ_le_of_lt hi) (Or.inl rfl)).trans_eq (by dsimp only [K,F,U]; ring)
  have ht : 0 < T := by have := LinearMiddleWidthPlanRAM.twice_t k; dsimp only [T]; omega
  have ht' : T ≤ m k := by have := LinearMiddleWidthPlanRAM.twice_t k; have := WidthRectangleCacheRAM.queries_pos k; dsimp only [T]; omega
  have hnorm := RectangleOrdinaryLedger.normalized_grades 20000 (W k) (volume k) k T F ht ht'
    (Nat.two_pow_pos _) (fun _ r => K*U r) (by
      intro u r hr
      rw [he r hr]
      dsimp only [K]
      change _ ≤ 20000*(m k+1)*(volume k+1)*W k*F*((2*T).choose (r+1)+1)
      exact le_of_eq (by ring))
  have hp : (∑ i ∈ range T,(charge k (T-i) (T-i-1) (down i)+charge k i (i+1) (up i)))≤
      ∑ i ∈ range T,(K*U i+K*U i) := by
    calc
      _ ≤ ∑ i ∈ range T,(K*U (T-i-1)+K*U i) :=
        sum_le_sum fun i hi => Nat.add_le_add (hld i (mem_range.mp hi)) (hlu i (mem_range.mp hi))
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib]
        congr 1
        simpa only [Nat.sub_sub,Nat.add_comm 1] using sum_range_reflect (fun i => K*U i) T
  apply ((Nat.cast_le (α:=ℝ)).mpr hp).trans
  apply hnorm.trans_eq
  unfold F incidenceFactor stages AdaptivePreparedOrdinaryBudget.factor
  rw [LinearMiddleWidthPlanRAM.middle_size]
  push_cast
  ring

/-- A value-independent price for one scheduled traversal.
The dummy tape supplies only the label count to the identity gather. -/
def shapeBank (k : ℕ) : MiddleGradeInjectionRAM.Data := Tape.tab (W k) fun _ => Tape.empty _

def fixedWork (k : ℕ) :=
  150*(t k+1)^2+22+500*(W k+1)*(B k+1)*(volume k+1)+15*(LinearMiddleTraversalSetupRAM.exponent k+1)+150

def edgeWork (k : ℕ) := ∑ i ∈ range (t k),
  (charge k (t k-i) (t k-i-1) (shapeBank k)+charge k i (i+1) (shapeBank k))

def bankWork (k : ℕ) := 17*(fixedWork k+∑ r ∈ range (t k),
  MiddleGradeTraversalRAM.injectionWork (t k) (W k) (volume k) r)+edgeWork k

theorem sizes (k : ℕ) : 0 < t k ∧ t k ≤ m k ∧ t k+1 ≤ B k := by
  have hm := WidthRectangleCacheRAM.queries_pos k
  have ht := LinearMiddleWidthPlanRAM.twice_t k
  have hmid := Nat.choose_le_centralBinom 1 (t k)
  rw [Nat.choose_one_right,←LinearMiddleWidthPlanRAM.middle_size] at hmid
  omega

theorem fixedWork_le (k : ℕ) : fixedWork k ≤ 5000*(m k+1)*(W k*B k*volume k) := by
  let X := W k*B k*volume k
  have hw : 0 < W k := Nat.two_pow_pos _
  have hb : 0 < B k := by rw [LinearMiddleWidthPlanRAM.middle_size]; exact Nat.centralBinom_pos _
  have hv : 0 < volume k := Nat.two_pow_pos _
  have hx : 0 < X := Nat.mul_pos (Nat.mul_pos hw hb) hv
  have hBV : B k ≤ X := by
    dsimp only [X]; exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_mul_of_pos_right _ hv)
  have hV : volume k ≤ X := Nat.le_mul_of_pos_left _ (Nat.mul_pos hw hb)
  obtain ⟨_,htm,htB⟩ := sizes k
  have hT := Nat.mul_le_mul (Nat.succ_le_succ htm) (htB.trans hBV)
  have he : LinearMiddleTraversalSetupRAM.exponent k ≤ volume k :=
    (Nat.div_le_self ..).trans (Nat.lt_two_pow_self (n:=LinearMiddleWidthPlanRAM.low k)).le
  have hG : (W k+1)*(B k+1)*(volume k+1) ≤ 8*X := by
    calc
      _ ≤ (2*W k)*(2*B k)*(2*volume k) := by gcongr <;> omega
      _ = _ := by dsimp only [X]; ring
  have hX := Nat.le_mul_of_pos_left X (Nat.succ_pos (m k))
  unfold fixedWork
  change _ ≤ 5000*(m k+1)*X
  nlinarith only [hX,hT,hG,he,hV,hx]

theorem injection_bound (k : ℕ) :
    ((∑ r ∈ range (t k), MiddleGradeTraversalRAM.injectionWork (t k) (W k) (volume k) r : ℕ) : ℝ) ≤
      72000*((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1)) := by
  obtain ⟨ht,htm,_⟩ := sizes k
  have h := RectangleOrdinaryLedger.normalized_grades 500 (W k) (volume k) k (t k) 1 ht htm (Nat.two_pow_pos _)
    (fun b r => if b then MiddleGradeTraversalRAM.injectionWork (t k) (W k) (volume k) r else 0) (by
      intro u r hr
      cases u
      · exact Nat.zero_le _
      · let z := (2*t k).choose (r+1)+1
        let X := (volume k+1)*W k*z
        have hW : 0 < W k := Nat.two_pow_pos _
        have hX : 0 < X := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hW) (Nat.succ_pos _)
        have hA := Nat.mul_le_mul_right (z*(volume k+1)) (show W k+1 ≤ 2*W k by omega)
        have hB := Nat.le_mul_of_pos_right (m k+1) hX
        have hC := Nat.le_mul_of_pos_left X (Nat.succ_pos (m k))
        have hT : t k-r+1 ≤ m k+1 := by omega
        change 150*(W k+1)*z*(volume k+1)+14*(t k-r+1)+180 ≤ 500*(m k+1)*(volume k+1)*W k*1*z
        dsimp only [X] at hB hC hX
        nlinarith only [hA,hB,hC,hT,hX])
  rw [LinearMiddleWidthPlanRAM.middle_size]
  norm_num only [Bool.false_eq_true,ite_false,ite_true,zero_add,Nat.cast_ofNat,Nat.cast_one,mul_one] at h ⊢
  exact h

theorem bank_bound (k : ℕ) (hf : 0 < f k) :
    (bankWork k : ℝ) ≤ 8000000*AdaptivePreparedOrdinaryBudget.factor k*
      ((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1)) := by
  let T := (W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1)
  let F := AdaptivePreparedOrdinaryBudget.factor k
  have he := traversal_edges k hf (fun _ => shapeBank k) (fun _ => shapeBank k) (fun _ _ => rfl) (fun _ _ => rfl)
  change (edgeWork k:ℝ) ≤ 2880000*F*T at he
  have hnorm := RectangleOrdinaryLedger.query_grade_normalization k 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_add,mul_one] at hnorm
  have hfix : (fixedWork k:ℝ) ≤ 5000*((m k:ℝ)+1)*((W k:ℝ)*B k*volume k) := by exact_mod_cast fixedWork_le k
  have hfT : (fixedWork k:ℝ) ≤ 180000*T := by
    change (m k:ℝ)+1 ≤ _ at hnorm
    apply hfix.trans
    calc
      _ ≤ 5000*(36*Real.sqrt ((k:ℝ)+1))*((W k:ℝ)*B k*volume k) := by gcongr
      _ = _ := by dsimp only [T]; ring
  have hF := AdaptivePreparedOrdinaryBudget.factor_one k
  have hFT : T ≤ F*T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (show 0 ≤ T by dsimp only [T]; positivity)
  have hI := injection_bound k
  change _ ≤ 72000*T at hI
  change _ ≤ 8000000*F*T
  unfold bankWork
  push_cast at hI ⊢
  nlinarith only [he,hfT,hFT,hI,show 0 ≤ T by dsimp only [T]; positivity]

open MiddleGradeInjectionRAM (Data Rectangular)
open MiddleGradeTraversalRAM (down up)
open PreparedRectangleInvoice (childItem traversalWidths price)
open LinearMiddleTraversalSetupRAM (complement gauge exponent)

theorem charge_shape (k s d : ℕ) (z : Data) (hz : z.len=W k) :
    charge k s d z=charge k s d (shapeBank k) := by
  unfold charge PreparedRectangleInvoice.ordinaryBoundary GradeBoundaryLinkRAM.localWork line
  rw [hz]
  rfl

/-- Execute one scheduled bank with the width-only ordinary invoice and the actual
callback list. Its only computational premise is the per-record runtime contract. -/
theorem bank_ok (k cap : ℕ) (h : Handler AdaptiveAxisPassRAM.ChildPort) (p : ℕ → ℕ) (U : Data)
    (hU : U.len=W k) (hsize : W k+B k+volume k+2 ≤ cap)
    (ht : t k+2 ≤ cap) (he : t k+exponent k+3 ≤ cap)
    (hcap : ∀ r < t k, t k+r+W k+size k (r+1)+volume k+2 ≤ cap)
    (hplan : ∀ src dst, src ≤ t k → dst ≤ t k → WidthRectanglePlansRAM.adjacent src dst →
      ∀ z : Data, Rectangular (W k) (size k src) (volume k) z →
        GradeBoundaryLinkRAM.PlanFits h (GradeBoundaryLinkRAM.planAt (WidthRectanglePlansRAM.plans k) src dst)
          z (size k src) (size k dst) (W k) (volume k) cap (line k src dst z)
          (childItem (f k) p (WidthRectanglePlansRAM.plans k) src dst z)) :
    let Q := WidthRectanglePlansRAM.plans k
    let route := GradeBoundaryLinkRAM.concreteRoute h Q
    let X := MiddleGaugeReadoutRAM.image 0 1 (complement k) (gauge k) U
    let Y := up .left route (t k) X (t k)
    (GradeBoundaryLinkRAM.concrete.run h (Q,LinearMiddleTraversalSetupRAM.params k,U)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2:ℂ)^exponent k/((t k).factorial:ℂ)^2) (complement k) (gauge k) Y)
      (bankWork k+price p (traversalWidths (f k) (t k) Q)) cap := by
  intro Q route X Y
  have hP : (complement k).len=(2*t k).choose (t k) := SparseMiddleGradesRAM.grade_len ..
  have hB : (complement k).len=B k := hP.trans (LinearMiddleWidthPlanRAM.middle_size k).symm
  have hG := LinearMiddleTraversalSetupRAM.gauge_len k
  have hR := PreparedRectangleInvoice.traversal_bill h Q (f k) (t k) (exponent k) (W k) (volume k) cap
    (complement k) (gauge k) U (line k) p hU hP hG (hB.symm ▸ hsize) ht he hcap hplan
  have hx : Rectangular (W k) (size k (t k)) (volume k) X := by
    refine ⟨hU,fun i hi => ?_⟩
    have hi' : i < U.len := hU ▸ hi
    constructor
    · simp [X,MiddleGaugeReadoutRAM.image,Tape.look_tab,hi',hP,size,bits]
    · intro j hj
      have hj' : j < (complement k).len := hP ▸ hj
      simp [X,MiddleGaugeReadoutRAM.image,Tape.look_tab,hi',hj',hG]
  have trace (s d : ℕ) (hs : s ≤ t k) (hd : d ≤ t k) (hadj : WidthRectanglePlansRAM.adjacent s d)
      (z : Data) (hz : Rectangular (W k) (size k s) (volume k) z) :
      Rectangular (W k) (size k d) (volume k) (route ((s,d),z)).val :=
    (GradeBoundaryLinkRAM.concrete_dispatch_ok h Q s d _ _ _ _ cap z _ _ (hplan s d hs hd hadj z hz)).2
  have low (i : ℕ) (hi : i ≤ t k) : Rectangular (W k) (size k (t k-i)) (volume k) (down .left route (t k) X i) := by
    induction i with
    | zero => simpa only [down,Nat.sub_zero] using hx
    | succ i ih => exact trace _ _ (by omega) (by omega) (Or.inr (by omega)) _ (ih (by omega))
  have high (i : ℕ) (hi : i ≤ t k) : Rectangular (W k) (size k i) (volume k) (up .left route (t k) X i) := by
    induction i with
    | zero => simpa only [up,Nat.sub_self] using low (t k) le_rfl
    | succ i ih => exact GradeBoundaryLinkRAM.add_shape _ _ _ _ _ _ (trace _ _ (by omega) hi (Or.inl rfl) _ (ih (by omega)))
  have hY : Y.len=W k := (high (t k) le_rfl).1
  have hO : GradeBoundaryLinkRAM.overhead (t k) (W k) (volume k) (exponent k) (complement k) (gauge k) U Y =
      fixedWork k+∑ r ∈ range (t k),MiddleGradeTraversalRAM.injectionWork (t k) (W k) (volume k) r := by
    unfold GradeBoundaryLinkRAM.overhead fixedWork
    rw [hU,hY,hB,hG]
    ring
  have hC : (∑ i ∈ range (t k), (charge k (t k-i) (t k-i-1) (down .left route (t k) X i)+
      charge k i (i+1) (up .left route (t k) X i)))=edgeWork k := by
    apply sum_congr rfl
    intro i hi
    rw [charge_shape _ _ _ _ (low i (mem_range.mp hi).le).1,charge_shape _ _ _ _ (high i (mem_range.mp hi).le).1]
  apply hR.mono _ le_rfl
  change 17*GradeBoundaryLinkRAM.overhead _ _ _ _ _ _ U Y+_+_ ≤ _
  rw [hO]
  exact (congrArg (fun z => 17*(fixedWork k+∑ r ∈ range (t k),MiddleGradeTraversalRAM.injectionWork (t k) (W k) (volume k) r)+z+
    price p (traversalWidths (f k) (t k) Q)) hC).le

/-- The scheduler's full ordinary budget reduces to the one-time width preparation. -/
theorem eventually_ordinary (prepare : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, (prepare k : ℝ) ≤ C*AdaptivePreparedOrdinaryBudget.factor k*AdaptiveRootFreeDriver.scale k) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((AdaptivePreparedStepRAM.ordinary (prepare k) k (LinearMiddleWidthPlanRAM.tail k) (B k)
        (LinearMiddleWidthPlanRAM.slots k) (LinearMiddleWidthPlanRAM.groups k) (fun _ _ => bankWork k)+6+
        AdaptiveRootFreeDriver.entryToll k : ℕ) : ℝ) ≤
      AdaptiveRootFreeDriver.scale k*AdaptiveWalshRecurrence.squareRootEnvelope (5/8) k := by
  apply AdaptivePreparedOrdinaryBudget.eventually_ordinary prepare (fun k _ _ => bankWork k) C 8000000 hC (by norm_num) hp
  filter_upwards [Filter.eventually_ge_atTop 10800] with k hk
  exact fun _ _ _ _ => bank_bound k ((LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hk)).2

end
end AdaptiveDFT.WidthRectangleOrdinary


