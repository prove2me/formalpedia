-- Prove2me | Definitions.hex_8b.hex_9a.Def_DSubmissionAdaptiveNativeCompiledBoundaryKernelRAM2
-- name    : DSubmissionAdaptiveNativeCompiledBoundaryKernelRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:12:37.409177+00:00
-- url     : https://prove2.me/theorems/8b9a80b3-158f-5748-a83e-c6618d6deddd
-- title:
--   D module Submission.AdaptiveNative.CompiledBoundaryKernelRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_30.hex_a5.Def_DSubmissionAdaptiveNativePackedBoundaryReadout2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Cancel the actual charged and free rectangle layers at a grade boundary

The two bank families have the same physical crossed-label kernel. The
local free theorem enters only through the numbered free fragments, with
each coefficient read from the compiled spectrum and endpoint IDs. -/

namespace AdaptiveDFT.CompiledBoundaryKernelRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open MiddleGradeInjectionRAM (Data)
open RectangleBankAccumulationRAM (cell)
open ChargedGradeKernelRAM (Labels Words V address applyCoefficients sourceAction)
open EmittedGradeBankRAM (chargedFragment freeFragment lane)
open LinearFreeCoverPencil (chargedValue physicalValue normalization Positions)
open LinearFreeDescriptorsRAM (oddCount)
open LinearMiddleTraversalSetupRAM (rankTable)
open ChargedPreparedPlanRAM (half Ranks)
noncomputable section

def freeBank (L a k m f : ℕ) : FreePlanBankRAM.Layers.T :=
  FreePlanBankRAM.bank L k m (L*a+1) f (V L a m f)
    (normalization L a f) (LinearChargedCoefficientsRAM.products L)

def freeCoefficient (L a k m f : ℕ) (x y : Labels L a) (u : Fin (oddCount L))
    (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))) : ℂ :=
  ∑ src : Fin (2^((2*u.val+1)*k)), ∑ dst : Fin (2^((2*u.val+1)*k)),
    physicalValue L a k m f (V L a m f) (normalization L a f) x.val y.val ⟨u,i,src,dst⟩

def FreeLanes {L a k m f : ℕ} (ha : Even a) (h : Handler ChildPort) (rin rout : ℕ)
    (R : Ranks.T) (U : Data) : Prop :=
  ∀ (label : Labels L a) (r : Fin rout) (y : Words L a m f)
    (u : Fin (oddCount L)) (i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1))),
    lane h U label.val r.val (address L a m f y).val
      (freeFragment (freeBank L a k m f) rin rout R u.val i.val) =
      applyCoefficients ha R U label r.val y (fun x => freeCoefficient L a k m f x label u i)

theorem free_layer_len (L a k m f : ℕ) (u : Fin (oddCount L)) :
    (FreePlanFragmentsRAM.atLayer (freeBank L a k m f) u.val).len =
      FreePlanBankRAM.rowCount L k (2*u.val+1) := by
  simp only [FreePlanFragmentsRAM.atLayer,freeBank,FreePlanBankRAM.bank,Tape.look_tab,
    if_pos u.isLt,Tape.len_tab]

theorem sum_apply {L a m f : ℕ} (ha : Even a) (R : Ranks.T) (U : Data)
    (label : Labels L a) (r : ℕ) (y : Words L a m f) {J : Type*} (S : Finset J) (C : J → Labels L a → ℂ) :
    (∑ j ∈ S, applyCoefficients ha R U label r y (C j)) =
      applyCoefficients ha R U label r y (fun x => ∑ j ∈ S, C j x) := by
  simp only [applyCoefficients,Finset.sum_mul]
  exact sum_comm

theorem apply_add {L a m f : ℕ} (ha : Even a) (R : Ranks.T) (U : Data)
    (label : Labels L a) (r : ℕ) (y : Words L a m f) (A B : Labels L a → ℂ) :
    applyCoefficients ha R U label r y A + applyCoefficients ha R U label r y B =
      applyCoefficients ha R U label r y (fun x => A x+B x) := by
  simp only [applyCoefficients,add_mul,sum_add_distrib]

/-- Reindex local source and destination coefficients to the global label
sum, preserving every occurrence of a rectangle endpoint. -/
theorem local_coefficients {L a m f ns nd : ℕ} (ha : Even a) (R : Ranks.T) (U : Data)
    (label : Labels L a) (r : ℕ) (y : Words L a m f)
    (S : Fin ns → Labels L a) (D : Fin nd → Labels L a) (weight : Fin ns → Fin nd → ℂ) :
    (∑ d, if label=D d then ∑ s, weight s d*((2:ℂ)^((L*a+2)*f)*sourceAction ha R U label r y (S s))
      else 0) =
      applyCoefficients ha R U label r y (fun x =>
        ∑ s, ∑ d, if (S s,D d)=(x,label) then weight s d else 0) := by
  let A : Labels L a → ℂ := fun x => (2:ℂ)^((L*a+2)*f)*sourceAction ha R U label r y x
  let M (x : Labels L a) (s : Fin ns) (d : Fin nd) := if (S s,D d)=(x,label) then weight s d else 0
  have hPair (s : Fin ns) (d : Fin nd) :
      (∑ x, M x s d*A x) = if label=D d then weight s d*A (S s) else 0 := by
    by_cases hd : label=D d
    · rw [if_pos hd,sum_eq_single (S s)]
      · simp only [M,hd,ite_true]
      · intro x _ hx
        unfold M
        rw [if_neg (fun h => hx (congrArg Prod.fst h).symm),zero_mul]
      · simp
    · rw [if_neg hd]
      exact sum_eq_zero fun x _ => by
        unfold M
        rw [if_neg (fun h => hd (congrArg Prod.snd h).symm),zero_mul]
  symm
  change (∑ x, (∑ s, ∑ d, M x s d)*A x)=_
  calc
    _ = ∑ x, ∑ d, ∑ s, M x s d*A x := by
      apply sum_congr rfl
      intro x _
      simp only [sum_mul]
      exact sum_comm
    _ = ∑ d, ∑ s, ∑ x, M x s d*A x := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro d _
      simp_rw [hPair]
      by_cases h : label=D d <;> simp [h,A]

theorem free_lanes_sum {L a k m f : ℕ} (ha : Even a) (h : Handler ChildPort)
    (rin rout : ℕ) (R : Ranks.T) (U : Data) (hf : FreeLanes (L:=L) (k:=k) (m:=m) (f:=f) ha h rin rout R U)
    (label : Labels L a) (r : Fin rout) (y : Words L a m f) :
    let F := freeBank L a k m f
    (∑ u ∈ range F.len, ∑ i ∈ range (FreePlanFragmentsRAM.atLayer F u).len,
      lane h U label.val r.val (address L a m f y).val (freeFragment F rin rout R u i)) =
      applyCoefficients ha R U label r.val y (fun x =>
        ∑ p : Positions L k, physicalValue L a k m f (V L a m f) (normalization L a f) x.val label.val p) := by
  intro F
  rw [show F.len=oddCount L from rfl,sum_range]
  calc
    _ = ∑ u : Fin (oddCount L), ∑ i : Fin (FreePlanBankRAM.rowCount L k (2*u.val+1)),
      applyCoefficients ha R U label r.val y (fun x => freeCoefficient L a k m f x label u i) := by
      apply sum_congr rfl
      intro u _
      rw [free_layer_len L a k m f u,sum_range]
      exact sum_congr rfl fun i _ => hf label r y u i
    _ = _ := by
      simp_rw [sum_apply]
      apply congrArg (applyCoefficients ha R U label r.val y)
      funext x
      simp only [Positions,Fintype.sum_sigma,Fintype.sum_prod_type,freeCoefficient]

theorem normalized_delta {L a m f : ℕ} (ha : Even a) (R : Ranks.T) (U : Data)
    (label : Labels L a) (r : ℕ) (y : Words L a m f) :
    applyCoefficients ha R U label r y (fun x => if x.val=label.val then normalization L a f else 0) =
      sourceAction ha R U label r y label := by
  unfold applyCoefficients
  rw [sum_eq_single label]
  · dsimp only
    rw [if_pos rfl,normalization]
    have hpow : (2:ℂ)^((L*a+2)*f)≠0 := pow_ne_zero _ (by norm_num)
    field_simp
  · intro x _ hx
    dsimp only
    rw [if_neg (fun he => hx (Fin.ext he)),zero_mul]
  · simp

/-- Correctness of the emitted grade image follows once each numbered
free rectangle implements its physical coefficient action. All other
summands and the exact rank columns are determined by the compiled data. -/
theorem image_value {L a k t m f : ℕ} (ha : Even a) (hq : a+2=2^(k+1)) (hm : 2*t=m+1)
    (hM : 0 < m) (hf : 0 < f) (h : Handler ChildPort) (price cap src dst : ℕ)
    (hc : AtWidth h (f*(2*(L*a+2))) price cap)
    (hCap : V L a m f+(2*t).choose src+(2*t).choose dst+(a+2)^L+max m (2*half L a m)+8≤cap)
    (U : Data) (hU : U.len=(a+2)^L)
    (hFree : FreeLanes (L:=L) (k:=k) (m:=m) (f:=f) ha h ((2*t).choose src) ((2*t).choose dst) (rankTable (2*t) src dst) U)
    (label : Labels L a) (r : Fin ((2*t).choose dst)) (y : Words L a m f) :
    let R := rankTable (2*t) src dst
    let B := (2*t).choose dst
    let FF := freeBank L a k m f
    let P := GradeBoundaryPlanRAM.fragments L a m f ((2*t).choose src) B (V L a m f) ha R FF
    cell (EmittedGradeBankRAM.image h ((a+2)^L) B (V L a m f) (R.look m (Tape.empty _)) P U)
      label.val r.val (address L a m f y).val =
        PackedMiddleSemantics.rankedRow (PackedWalshGauge.physicalQuery (ChargedFrameKernel.aux L a) f hm)
          src dst U label.val r.val (address L a m f y) := by
  intro R B FF P
  rw [EmittedGradeBankRAM.compiled_cell h L a m f ((2*t).choose src) B (V L a m f) ((a+2)^L)
    ha R FF U label.val r.val (address L a m f y).val label.isLt r.isLt (address L a m f y).isLt]
  rw [free_lanes_sum ha h _ _ R U hFree label r y]
  rw [←PackedBoundaryReadout.ranked ha hm src dst U hU label r y]
  apply congrArg (cell (PreparedGradeBoundaryRAM.identityImage (V L a m f) (R.look m (Tape.empty _)) U)
    label.val r.val (address L a m f y).val+·)
  have hCharged (s : ℕ) (hs : s∈range (L/2+1)) :
      (∑ i ∈ range (LinearChargedDescriptorsRAM.total (a+2) L s),
        lane h U label.val r.val (address L a m f y).val (chargedFragment L a m f B (V L a m f) s i ha R)) =
        ∑ i : Fin (LinearChargedDescriptorsRAM.total (a+2) L s),
          applyCoefficients ha R U label r.val y (fun x => chargedValue L a m f x.val label.val s i) := by
    rw [sum_range]
    apply sum_congr rfl
    intro i _
    let M := LinearChargedDescriptorsRAM.members (a+2) L s i.val
    have hM' : M.len≤(a+2)^L := by
      change (a+2)^(L-s)≤(a+2)^L
      exact Nat.pow_le_pow_right (by omega : 0 < a+2) (Nat.sub_le ..)
    have hmax₁ : m ≤ max m (2*half L a m) := le_max_left _ _
    have hmax₂ : 2*half L a m ≤ max m (2*half L a m) := le_max_right _ _
    have hfit : M.len+B+V L a m f+m+4≤cap := by dsimp only [B]; omega
    have hcap₀ : 2*half L a m≤cap := by omega
    have hcap₁ : 2^(f*(2*half L a m))+(2*t).choose src+(2*t).choose dst+M.len+8≤cap := by
      rw [←ChargedGradeKernelRAM.volume]; omega
    have hr (j : Fin m) : r.val<(R.look j.val (Tape.empty _)).len := by
      dsimp only [R]
      rw [PackedBoundaryReadout.rank_len (2*t) src dst j.val (by omega)]
      exact r.isLt
    apply ChargedGradeKernelRAM.rectangle L a m f B s ha i (mem_range.mp hs) R h U label r hr y price cap hf hc hM
      ((2*t).choose src) hfit
    intro j hj
    let G := ChargedPreparedPlanRAM.geometry L a m f ha M
    have hh := ChargedPreparedPlanRAM.query_fits L a m f src dst (2*t) cap ha M 0 hj (by omega) hcap₀ hcap₁
    dsimp only at hh
    rw [ChargedPreparedPlanRAM.query_read G (rankTable (2*t) src dst) ((2*t).choose dst)
      (2^(f*(2*half L a m))) 0 hj,←ChargedGradeKernelRAM.volume] at hh
    exact hh
  rw [sum_congr rfl hCharged]
  simp_rw [sum_apply]
  rw [apply_add,←normalized_delta ha R U label r.val y]
  apply congrArg (applyCoefficients ha R U label r.val y)
  funext x
  exact LinearFreeCoverPencil.bank_pencil ha hq m f (V L a m f) x.val label.val x.isLt label.isLt

end
end AdaptiveDFT.CompiledBoundaryKernelRAM


