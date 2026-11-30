-- Prove2me | solution 1 for ThreeSumFuture.uniform_colored_occupancy_1920279408184
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T11:03:56.385772+00:00
-- url     : https://prove2.me/submissions/b53f1528-22c3-457b-b246-a2f08c5f209d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_73.hex_d8.Def_Submission_Weighted_Global_TernaryFastProgramResources
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_03.hex_88.Thm_Light_Ends_callToThen
import Theorems.hex_87.hex_4e.Thm_Light_Ends_seqSelf
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_91.hex_80.Thm_Light_Ends_skipLast
import Theorems.hex_5c.hex_56.Thm_Light_Ends_seqAssoc
import Theorems.hex_f3.hex_a8.Thm_Light_Ends_skipThen
import Theorems.hex_08.hex_e2.Thm_Light_Ends_iteIffThen
import Theorems.hex_fe.hex_f7.Thm_Light_Ends_pieceThen
import Theorems.hex_18.hex_3a.Thm_Light_Ends_setToThen
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_04.hex_00.Thm_ThreeSum_StageBounds_PowerBound_mul
import Theorems.hex_96.hex_a5.Thm_ThreeSum_StageBounds_PowerBound_mono_exponent
import Theorems.hex_58.hex_a3.Thm_ThreeSumFuture_light_colored_dense_occupancy
import Theorems.hex_2c.hex_b2.Thm_ThreeSumFuture_wide_colored_occupancy_1920279408184

/- The Light operational rules and elementary polynomial resource bounds are from the Anthropic word-RAM benchmark. This reduction scans every input in its original memory and dispatches to two relocated finite programs with a common budget. -/

open Filter

attribute [local simp] Light.toNat_natCast_add_natCast

set_option maxHeartbeats 2500000

set_option linter.unnecessarySeqFocus false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace ThreeSumFuture.WideRegistryTools
open Light ThreeSum LightHistogram
variable {lim : Limits} {P : Program} {d : ℕ}

theorem blockSequence {σ T s₁ s₂} {Q : State → Prop} (T₁ T₂ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .seq he₁ he₂, by omega, hq⟩

theorem blockIf {σ T c s₁ s₂} {Q : State → Prop} (T' : ℕ) (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q)
    (hT : c.cost + 1 + T' ≤ T) : Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ', k, he, hk, hq⟩ := h₁ hv
    exact ⟨σ', _, .iteTrue hs hv he, by omega, hq⟩
  · obtain ⟨σ', k, he, hk, hq⟩ := h₂ hv
    exact ⟨σ', _, .iteFalse hs hv he, by omega, hq⟩

theorem safeBlock : ∀ {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}, s.BlockSafe lim σ →
    s.blockCost ≤ T → Q (s.after σ) → Ends lim P d s σ T Q
  | .skip, _, _, _, _, _, h => Ends.skip h
  | .set _ _, _, _, _, hs, hT, h => Ends.set hs hT h
  | .store _ _, _, _, _, hs, hT, h => Ends.store hs.1 hs.2.1 hs.2.2 hT h
  | .seq s t, _, _, _, hs, hT, h =>
    blockSequence s.blockCost t.blockCost
      (safeBlock hs.1 le_rfl (safeBlock hs.2 le_rfl h)) hT
  | .ite c s t, σ, _, _, hs, hT, h =>
    blockIf (max s.blockCost t.blockCost) hs.1
      (fun hc => safeBlock (hs.2.1 hc) (le_max_left _ _)
        (by simpa only [Stmt.after, if_pos hc] using h))
      (fun hc => safeBlock (hs.2.2 hc) (le_max_right _ _)
        (by simpa only [Stmt.after, if_neg hc] using h))
      hT
  | .while _ _, _, _, _, hs, _, _ => hs.elim
  | .call _ _ _, _, _, _, hs, _, _ => hs.elim
end ThreeSumFuture.WideRegistryTools

namespace ThreeSumFuture.DenseLibraryLifts
open Light ThreeSum

/-- Reindex a verified finite Light library into arbitrary occupied slots.
The simulation preserves the starting state, final state, depth and exact
step count. The statement follows the baseline's constant-offset relocation. -/
def renameCalls (φ : ℕ → ℕ) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e
  | .store a e => .store a e
  | .seq s t => .seq (renameCalls φ s) (renameCalls φ t)
  | .ite c s t => .ite c (renameCalls φ s) (renameCalls φ t)
  | .while c s => .while c (renameCalls φ s)
  | .call p args x => .call (φ p) args x

def Embedded (base full : Program) (φ : ℕ → ℕ) : Prop :=
  ∀ i s, base[i]?=some s → full[φ i]?=some (renameCalls φ s)

theorem exec {base full : Program} {φ : ℕ → ℕ} {lim : Limits} {d cost : ℕ}
    {s : Stmt} {a b : State} (h : Exec lim base d s a b cost) (em : Embedded base full φ) :
    Exec lim full d (renameCalls φ s) a b cost := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (em _ _ h₂) h₃ ih

theorem meets {base full : Program} {φ : ℕ → ℕ} {lim : Limits} {d p T : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim base p d args μ T R) (em : Embedded base full φ) :
    Meets lim full (φ p) d args μ T R := by
  obtain ⟨s,hs,out,c,run,hc,post⟩ := h
  exact ⟨_,em _ _ hs,out,c,exec run em,hc,post⟩

end ThreeSumFuture.DenseLibraryLifts

namespace ThreeSumFuture.WideMagnitudeScan
open Light

def bit (μ : ℕ → ℤ) (src n : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => if (n:ℤ)<μ (src+j) ∨ μ (src+j)< -(n:ℤ) then 1 else bit μ src n j

theorem bit_spec (μ : ℕ → ℤ) (src n j : ℕ) :
    (bit μ src n j=0 ∨ bit μ src n j=1) ∧
    (bit μ src n j=1 ↔ ∃ k<j, (n:ℤ) < |μ (src+k)|) := by
  induction j with
  | zero => simp [bit]
  | succ j ih =>
    by_cases h : (n:ℤ)<μ (src+j) ∨ μ (src+j)< -(n:ℤ)
    · have hj : (n:ℤ) < |μ (src+j)| := by
        rcases h with h|h
        · exact h.trans_le (le_abs_self _)
        · have h' : (n:ℤ)< -μ (src+j) := by omega
          exact h'.trans_le (neg_le_abs _)
      simpa [bit,h] using (show ∃ k<j+1, (n:ℤ) < |μ (src+k)| from ⟨j,by omega,hj⟩)
    · have hj : |μ (src+j)|≤(n:ℤ) := abs_le.mpr (by push Not at h; omega)
      simp only [bit,if_neg h]
      refine ⟨ih.1,ih.2.trans ⟨?_,?_⟩⟩
      · rintro ⟨k,hk,v⟩; exact ⟨k,by omega,v⟩
      · rintro ⟨k,hk,v⟩
        have ne : k≠j := by rintro rfl; omega
        exact ⟨k,by omega,v⟩

def step : Stmt :=
  .ite (v 1 <' M (v 0 +' v 3)) (.set 2 (k 1))
    (.ite (M (v 0 +' v 3) <' (k 0 -' v 1)) (.set 2 (k 1)) .skip)

def body : Stmt :=
  .set 2 (k 0) ;; .for 3 (v 1) step ;; .set 0 (v 2)

def inv (μ : ℕ → ℤ) (src n j : ℕ) (σ : State) : Prop :=
  σ=⟨frame [src,n,bit μ src n j,j],μ⟩

theorem meets {lim : Limits} {P : Program} {entry depth : ℕ} (main : P[entry]?=some body)
    (μ : ℕ → ℤ) (src n : ℕ) (hs : src+n≤lim.space)
    (hw : (lim.space:ℤ)≤lim.word) (one : (1:ℤ)≤lim.word) :
    Meets lim P entry depth [src,n] μ (100*n+100)
      (fun r ν => r=bit μ src n n ∧ ν=μ) := by
  apply Meets.of_body main
  unfold body
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  refine Ends.pieceThen (Ends.for (T:=80*n+30) (Q:=inv μ src n n)
    (inv μ src n) n 65 ?start ?round ?done ?bound (hT:=by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
    ?after (hT:=by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start => simp [inv,bit,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    unfold step
    apply ThreeSumFuture.WideRegistryTools.safeBlock
    · (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    · (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    · by_cases h : (n:ℤ)<μ (src+j)
      · simp [inv,bit,h,update_frame_setLocal]
      · by_cases h' : μ (src+j)< -(n:ℤ)
        · simp [inv,bit,h,h',update_frame_setLocal]
        · simp [inv,bit,h,h',update_frame_setLocal]
  case done => intro _ _ h; exact h
  case bound =>
    rintro j _ hj _ rfl
    (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ rfl
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.setToThen (bit μ src n n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    exact ⟨by simp,rfl⟩

end ThreeSumFuture.WideMagnitudeScan

namespace ThreeSumFuture.WideDispatch
open Light ThreeSum StageBounds
open DenseLibraryLifts

def jump (small wide scan : ℕ) : Stmt :=
  .call scan [v 0,v 1] 5 ;;
  .ite (k 0 <' v 5) (.call wide [v 0,v 1,v 2,v 3,v 4] 0)
    (.call small [v 0,v 1,v 2,v 3,v 4] 0)

def header (w r table : Stmt) (nsmall : ℕ) : Program :=
  [w,r,table,jump 8 (5+nsmall+3) 4,WideMagnitudeScan.body]

def atOffset (k : ℕ) (lib : Program) : Program := lib.map (renameCalls (k+·))

def combined (w r table : Stmt) (small wide : Program) : Program :=
  header w r table small.length ++ atOffset 5 small ++ atOffset (5+small.length) wide

theorem embedPart (pre lib post : Program) : Embedded lib
    (pre ++ atOffset pre.length lib ++ post) (pre.length+·) := by
  intro i st hs
  change (pre ++ atOffset pre.length lib ++ post)[pre.length+i]?=some _
  have hi : i < lib.length := by
    by_contra! h
    simp [List.getElem?_eq_none h] at hs
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa [atOffset] using hi)]
  simp [atOffset,List.getElem?_map,hs]

theorem embedSmall (w r table : Stmt) (small wide : Program) : Embedded small
    (combined w r table small wide) (5+·) := by
  exact embedPart (header w r table small.length) small (atOffset (5+small.length) wide)

theorem embedWide (w r table : Stmt) (small wide : Program) : Embedded wide
    (combined w r table small wide) (5+small.length+·) := by
  have h : (header w r table small.length ++ atOffset 5 small).length=5+small.length := by
    rw [List.length_append]; change 5 + (List.map _ small).length=5+small.length; simp
  simpa only [h,List.append_nil,combined] using
    embedPart (header w r table small.length ++ atOffset 5 small) wide []

def need (l r : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨(l n U).word+(r n U).word, (l n U).cells+(r n U).cells, (l n U).depth+(r n U).depth⟩

theorem growPolynomial {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (params : List ℕ) :
    polyBound s k params ≤ polyBound s' k' params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right this hk)

theorem doublePolynomial (s s' k : ℕ) (params : List ℕ) :
    2 ^ s' * polyBound s k params = polyBound (s' + s) k params := by
  simp only [polyBound, pow_add, mul_assoc]

theorem sumPolynomial {a b s s' k k' : ℕ} {params : List ℕ} (ha : a ≤ polyBound s k params)
    (hb : b ≤ polyBound s' k' params) : a + b ≤ polyBound (1 + (s + s')) (k + k') params := by
  have ha' := ha.trans (growPolynomial (Nat.le_add_right s s') (Nat.le_add_right k k') params)
  have hb' := hb.trans (growPolynomial (Nat.le_add_left s' s) (Nat.le_add_left k' k) params)
  rw [← doublePolynomial]
  omega

theorem okSmaller {r r' : Need} {lim : Limits} {fr fr' d d' : ℕ} (h : r.Ok lim fr d)
    (hw : r'.word ≤ r.word) (hc : fr' + r'.cells ≤ fr + r.cells)
    (hd : d' + r'.depth ≤ d + r.depth) : r'.Ok lim fr' d' :=
  ⟨le_trans (by exact_mod_cast hw) h.word, hc.trans h.cells, h.space, hd.trans h.depth⟩

theorem poly {l r : ℕ → ℕ → Need} (hl : PolyNeed l) (hr : PolyNeed r) : PolyNeed (need l r) := by
  obtain ⟨s,k,al⟩ := hl
  obtain ⟨s',k',ar⟩ := hr
  refine ⟨1+(s+s'),k+k',?_⟩
  intro n U
  obtain ⟨lw,lc,ld⟩ := al n U
  obtain ⟨rw,rc,rd⟩ := ar n U
  exact ⟨sumPolynomial lw rw,sumPolynomial lc rc,sumPolynomial ld rd⟩

/-- Closure of the small-slack power bound under addition. The underlying
estimate is Wang's `Submission.ThreeSum.StageBounds.PowerBound.add_same`. -/
private theorem occupancyBudgetAdd {f g : ℕ → ℕ} {a : ℝ}
    (hf : PowerBound f a) (hg : PowerBound g a) :
    PowerBound (fun n => f n+g n) a := by
  intro d hd
  filter_upwards [hf (d/2) (by linarith), hg (d/2) (by linarith),
    (PowerBound.const 2) (d/2) (by linarith), eventually_ge_atTop (1:ℕ)] with n hfn hgn htwo hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  simp only [zero_add,Nat.cast_ofNat] at htwo
  rw [Nat.cast_add]
  calc
    _ ≤ 2*(n:ℝ)^(a+d/2) := by linarith
    _ ≤ (n:ℝ)^(d/2)*(n:ℝ)^(a+d/2) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hnR.le _)
    _ = (n:ℝ)^(a+d) := by rw [← Real.rpow_add hnR]; congr 1; ring

private theorem unitRate : PowerBound (fun n : ℕ => n) 1 := by
  intro d hd
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hnR (show (1 : ℝ) ≤ 1+d by linarith))

theorem budget {T₁ T₂ : ℕ → ℕ} {a b : ℝ}
    (h₁ : PowerBound T₁ a) (h₂ : PowerBound T₂ b) (ha : 1≤a) :
    PowerBound (fun n => 100*n+T₁ n+T₂ n+180) (max a b) := by
  let c := max a b
  have hac : a≤c := le_max_left .. 
  have hbc : b≤c := le_max_right ..
  have linear : PowerBound (fun n : ℕ => 100*n) c := by
    have h := PowerBound.mul (PowerBound.const 100) unitRate
    exact (show PowerBound (fun n : ℕ => 100*n) 1 by simpa using h).mono_exponent (ha.trans hac)
  exact occupancyBudgetAdd (occupancyBudgetAdd (occupancyBudgetAdd linear (h₁.mono_exponent hac)) (h₂.mono_exponent hbc))
    ((PowerBound.const 180).mono_exponent (le_trans (by linarith : (0:ℝ)≤a) hac))

theorem dispatch {P : Program} {lim : Limits} {entry low high scan depth : ℕ}
    (main : P[entry]?=some (jump low high scan))
    (chk : P[scan]?=some WideMagnitudeScan.body) (μ : ℕ → ℤ)
    (src n params fields dst tLow tHigh : ℕ) (R : ℤ → (ℕ → ℤ) → Prop)
    (hs : src+n≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (one : (1:ℤ)≤lim.word) (hd : depth<lim.depth)
    (lowOK : WideMagnitudeScan.bit μ src n n=0 →
      Meets lim P low (depth+1) [src,n,params,fields,dst] μ tLow R)
    (highOK : WideMagnitudeScan.bit μ src n n=1 →
      Meets lim P high (depth+1) [src,n,params,fields,dst] μ tHigh R) :
    Meets lim P entry depth [src,n,params,fields,dst] μ (100*n+tLow+tHigh+180) R := by
  apply Meets.of_body main
  unfold jump
  have scanRun := WideMagnitudeScan.meets (depth:=depth+1) chk μ src n hs hw one
  have cases := (WideMagnitudeScan.bit_spec μ src n n).1
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen scanRun ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro ans ν ⟨val,mem⟩; try with_unfolding_none refine Ends.skip ?_)
  subst ans
  subst ν
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.iteIffThen ((0:ℤ)<WideMagnitudeScan.bit μ src n n) (fun yes => ?_) (fun no => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
  · have selected := highOK (by omega)
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.callToThen selected ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro value out ok; try with_unfolding_none refine Ends.skip ?_)
    exact ok
  · have selected := lowOK (by omega)
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.callToThen selected ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro value out ok; try with_unfolding_none refine Ends.skip ?_)
    exact ok

end ThreeSumFuture.WideDispatch

open Light ThreeSum StageBounds Filter
open ThreeSum.LightWeightedGlobalFastProgramProof (Receipt scanFree)

theorem solution : ∀ (κ : ℕ) (wrapper report : Stmt),
      ∃ (m b p K cutoff : ℕ) (P : Program) (need : ℕ → ℕ → Need) (time : ℕ → ℕ) (a : ℝ),
        0<m ∧ 1<WeightedGlobalCoverScale.outputSize m ∧ 1<b ∧ p.Prime ∧ PolyNeed need ∧
        1≤a ∧ a<((1.920279408184 : ℚ) : ℝ) ∧ PowerBound time a ∧
        (∀ n U, 5+(U+1)^2≤(need n U).word ∧ 1+6*n≤(need n U).cells ∧ 2≤(need n U).depth) ∧
        P[0]?=some wrapper ∧ P[1]?=some report ∧ P[2]?=some (LightArgumentTable.stores 0 4) ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff≤n → 0<n → src+n≤free → Seg mem src (List.ofFn x) →
          (∀ i, |x i|≤((n^κ : ℕ):ℤ)) →
          ∀ c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i<ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          let fields := scanFree M b p K κ n free
          let dst := fields+6
          let par := ColorParameters.parameter hi
          let xs := ColorClassLists.classList par x 0 1
          let ys := ColorClassLists.classList par x 1 1
          let zs := ColorClassLists.classList par x 2 (-1)
          Kept initialized input fields → Seg input fields (ColorParameters.fields par) →
          ∀ depth, (need n (n^κ)).Ok lim dst depth →
          Meets lim P 3 (depth+1)
            [src,n,LightWeightedGlobalGlobalPrelude.params free,fields,dst] input (time n)
            (fun len out => len=(zs.length:ℤ) ∧ Kept input out fields ∧
              ∀ j : Fin zs.length, out (dst+1+4*n+j.val)=zs.get j ∧
                (out (dst+1+5*n+j.val)=0 ∨ out (dst+1+5*n+j.val)=1) ∧
                (out (dst+1+5*n+j.val)=1 ↔
                  ThreeSumFuture.GroupedMomentReport.pairHit xs ys (zs.get j))) := by
  intro κ wrapper report
  obtain ⟨m,b,p,K,cutoff,wide,W,T,a,hm,hM,hb,prime,wp,a1,aTop,wt,we,_,_,_,wideRun⟩ :=
    ThreeSumFuture.wide_colored_occupancy_1920279408184 κ wrapper report
  obtain ⟨small,S,Td,sp,st,se,_,_,_,smallRun⟩ :=
    ThreeSumFuture.light_colored_dense_occupancy wrapper report
  let table := LightArgumentTable.stores 0 4
  let P := ThreeSumFuture.WideDispatch.combined wrapper report table small wide
  let needs := ThreeSumFuture.WideDispatch.need S W
  refine ⟨m,b,p,K,cutoff,P,needs,fun n => 100*n+Td n+T n+180,max (8/5) a,
    hm,hM,hb,prime,ThreeSumFuture.WideDispatch.poly sp wp,
    le_trans (by norm_num : (1:ℝ)≤8/5) (le_max_left ..),max_lt (by norm_num) aTop,
    ThreeSumFuture.WideDispatch.budget st wt (by norm_num),?_,rfl,rfl,rfl,?_⟩
  · intro n U
    obtain ⟨ws,cs,ds⟩ := se n U
    dsimp only [needs,ThreeSumFuture.WideDispatch.need]
    exact ⟨by omega,by omega,by omega⟩
  dsimp only
  intro inst lim n src free x mem cutoffOK hn hsrc original mag c hc initialized receipt i hi input kept fields depth room
  let M := WeightedGlobalCoverScale.outputSize m
  let f := scanFree M b p K κ n free
  let params := LightWeightedGlobalGlobalPrelude.params free
  let dst := f+6
  change (needs n (n^κ)).Ok lim dst depth at room
  have gap : free+33≤f := by
    unfold f scanFree LightWeightedGlobalGlobalPrelude.finish LightWeightedGlobalGlobalPrelude.backend
    omega
  have hp : params<f := by unfold params LightWeightedGlobalGlobalPrelude.params; omega
  have scales := receipt.2.2.1
  have initialKeep := receipt.2.2.2.2
  have bits₀ : initialized params=(n.log2:ℤ) := by
    have h := scales 0 (by simp [LightScales.values])
    simpa only [params,LightScales.values,Scales.inputBits,Nat.add_zero,List.getElem_cons_zero] using h
  have bits : input params=(n.log2:ℤ) := (kept _ hp).trans bits₀
  have read : Seg input src (List.ofFn x) := by
    intro j hj
    have jn : j<n := by simpa using hj
    exact (kept (src+j) (by change src+j<f; omega)).trans
      ((initialKeep (src+j) (by omega)).trans (original j hj))
  have value (j : Fin n) : input (src+j.val)=x j := by
    simpa using (read j.val (by simp))
  have detected : ThreeSumFuture.WideMagnitudeScan.bit input src n n=1 ↔
      ∃ j : Fin n, (n:ℤ) < |x j| := by
    rw [(ThreeSumFuture.WideMagnitudeScan.bit_spec input src n n).2]
    constructor
    · rintro ⟨j,hj,v⟩
      exact ⟨⟨j,hj⟩,by simpa only [value ⟨j,hj⟩] using v⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,j.isLt,by rwa [value]⟩
  obtain ⟨_,_,sd⟩ := se n (n^κ)
  obtain ⟨_,_,wd⟩ := we n (n^κ)
  have smallRoom : (S n (n^κ)).Ok lim dst (depth+1) :=
    ThreeSumFuture.WideDispatch.okSmaller room (by dsimp [needs,ThreeSumFuture.WideDispatch.need]; omega)
      (by dsimp [dst,needs,ThreeSumFuture.WideDispatch.need]; omega)
      (by dsimp [needs,ThreeSumFuture.WideDispatch.need]; omega)
  have bigRoom : (W n (n^κ)).Ok lim dst (depth+1) :=
    ThreeSumFuture.WideDispatch.okSmaller room (by dsimp [needs,ThreeSumFuture.WideDispatch.need]; omega)
      (by dsimp [dst,needs,ThreeSumFuture.WideDispatch.need]; omega)
      (by dsimp [needs,ThreeSumFuture.WideDispatch.need]; omega)
  have space := smallRoom.cells
  have stack := smallRoom.depth
  apply ThreeSumFuture.WideDispatch.dispatch (P:=P) (low:=8) (high:=5+small.length+3)
    (scan:=4) rfl rfl input src n params f dst (Td n) (T n) _
    (by change f+6+(S n (n^κ)).cells≤lim.space at space; omega) room.space
    (by have := room.space; dsimp [dst] at space; omega) (by omega)
  · intro z
    have bound (j : Fin n) : |x j|≤(n:ℤ) := by
      by_contra! large
      have e := detected.mpr ⟨j,large⟩
      omega
    exact ThreeSumFuture.DenseLibraryLifts.meets
      (smallRun x (ColorParameters.parameter hi) input src params f dst (depth+1) (n^κ)
        read bits fields bound (by omega) hp rfl smallRoom)
      (ThreeSumFuture.WideDispatch.embedSmall wrapper report table small wide)
  · intro z
    exact ThreeSumFuture.DenseLibraryLifts.meets
      (wideRun x mem cutoffOK hn hsrc original mag (detected.mp z) c hc initialized
        receipt i hi input kept fields (depth+1) bigRoom)
      (ThreeSumFuture.WideDispatch.embedWide wrapper report table small wide)
