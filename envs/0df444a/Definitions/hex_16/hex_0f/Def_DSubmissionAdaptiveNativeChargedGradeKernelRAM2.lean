-- Prove2me | Definitions.hex_16.hex_0f.Def_DSubmissionAdaptiveNativeChargedGradeKernelRAM2
-- name    : DSubmissionAdaptiveNativeChargedGradeKernelRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:09:57.256131+00:00
-- url     : https://prove2.me/theorems/160fd673-8448-5897-9ecb-840f085c5231
-- title:
--   D module Submission.AdaptiveNative.ChargedGradeKernelRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3a.hex_3b.Def_DSubmissionAdaptiveNativeEmittedGradeBankRAM2
import Definitions.hex_25.hex_6e.Def_DSubmissionAdaptiveNativeChargedFrameNumericKernel2
import Definitions.hex_7a.hex_79.Def_DSubmissionAdaptiveNativeLinearFreeCoverPencil2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Apply the charged-bank coefficients to the physical query kernel

The source and destination members of a charged rectangle are both indexed
by its compiled member tape. Injectivity lets us reindex over ambient
labels without changing the incidence multiplicities. -/

namespace AdaptiveDFT.ChargedGradeKernelRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Data)
open ChargedPreparedPlanRAM (Ranks half geometry queries)
open ChargedFrameKernel (aux bundle)
open PairedWalshProduct (Address PackedHalf)
open ChargedBundleSemantics (scalar)
open RectangleBankAccumulationRAM (cell)
open RectangleCallbackLedgerRAM (AtWidth)
open EmittedGradeBankRAM (chargedFragment lane)
open LinearFreeCoverPencil (chargedValue chargedValue_read normalization occurs)
noncomputable section

local instance (M : Tape ℕ) (l : ℕ) : Decidable (occurs M l) :=
  Classical.propDecidable _

abbrev Words (L a m f : ℕ) := Address (PackedHalf m (aux L a) f)
abbrev Labels (L a : ℕ) := Fin ((a+2)^L)
def V (L a m f : ℕ) := 2^(2*(m+aux L a)*f)

theorem dim (L a : ℕ) : aux L a+1=L*a+2 := by rfl

theorem volume (L a m f : ℕ) : V L a m f=2^(f*(2*half L a m)) := by
  unfold V half
  congr 1
  rw [show aux L a=L*a+1 from rfl]
  ring

def address (L a m f : ℕ) : Words L a m f ≃ Fin (V L a m f) := PackedWalshGauge.address m (aux L a) f

def sourceAction {L a m f : ℕ} (ha : Even a) (R : Ranks.T) (U : Data) (target : Labels L a)
    (r : ℕ) (y : Words L a m f) (source : Labels L a) : ℂ :=
  ∑ j : Fin m,
    let z := (R.look j.val (Tape.empty _)).look r 0
    if z=0 then 0 else
      ∑ x : Words L a m f,
        bundle ha (ChargedFrameWordsRAM.anchors a L source.val) (ChargedFrameWordsRAM.anchors a L target.val) j y x *
          scalar U source.val z (address L a m f x).val

/-- The bank pencil includes the common factor `normalization`. The
action multiplying a bank coefficient uses the matching unnormalized entry. -/
def applyCoefficients {L a m f : ℕ} (ha : Even a) (R : Ranks.T) (U : Data) (target : Labels L a)
    (r : ℕ) (y : Words L a m f) (coef : Labels L a → ℂ) : ℂ :=
  ∑ x, coef x*((2:ℂ)^((L*a+2)*f)*sourceAction ha R U target r y x)

theorem subtypes_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (hp : Function.Injective p) (g : B → ℂ) :
    (∑ i, g (p i))=∑ x, if ∃ i, p i=x then g x else 0 := by
  classical
  rw [←sum_filter]
  have he : (univ : Finset A).image p = (univ : Finset B).filter (fun x => ∃ i, p i=x) := by
    ext i
    simp only [mem_image,mem_filter,mem_univ,true_and]
  rw [←he,sum_image (fun i _ j _ h => hp h)]

theorem lane_look (h : Handler ChildPort) (U : Data) (M : Tape ℕ)
    (C : PreparedGradeBoundaryRAM.Rect.T) (l r x : ℕ)
    (hm : Function.Injective (fun i : Fin M.len => M.look i.val 0)) :
    lane h U l r x (C,M) =
      if ho : occurs M l then cell (PreparedGradeBoundaryRAM.rectangle.run h (C,U)).val
        ho.choose.val r x else 0 := by
  classical
  unfold lane
  rw [sum_range]
  by_cases e : occurs M l
  · rw [dif_pos e,sum_eq_single e.choose]
    · rw [if_pos e.choose_spec.symm]
    · intro b _ hb
      exact if_neg fun h => hb (hm (h.symm.trans e.choose_spec.symm))
    · simp
  · rw [dif_neg e]
    exact sum_eq_zero fun i _ => if_neg fun h => e ⟨i,h.symm⟩

/-- A charged fragment contributes the real queries weighted by its
actual cached scalar, with both member lists indexed by ambient labels. -/
theorem rectangle (L a m f B s : ℕ) (ha : Even a)
    (i : Fin (LinearChargedDescriptorsRAM.total (a+2) L s)) (hs : s<L/2+1)
    (R : Ranks.T) (h : Handler ChildPort) (U : Data) (target : Labels L a)
    (r : Fin B) (hr : ∀ j : Fin m,r.val<(R.look j.val (Tape.empty _)).len)
    (y : Words L a m f) (price cap : ℕ) (hf : 0 < f)
    (hc : AtWidth h (f*(2*(L*a+2))) price cap) (hm : 0 < m) (srcRows : ℕ)
    (hcap : (LinearChargedDescriptorsRAM.members (a+2) L s i.val).len+B+V L a m f+m+4≤cap)
    (hFit : ∀ j < m,
      ChargedRectangleQueriesRAM.IndexFits f (V L a m f) srcRows cap
        (ChargedPreparedPlanRAM.queryAt
          (geometry L a m f ha (LinearChargedDescriptorsRAM.members (a+2) L s i.val)) R j)) :
    lane h U target.val r.val (address L a m f y).val (chargedFragment L a m f B (V L a m f) s i.val ha R) =
      applyCoefficients ha R U target r.val y (fun x => chargedValue L a m f x.val target.val s i) := by
  classical
  let M := LinearChargedDescriptorsRAM.members (a+2) L s i.val
  let G := geometry L a m f ha M
  let N := (2:ℂ)^((L*a+2)*f)
  let w := LinearChargedCoefficientsRAM.coeff L s
  let coef : Labels L a → ℂ := fun x => chargedValue L a m f x.val target.val s i
  let F := chargedFragment L a m f B (V L a m f) s i.val ha R
  have hM : Function.Injective (fun i : Fin M.len => M.look i.val 0) :=
    LinearFreeCoverPencil.charged_members_injective (a+2) L s (by omega) i
  let p (l : Fin M.len) : Labels L a := ⟨M.look l.val 0,ChargedFrameWordsRAM.members_bounded a L s i.val l.val l.isLt⟩
  have hp : Function.Injective p := fun _ _ he => hM (congrArg Fin.val he)
  have ho (x : Labels L a) : occurs M x.val ↔ ∃ l, p l=x := by
    constructor <;> rintro ⟨l,hl⟩
    · exact ⟨l,Fin.ext hl⟩
    · exact ⟨l,congrArg Fin.val hl⟩
  have hCoef (x : Labels L a) :
      coef x=if occurs M x.val ∧ occurs M target.val then N⁻¹*w else 0 :=
    chargedValue_read ha m f x.val target.val s hs i
  have hNorm : N≠0 := pow_ne_zero _ (by norm_num)
  change lane h U target.val r.val (address L a m f y).val (F.1,M) =
      ∑ x, coef x*(N*sourceAction ha R U target r.val y x)
  rw [lane_look h U M F.1 _ _ _ hM]
  by_cases ht : occurs M target.val
  · rw [dif_pos ht]
    let u : Fin M.len := ht.choose
    have hu : M.look u.val 0=target.val := ht.choose_spec
    let weight := w/(2:ℂ)^((aux L a+1)*f)
    let Q := queries G R
    let C := ChargedRectangleBoundaryRAM.plan M.len B (V L a m f) weight G.2.2 Q
    have hWeight : weight=N⁻¹*w := by
      unfold weight N
      rw [dim,div_eq_mul_inv,mul_comm]
    have hW := ChargedPreparedPlanRAM.local_labels L a m f ha M B (V L a m f) weight R hm
    have hArg : F.1=(0,C,FreeRectangleBoundaryRAM.Plan.blank) := by
      change (0,ChargedPreparedPlanRAM.plan G B (V L a m f) (N⁻¹*w) R,FreeRectangleBoundaryRAM.Plan.blank)=_
      rw [←hWeight]
      change (0,ChargedRectangleBoundaryRAM.plan (G.2.1.look 0 (Tape.empty _)).len B (V L a m f) weight G.2.2 Q,
        FreeRectangleBoundaryRAM.Plan.blank)=_
      change (G.2.1.look 0 (Tape.empty _)).len=M.len at hW
      rw [hW]
    have hValue := ChargedFrameNumericKernel.rectangle_value ha M R h U B u r hr y w price cap hf hc
    have hV : V L a m f=2^(f*(2*half L a m)) := volume L a m f
    have hFits (j : ℕ) (hj : j<Q.len) :
        ChargedRectangleQueriesRAM.Fits h f (V L a m f) srcRows cap U (ChargedRectangleQueriesRAM.atQuery Q j) := by
      have hj' : j < m := hj
      rw [show ChargedRectangleQueriesRAM.atQuery Q j=ChargedPreparedPlanRAM.queryAt G R j from
        ChargedPreparedPlanRAM.query_read G R B (V L a m f) weight hj']
      have hf' := hFit j hj'
      refine ⟨hf',?_⟩
      apply (RectangleCallbackLedgerRAM.Charged.query h f (V L a m f) U _ price cap hf'.flags_nonempty ?_).1
      intro _
      unfold RectangleCallbackLedgerRAM.Charged.width
      rw [ChargedPlanSemantics.selectedCount ha M R ⟨j,hj'⟩]
      exact hc
    have hRun := ChargedRectangleBoundaryRAM.execute_ok h f M.len B (V L a m f) srcRows cap weight G.2.2 Q U
      (show M.len+B+V L a m f+Q.len+4≤cap from hcap) hFits
    have hEval := (PreparedGradeBoundaryRAM.charged_branch_ok h C FreeRectangleBoundaryRAM.Plan.blank U _ _ cap hRun).result
    rw [hArg,hEval]
    rw [congrArg (fun V' => cell (ChargedRectangleBoundaryRAM.image h f M.len B V' weight G.2.2 Q U)
      u.val r.val (address L a m f y).val) hV]
    change cell (ChargedRectangleBoundaryRAM.image h f M.len B (2^(f*(2*half L a m)))
      (w/(2:ℂ)^((aux L a+1)*f)) G.2.2 (queries G R) U)
        u.val r.val (PackedWalshGauge.address m (aux L a) f y).val = _
    unfold cell
    dsimp only at hValue
    rw [hValue]
    have hturn (j : Fin m) :
        (let z := (R.look j.val (Tape.empty _)).look r.val 0
         if z=0 then 0 else ∑ l : Fin M.len, ∑ x : Words L a m f,
          bundle ha (ChargedFrameWordsRAM.anchors a L (M.look l.val 0)) (ChargedFrameWordsRAM.anchors a L target.val)
            j y x*scalar U (M.look l.val 0) z (PackedWalshGauge.address m (aux L a) f x).val) =
        ∑ l : Fin M.len,
          let z := (R.look j.val (Tape.empty _)).look r.val 0
          if z=0 then 0 else ∑ x : Words L a m f,
          bundle ha (ChargedFrameWordsRAM.anchors a L (M.look l.val 0)) (ChargedFrameWordsRAM.anchors a L target.val)
            j y x*scalar U (M.look l.val 0) z (PackedWalshGauge.address m (aux L a) f x).val := by
      dsimp only
      split <;> first | rfl | simp only [sum_const_zero]
    rw [hu]
    simp_rw [hturn]
    rw [sum_comm]
    change w*(∑ l, sourceAction ha R U target r.val y (p l))=_
    rw [mul_sum,subtypes_sum p hp (fun x => w*sourceAction ha R U target r.val y x)]
    apply sum_congr rfl
    intro x _
    rw [hCoef]
    by_cases hx : occurs M x.val
    · rw [if_pos ((ho x).mp hx),if_pos (show occurs M x.val ∧ occurs M target.val from ⟨hx,ht⟩)]
      field_simp
    · rw [if_neg (show ¬∃ l, p l=x from fun h => hx ((ho x).mpr h)),
        if_neg (show ¬(occurs M x.val ∧ occurs M target.val) from fun h => hx h.1),zero_mul]
  · rw [dif_neg ht]
    symm
    apply sum_eq_zero
    intro x _
    rw [hCoef,if_neg (fun h => ht h.2),zero_mul]

end
end AdaptiveDFT.ChargedGradeKernelRAM


