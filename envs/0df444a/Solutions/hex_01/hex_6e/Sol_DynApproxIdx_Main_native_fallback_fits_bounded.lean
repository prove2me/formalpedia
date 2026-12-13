-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_fits_bounded
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:21:00.588218+00:00
-- url     : https://prove2.me/submissions/767b16c4-f9a5-4fa1-a058-c36ecff945ae

import Definitions.hex_6b.hex_a1.Def_DynApproxIdx_Main_NativeFallbackFitsBounded

open DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackFitsBounded
open DynApproxIdx.Main.NativeFallbackFits (fallbackWidth)
open DynApproxIdx.Main.NativeCommitRejectedEdit (Width)
open DynApproxIdx.Main.NativeRejectedHardQuery (Width)
open DynApproxIdx.Main.RangeTree.RAM (cap)


theorem foldMaxGe (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ v∈l,v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,List.mem_cons,forall_eq_or_imp]
    obtain ⟨h1,h2⟩:=ih (max a x)
    exact ⟨le_trans (le_max_left _ _) h1,le_trans (le_max_right _ _) h1,h2⟩

theorem wordLe (σ : List DynApproxIdx.Main.Op) (o : DynApproxIdx.Main.Op) (ho : o∈σ) (v : ℕ) (hv : v∈o.words) :
    v ≤ maxWord σ :=
  (foldMaxGe _ 0).2 v (List.mem_flatMap.mpr ⟨o,ho,hv⟩)

theorem lenLe (k : ℕ) (σ : List DynApproxIdx.Main.Op) (j : ℕ) (hj : j ≤ σ.length) :
    (textAt σ j).length ≤ maxLen k σ :=
  (foldMaxGe _ _).2 _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

theorem lenBase (k : ℕ) (σ : List DynApproxIdx.Main.Op) : 2^k ≤ maxLen k σ := (foldMaxGe _ _).1

theorem validAt (σ : List DynApproxIdx.Main.Op) (T : List ℕ) (h : ValidFrom T σ) (i : ℕ) (o : DynApproxIdx.Main.Op)
    (ho : σ[i]?=some o) : o.Valid ((σ.take i).foldl (fun T o=>o.apply T) T) := by
  induction σ generalizing T i with
  | nil => simp at ho
  | cons x σ ih =>
    cases i with
    | zero => simp at ho;subst ho;exact h.1
    | succ i => simp only [List.take_succ_cons,List.foldl_cons];exact ih _ h.2 i (by simpa using ho)

theorem lettersLe (B : ℕ) (σ' : List DynApproxIdx.Main.Op) (T : List ℕ) (hT : ∀ a∈T,a ≤ B)
    (hw : ∀ o∈σ',∀ v∈o.words,v ≤ B) : ∀ a∈σ'.foldl (fun T o=>o.apply T) T,a ≤ B := by
  induction σ' generalizing T with
  | nil => simpa using hT
  | cons o σ' ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun o' h=>hw o' (List.mem_cons_of_mem _ h))
    intro a ha
    cases o with
    | ins i x =>
      simp only [DynApproxIdx.Main.Op.apply,List.mem_append,List.mem_cons] at ha
      rcases ha with h|h|h
      · exact hT a (List.mem_of_mem_take h)
      · subst h;exact hw _ (List.mem_cons_self) a (by simp [DynApproxIdx.Main.Op.words])
      · exact hT a (List.mem_of_mem_drop h)
    | del i => exact hT a (List.mem_of_mem_eraseIdx ha)
    | qry κ P => exact hT a ha

theorem solution : NativeFallbackFitsBounded.Spec := by
  intro k s σ w d hk restricted dW hw i o hσ
  obtain ⟨valid,pow,lenS,_,_⟩:=restricted
  have hi : i < σ.length := (List.getElem?_eq_some_iff.mp hσ).1
  have oMem : o∈σ := List.mem_of_getElem? hσ
  have base : 2^k ≤ maxLen k σ := lenBase k σ
  have kSmall : k ≤ maxLen k σ := by
    have hpow : k < 2^k := Nat.lt_two_pow_self
    omega
  set sc:=s+maxLen k σ+maxWord σ with hsc
  have cap1 : sc+3 ≤ cap sc := by
    unfold cap;exact Nat.le_self_pow (by norm_num) _
  have cap2 : (sc+3)^2 ≤ cap sc := by
    unfold cap;exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have kS : k < s := lt_of_lt_of_le (Nat.lt_two_pow_self) pow
  have clogPos : 1 ≤ Nat.clog 2 (sc+3) := Nat.clog_pos (by norm_num) (by omega)
  have wAt (x : ℕ) (hx : x ≤ fallbackWidth) : x*Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (hx.trans dW)) hw
  have fw8 : 8 ≤ fallbackWidth := by unfold fallbackWidth;omega
  have hrun : 8*(NativeRunRejectedEdit.program.degree+1) ≤ fallbackWidth := by
    unfold NativeFallbackFits.fallbackWidth; omega
  have hinterrupt : 8*(FixedScaleDispatch.increment.degree+1) ≤ fallbackWidth := by
    unfold NativeFallbackFits.fallbackWidth; omega
  have hgate : 8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1) ≤ fallbackWidth := by
    unfold NativeFallbackFits.fallbackWidth; omega
  have hquery : 8*((NativeFallbackQueryHandler.program NativeFallbackEditFrame.base).degree+1) ≤ fallbackWidth := by
    unfold NativeFallbackFits.fallbackWidth; omega
  have hwidthCommit : NativeCommitRejectedEdit.Width sc w :=
    ⟨wAt _ hrun, wAt _ hinterrupt⟩
  have hwidthHard : NativeRejectedHardQuery.Width sc w NativeFallbackEditFrame.base := by
    refine ⟨?_, wAt _ hgate, wAt _ hquery, wAt _ hinterrupt⟩
    have h := wAt 8 fw8
    omega
  refine {
    index := ⟨hσ, hi, ?_⟩
    valid := validAt σ [] valid i o hσ
    lengths := ⟨?_, ?_, ?_⟩
    letters := ?_
    query := ?_
    threshold := ⟨?_, ?_⟩
    width := ⟨hwidthCommit, by nlinarith [wAt 8 fw8, clogPos], wAt _ hgate, hwidthHard⟩
  }
  · nlinarith
  · have := lenLe k σ i (by omega); change (textAt σ i).length < _; omega
  · have := lenLe k σ (i+1) (by omega); change (textAt σ (i+1)).length < _; omega
  · have := lenLe k σ (i+1) (by omega); change (textAt σ (i+1)).length+1 < _; omega
  · intro a ha
    have := lettersLe (maxWord σ) (σ.take (i+1)) [] (by simp)
      (fun o' h v hv => wordLe σ o' (List.mem_of_mem_take h) v hv) a ha
    omega
  · intro κ P ho
    subst ho
    have hl : P.length ≤ maxWord σ := wordLe σ _ oMem _ (by simp [DynApproxIdx.Main.Op.words])
    constructor
    · intro j hj
      have := wordLe σ _ oMem j (by simp [DynApproxIdx.Main.Op.words, hj])
      omega
    constructor
    · unfold NativeApproximatePath.paths
      split
      · have h3 : 3^k ≤ s*s := by
          calc 3^k ≤ 4^k := Nat.pow_le_pow_left (by norm_num) k
            _ = 2^k*2^k := by rw [←Nat.mul_pow]
            _ ≤ s*s := Nat.mul_le_mul pow pow
        nlinarith
      · omega
    · intro hshort
      have hlen := lenLe k σ i (by omega)
      change P.length < maxLen k σ+k+1
      omega
  · omega
  · omega
