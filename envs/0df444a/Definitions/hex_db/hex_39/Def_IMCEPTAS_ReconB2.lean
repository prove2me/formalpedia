-- Prove2me | Definitions.hex_db.hex_39.Def_IMCEPTAS_ReconB2
-- name    : IMCEPTAS_ReconB2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:03:36.703767+00:00
-- url     : https://prove2.me/theorems/db39d1b6-91f5-53bf-8fe6-546b4f6e902f
-- title:
--   EPTAS for interval Max-Cut: reconstruction IIb (evaluation)
-- statement:
--   Reconstruction for the program of Theorem 1.1, part 2b. It specifies the procedure that evaluates one candidate vector of own-group counts of a cell against its table entry, for both leaf and non-leaf cells. Such a vector exists for every finite entry by the table recurrence (Lemma 5.2).
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_12.hex_b9.Def_IMCEPTAS_ReconB1

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

set_option maxHeartbeats 1100000 in
theorem nl_run (P : Program) (hSum : P[iSum]? = some bodySum) (hH : SpecHornerG P)
    (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (m : ℕ → ℤ) (C : ℕ) (w : Fin n → ℕ)
    (z : ℤ) (t : ℕ) (σ : State)
    (hok : Ok lim n K b p q d0) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hsm : StructMem m n K S p q) (htm : TablesMem m n K b S (gam p q))
    (hlm : ListsMem m n K b S C)
    (hC1 : 1 ≤ C) (hnl : 2 * C < K) (hinv : InvW S (gam p q) m w) (ht : t ≤ n)
    (hd : d < lim.depth)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p)
    (h4 : σ.loc 4 = q) (h6 : σ.loc 6 = z) (h7 : σ.loc 7 = t) (h8 : σ.loc 8 = (ysize S C w : ℤ))
    (h9 : σ.loc 9 = Loc S C w w) (h10 : σ.loc 10 = 0) (h25 : σ.loc 25 = ((2 * C : ℕ) : ℤ))
    (hm : σ.mem = m) :
    Ends lim P d stmtNL σ (900 * (n + 1) + 500) (fun σ' =>
      (∀ a, a ≠ cb n K 7 + 2 * C → a ≠ cb n K 7 + 2 * C + 1 → σ'.mem a = m a) ∧
      ((σ'.loc 0 = 1 ∧ GoodM S (gam p q) K C w z t σ'.mem) ∨
       (σ'.loc 0 = 0 ∧ ¬ Good S (gam p q) C w z t))) := by
  set γ := gam p q with hγ
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hMn := F3.bigM_ge n
  have hCK : C < K := by omega
  have hcell : IsCell n C := ⟨hC1, by omega⟩
  have hnleaf : ¬ IsLeaf n C := by rw [leaf_iff C hcell]; omega
  obtain ⟨hOwn, hRec, hlo, hlr, hNL⟩ := hlm
  obtain ⟨hR0, hR1, hO0, hO1, hl2, hl3, hl4, hl5⟩ := hNL hnleaf
  have hwd := okW hok
  have hsS := okS hok
  obtain ⟨-, hvw, hvs, hlw, hlsp, -, hspw⟩ := okB hok
  have hw : ∀ g ∈ groups S, w g ∈ Dset S γ g := fun g hg => (hinv g hg).2.2
  have hwn : ∀ g ∈ groups S, w g ≤ n := fun g hg =>
    (mem_Dset_le S γ g _ (hw g hg)).trans (gsize_le S g)
  have hst : ∀ τ : State, τ.mem = m → StructMem τ.mem n K S p q := fun τ h => h ▸ hsm
  have hnr : ∀ C', 1 ≤ C' → C' < K → nRows S γ C' * (W S C' + 1) ≤ tableTotal S γ := by
    intro C' h1' h2'
    obtain ⟨a1, -, a3, -⟩ := htm C' h1' h2'
    omega
  have hdig : ∀ C', ∀ g ∈ recList S C', g ∈ groups S ∧ m (vb n 17 + g) = ddig S γ g (w g) ∧
      w g ∈ Dset S γ g := fun C' g hg => by
    have hgg := recent_groups S C' g ((mem_recList S C' g).1 hg)
    exact ⟨hgg, (hinv g hgg).2⟩
  have hprod : ∀ C', 1 ≤ C' → C' < K →
      ((recList S C').map (fun g => (Dset S γ g).card)).prod ≤ lim.space := by
    intro C' h1' h2'
    have := hnr C' h1' h2'
    have : nRows S γ C' ≤ nRows S γ C' * (W S C' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold nRows at *; omega
  have hgsz : ∀ C', ∀ g ∈ onList S C (C'), m (vb n 13 + g) = (gsize S g : ℤ) ∧
      0 ≤ (gsize S g : ℤ) ∧ (gsize S g : ℤ) ≤ n := fun C' g hg => by
    have hgg := old_groups S _ g (Finset.mem_sdiff.1 ((mem_onList S C C' g).1 hg)).1
    exact ⟨hsm.gsz g (groups_retained S g hgg), by positivity, by exact_mod_cast gsize_le S g⟩
  have hval : ∀ C', ∀ g ∈ onList S C (C'), m (vb n 16 + g) = (w g : ℤ) ∧
      0 ≤ (w g : ℤ) ∧ (w g : ℤ) ≤ n := fun C' g hg => by
    have hgg := old_groups S _ g (Finset.mem_sdiff.1 ((mem_onList S C C' g).1 hg)).1
    exact ⟨(hinv g hgg).1, by positivity, by exact_mod_cast hwn g hgg⟩
  have hdU : ∀ C', ((onList S C C').map (fun g => (gsize S g : ℤ))).sum = dU S C C' :=
    fun C' => sum_sort _ _
  have hdR : ∀ C', ((onList S C C').map (fun g => (w g : ℤ))).sum = dR S C C' w :=
    fun C' => sum_sort _ _
  have hr0n : (recList S (2 * C)).length ≤ n := sort_len _
  have hr1n : (recList S (2 * C + 1)).length ≤ n := sort_len _
  have ho0n : (onList S C (2 * C)).length ≤ n := sort_len _
  have ho1n : (onList S C (2 * C + 1)).length ≤ n := sort_len _
  unfold stmtNL

  refine setLb n K b 2 h0 h1 h2 (by norm_num) (hlw 2 (by norm_num)) (by simp) ?_
  refine ldB (lensB n K b + 2) (by simp) (hlsp 2 (by norm_num)) (by simp) ?_
  refine callH hH 20 (recList S (2 * C)) w hok hSb hθ (hst _ (by simp [hm])) (by simp [h0])
    (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4]) (by simp [hm, hl2])
    (hvw 20 (by norm_num)) (by simpa [hm] using hR0) (by have := hvs 20 (by norm_num); omega)
    (fun g hg => by simpa [hm] using hdig _ g hg) (hprod _ (by omega) (by omega)) hd
    (by simp <;> omega) ?_

  refine setLb n K b 3 (by simp [h0]) (by simp [h1]) (by simp [h2]) (by norm_num) (hlw 3 (by norm_num))
    (by simp <;> omega) ?_
  refine ldB (lensB n K b + 3) (by simp) (hlsp 3 (by norm_num)) (by simp <;> omega) ?_
  refine callH hH 21 (recList S (2 * C + 1)) w hok hSb hθ (hst _ (by simp [hm])) (by simp [h0])
    (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4]) (by simp [hm, hl3])
    (hvw 21 (by norm_num)) (by simpa [hm] using hR1) (by have := hvs 21 (by norm_num); omega)
    (fun g hg => by simpa [hm] using hdig _ g hg) (hprod _ (by omega) (by omega)) hd
    (by simp <;> omega) ?_

  refine setLb n K b 4 (by simp [h0]) (by simp [h1]) (by simp [h2]) (by norm_num) (hlw 4 (by norm_num))
    (by simp <;> omega) ?_
  refine ldB (lensB n K b + 4) (by simp) (hlsp 4 (by norm_num)) (by simp <;> omega) ?_
  refine callSum hSum n 22 13 (onList S C (2 * C)) (fun g => (gsize S g : ℤ)) (by simp [h0])
    (by simp [hm, hl4]) (hvw 22 (by norm_num)) (hvw 13 (by norm_num)) (by simpa [hm] using hO0)
    (by have := hvs 22 (by norm_num); omega) (hvs 13 (by norm_num))
    (fun g hg => by simpa [hm] using hgsz _ g hg) (hspw _ ho0n) hd
    (by simp <;> omega) ?_
  refine callSum hSum n 22 16 (onList S C (2 * C)) (fun g => (w g : ℤ)) (by simp [h0])
    (by simp [hm, hl4]) (hvw 22 (by norm_num)) (hvw 16 (by norm_num)) (by simpa [hm] using hO0)
    (by have := hvs 22 (by norm_num); omega) (hvs 16 (by norm_num))
    (fun g hg => by simpa [hm] using hval _ g hg) (hspw _ ho0n) hd
    (by simp <;> omega) ?_

  refine setLb n K b 5 (by simp [h0]) (by simp [h1]) (by simp [h2]) (by norm_num) (hlw 5 (by norm_num))
    (by simp <;> omega) ?_
  refine ldB (lensB n K b + 5) (by simp) (hlsp 5 (by norm_num))
    (by simp <;> omega) ?_
  refine callSum hSum n 23 13 (onList S C (2 * C + 1)) (fun g => (gsize S g : ℤ)) (by simp [h0])
    (by simp [hm, hl5]) (hvw 23 (by norm_num)) (hvw 13 (by norm_num)) (by simpa [hm] using hO1)
    (by have := hvs 23 (by norm_num); omega) (hvs 13 (by norm_num))
    (fun g hg => by simpa [hm] using hgsz _ g hg) (hspw _ ho1n) hd
    (by simp <;> omega) ?_
  refine callSum hSum n 23 16 (onList S C (2 * C + 1)) (fun g => (w g : ℤ)) (by simp [h0])
    (by simp [hm, hl5]) (hvw 23 (by norm_num)) (hvw 16 (by norm_num)) (by simpa [hm] using hO1)
    (by have := hvs 23 (by norm_num); omega) (hvs 16 (by norm_num))
    (fun g hg => by simpa [hm] using hval _ g hg) (hspw _ ho1n) hd
    (by simp <;> omega) ?_
  refine Ends.mono (nl2_run P lim d d0 n K b p q S m C w z t _ hok hSb hθ hsp hsm htm hC1 hnl hinv ht
    (by simp [h0]) (by simp [h1]) (by simp [h6]) (by simp [h7]) (by simp [h8]) (by simp [h9])
    (by simp [h10]) (by simp) (by simp) (by simp [hdU]) (by simp [hdR]) (by simp [hdU])
    (by simp [hdR]) (by simp [h25]) (by simp [hm])) (by simp <;> omega) (fun _ h => h)

def LeafC (n b : ℕ) : ℕ := 1000 * (n + 1) + 100 * (bigLam b + 1) ^ 2 + 500

set_option maxHeartbeats 1000000 in
theorem eval_run (P : Program) (hSum : P[iSum]? = some bodySum) (hLoc : SpecLocG P)
    (hH : SpecHornerG P)
    (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (m : ℕ → ℤ) (C : ℕ) (w : Fin n → ℕ)
    (z : ℤ) (t : ℕ)
    (hok : Ok lim n K b p q d0) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hDP : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hsm : StructMem m n K S p q) (htm : TablesMem m n K b S (gam p q))
    (hlm : ListsMem m n K b S C)
    (hC1 : 1 ≤ C) (hCK : C < K) (hinv : InvW S (gam p q) m w) (ht : t ≤ n)
    (hd : d < lim.depth) :
    Ends lim P d bodyEval ⟨frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)]), m⟩ (LeafC n b)
      (fun σ' => (∀ a, (2 * C + 1 < K → a ≠ cb n K 7 + 2 * C ∧ a ≠ cb n K 7 + 2 * C + 1) → σ'.mem a = m a) ∧
        ((σ'.loc 0 = 1 ∧ GoodM S (gam p q) K C w z t σ'.mem) ∨
         (σ'.loc 0 = 0 ∧ ¬ Good S (gam p q) C w z t))) := by
  set γ := gam p q with hγ
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hcell : IsCell n C := ⟨hC1, by omega⟩
  obtain ⟨hOwn, hRec, hlo, hlr, hNL⟩ := hlm
  have hwd := okW hok
  have hsS := okS hok
  obtain ⟨haw, hvw, hvs, -, -, -, hspw⟩ := okB hok
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hC0 : (0 : ℤ) ≤ (C : ℤ) := by positivity
  have h2Cw : 2 * (C : ℤ) ≤ lim.word := by
    have : 2 * C ≤ lim.space := by omega
    have : ((2 * C : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at this; linarith
  have hw : ∀ g ∈ groups S, w g ∈ Dset S γ g := fun g hg => (hinv g hg).2.2
  have hwn : ∀ g ∈ groups S, w g ≤ n := fun g hg =>
    (mem_Dset_le S γ g _ (hw g hg)).trans (gsize_le S g)
  have hon : (ownList S C).length ≤ n := sort_len _
  have hon' : (own S C).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hlam := hDP.hlam C hcell
  rw [hSb] at hlam
  have hsq : ((own S C).card + (recent S C).card + 1) ^ 2 ≤ (bigLam b + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have f0 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 0 = n := rfl
  have f1 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 1 = K := rfl
  have f2 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 2 = b := rfl
  have f3 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 3 = p := rfl
  have f4 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 4 = q := rfl
  have f5 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 5 = C := rfl
  have f6 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 6 = z := rfl
  have f7 : (frame (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)])) 7 = t := rfl
  unfold bodyEval LeafC
  refine setLb n K b 0 f0 f1 f2 (by norm_num) (haw _ (by unfold lensB upB; omega)) (by simp) ?_
  refine ldB (lensB n K b + 0) (by simp) (by unfold lensB upB; omega) (by simp) ?_
  refine callSum hSum n 18 16 (ownList S C) (fun g => (w g : ℤ)) (by simp [stdArgs])
    (by simpa using hlo) (hvw 18 (by norm_num)) (hvw 16 (by norm_num)) hOwn
    (by have := hvs 18 (by norm_num); omega) (hvs 16 (by norm_num))
    (fun g hg => by
      have hgg := own_groups S C g ((mem_ownList S C g).1 hg)
      exact ⟨(hinv g hgg).1, by positivity, by exact_mod_cast hwn g hgg⟩)
    (hspw _ hon) hd (by simp <;> omega) ?_
  refine callLoc hLoc C w hok hSb hθ hsm hC1 hCK (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs])
    (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) hOwn hRec hlo hlr
    (fun g hg => by
      have hgg : g ∈ groups S := by
        rcases Finset.mem_union.1 hg with h | h
        · exact own_groups S C g h
        · exact recent_groups S C g h
      exact ⟨(hinv g hgg).1, mem_Dset_le S γ g _ (hw g hgg)⟩) hd (by simp <;> omega) ?_
  refine Ends.setB (by simp [hw0]) (by simp <;> omega) ?_
  refine setV ((2 * C : ℕ) : ℤ) (by simp [stdArgs, abs_le]; constructorm* _ ∧ _ <;> linarith) (by simp [stdArgs])
    (by simp <;> omega) ?_
  have hys : ((ownList S C).map (fun g => (w g : ℤ))).sum = (ysize S C w : ℤ) := by
    rw [ownList, sum_sort]; unfold ysize; push_cast; rfl
  refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
  · intro hlt
    simp [stdArgs] at hlt
    have hnl : 2 * C < K := by exact_mod_cast hlt
    refine Ends.mono (nl_run P hSum hH lim d d0 n K b p q S m C w z t _ hok hSb hθ hsp hsm htm
      ⟨hOwn, hRec, hlo, hlr, hNL⟩ hC1 hnl hinv ht hd (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs])
      (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by simp [hys]) (by simp)
      (by simp) (by simp) (by simp)) (by simp <;> omega)
      (fun σ' ⟨h1, h2⟩ => ⟨fun a ha => h1 a (ha (by omega)).1 (ha (by omega)).2, h2⟩)
  · intro hge
    simp [stdArgs] at hge
    have hleaf : IsLeaf n C := by rw [leaf_iff C hcell]; omega
    have hGM : ∀ m', GoodM S γ K C w z t m' ↔ (ysize S C w = t ∧ Loc S C w w = z) := fun m' => by
      unfold GoodM; rw [if_pos hleaf]
    have hG : Good S γ C w z t ↔ (ysize S C w = t ∧ Loc S C w w = z) := by
      unfold Good; rw [if_pos hleaf]
    unfold stmtLF
    refine Ends.iteB (by simp) (by simp <;> omega) ?_ ?_
    · intro hy
      simp [stdArgs, hys] at hy
      refine Ends.iteB (by simp) (by simp <;> omega) ?_ ?_
      · intro hl
        simp [stdArgs] at hl
        refine Ends.setB (by simp; linarith) (by simp <;> omega) ?_
        refine Ends.setL (by simp) (by simp <;> omega) ?_
        exact ⟨fun _ _ => rfl, Or.inl ⟨by simp, (hGM _).2 ⟨hy, hl⟩⟩⟩
      · intro hl
        simp [stdArgs] at hl
        refine Ends.skipB (Ends.setL (by simp) (by simp <;> omega) ?_)
        exact ⟨fun _ _ => rfl, Or.inr ⟨by simp, fun hg => hl ((hG.1 hg).2)⟩⟩
    · intro hy
      simp [stdArgs, hys] at hy
      refine Ends.skipB (Ends.setL (by simp) (by simp <;> omega) ?_)
      exact ⟨fun _ _ => rfl, Or.inr ⟨by simp, fun hg => hy ((hG.1 hg).1)⟩⟩

end IntervalMaxCutEPTAS.Impl.F6
end


