-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:33:21.933459+00:00
-- url     : https://prove2.me/submissions/17396178-c629-4f14-9024-a9c3f3f20a94

import Definitions.hex_12.hex_b9.Def_IMCEPTAS_ReconB1
import Definitions.hex_81.hex_e9.Def_IMCEPTAS_Main2
import Definitions.hex_bc.hex_9a.Def_IMCEPTAS_Front
import Definitions.hex_e4.hex_50.Def_IMCEPTAS_Cells
import Definitions.hex_2e.hex_3a.Def_IMCEPTAS_Shift
import Definitions.hex_25.hex_05.Def_IMCEPTAS_Out
import Definitions.hex_a5.hex_e2.Def_IMCEPTAS_DpD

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

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem gam_facts (p q : ℕ) (hp : 0 < p) (hpq : p < q) : 0 < gam p q ∧ gam p q < 1 := by
  unfold gam
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : (p : ℝ) / q < 1 := by rw [div_lt_one hq]; exact_mod_cast hpq
  have h0 : (0 : ℝ) < p / q := div_pos (by exact_mod_cast hp) hq
  constructor <;> linarith

theorem delta_le (S : Setup n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (g : Fin n) :
    delta S γ g ≤ gsize S g + 1 := by
  unfold delta
  have : ⌊γ * (gsize S g : ℝ)⌋₊ ≤ gsize S g := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ gsize S g := by positivity
    nlinarith)
  omega

theorem Dset_card_le (S : Setup n) (γ : ℝ) (g : Fin n) : (Dset S γ g).card ≤ gsize S g + 1 := by
  have : Dset S γ g ⊆ Finset.range (gsize S g + 1) := fun x hx => by
    simp only [Finset.mem_range]; have := mem_Dset_le S γ g x hx; omega
  simpa using Finset.card_le_card this

theorem omega_ge (γ : ℝ) : 2 ≤ omegaOf γ := by unfold omegaOf; omega

def TSok (n K C a : ℕ) : Prop := 2 * C + 1 < K → a ≠ cb n K 7 + 2 * C ∧ a ≠ cb n K 7 + 2 * C + 1

def SFrame (m m' : ℕ → ℤ) (n K C : ℕ) : Prop :=
  ∀ a, (a < vb n 16 ∨ vb n 18 ≤ a) → TSok n K C a → m' a = m a

theorem SFrame.refl (m : ℕ → ℤ) (n K C : ℕ) : SFrame m m n K C := fun _ _ _ => rfl

theorem SFrame.trans {m m' m'' : ℕ → ℤ} {n K C : ℕ} (h1 : SFrame m m' n K C)
    (h2 : SFrame m' m'' n K C) : SFrame m m'' n K C := fun a h ha => (h2 a h ha).trans (h1 a h ha)

def Far (n K a : ℕ) : Prop := (a < vb n 16 ∨ vb n 18 ≤ a) ∧ (a < cb n K 7 ∨ cb n K 8 ≤ a)

theorem Far.tsok {n K C a : ℕ} (h : Far n K a) : TSok n K C a := by
  intro hC
  obtain ⟨-, h2⟩ := h
  unfold cb at h2 ⊢
  constructor <;> omega

theorem SFrame.far {m m' : ℕ → ℤ} {n K C a : ℕ} (h : SFrame m m' n K C) (ha : Far n K a) :
    m' a = m a := h a ha.1 ha.tsok

theorem far_vb (n K j : ℕ) (hj : j ≤ 15) (v : ℕ) (hv : v < n) : Far n K (vb n j + v) := by
  have h1 : j * n ≤ 15 * n := Nat.mul_le_mul_right n hj
  unfold Far vb cb; constructor <;> left <;> nlinarith

theorem far_vbL (n K j : ℕ) (hj1 : 18 ≤ j) (hj : j ≤ 23) (v : ℕ) (hv : v < n) :
    Far n K (vb n j + v) := by
  have h1 : j * n ≤ 23 * n := Nat.mul_le_mul_right n hj
  have h1' : 18 * n ≤ j * n := Nat.mul_le_mul_right n hj1
  unfold Far vb cb; constructor
  · right; nlinarith
  · left; nlinarith

theorem far_cb (n K j : ℕ) (hj : j ≤ 6) (C : ℕ) (hC : C < K) : Far n K (cb n K j + C) := by
  have h1 : j * K ≤ 6 * K := Nat.mul_le_mul_right K hj
  unfold Far vb cb; constructor
  · right; nlinarith
  · left; nlinarith

theorem far_up (n K a : ℕ) (ha : upB n K ≤ a) : Far n K a := by
  unfold Far vb cb; unfold upB at ha; constructor
  · right; nlinarith
  · right; nlinarith

theorem sm_frame {m m' : ℕ → ℤ} {K : ℕ} {S : Setup n} {p q : ℕ} (h : StructMem m n K S p q)
    (hf : ∀ a, a < vb n 16 ∨ (cb n K 0 ≤ a ∧ a < cb n K 7) → m' a = m a) :
    StructMem m' n K S p q := by
  have F : ∀ j ≤ 15, ∀ v : Fin n, m' (vb n j + v) = m (vb n j + v) := fun j hj v => hf _ (by
    have h1 : j * n ≤ 15 * n := Nat.mul_le_mul_right n hj
    have := v.2
    left; unfold vb; nlinarith)
  have G : ∀ j ≤ 6, ∀ C, C < K → m' (cb n K j + C) = m (cb n K j + C) := fun j hj C hC => hf _ (by
    have h1 : j * K ≤ 6 * K := Nat.mul_le_mul_right K hj
    right; unfold cb; constructor <;> nlinarith)
  exact ⟨fun v => (F 0 (by norm_num) v).trans (h.rl v), fun v => (F 1 (by norm_num) v).trans (h.rr v),
    fun v => (F 2 (by norm_num) v).trans (h.deg v), fun v => (F 3 (by norm_num) v).trans (h.len v),
    fun v => (F 4 (by norm_num) v).trans (h.sc v), fun v => (F 5 (by norm_num) v).trans (h.hd v),
    fun v => (F 6 (by norm_num) v).trans (h.hu v), fun v => (F 8 (by norm_num) v).trans (h.rej v),
    fun v => (F 9 (by norm_num) v).trans (h.aa v), fun v => (F 10 (by norm_num) v).trans (h.bb v),
    fun v => (F 11 (by norm_num) v).trans (h.anc v),
    fun v hv => (F 12 (by norm_num) v).trans (h.rep v hv),
    fun v hv => (F 13 (by norm_num) v).trans (h.gsz v hv),
    fun v hv => (F 14 (by norm_num) v).trans (h.dlt v hv),
    fun v hv => (F 15 (by norm_num) v).trans (h.crd v hv),
    fun C h1 h2 => (G 0 (by norm_num) C h2).trans (h.clo C h1 h2),
    fun C h1 h2 => (G 1 (by norm_num) C h2).trans (h.clen C h1 h2),
    fun C h1 h2 => (G 2 (by norm_num) C h2).trans (h.cdep C h1 h2),
    fun C h1 h2 => (G 3 (by norm_num) C h2).trans (h.cpar C h1 h2),
    fun C h1 h2 => (G 5 (by norm_num) C h2).trans (h.wc C h1 h2)⟩

theorem tm_frame {m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {γ : ℝ} (h : TablesMem m n K b S γ)
    (hf : ∀ a, (cb n K 0 ≤ a ∧ a < cb n K 7) ∨ tbl0 n K b ≤ a → m' a = m a) :
    TablesMem m' n K b S γ := by
  intro C h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := h C h1 h2
  have e : m' (cb n K 6 + C) = m (cb n K 6 + C) := hf _ (by left; unfold cb; constructor <;> nlinarith)
  rw [e]
  refine ⟨a1, a2, a3, fun x hx t ht => ?_⟩
  rw [hf _ (by right; omega)]
  exact a4 x hx t ht

theorem arrL_frame {m m' : ℕ → ℤ} {K : ℕ} (j : ℕ) (hj1 : 18 ≤ j) (hj : j ≤ 23) (L : List (Fin n))
    (hL : L.length ≤ n) (h : ArrL m (vb n j) L) (hf : ∀ a, Far n K a → m' a = m a) :
    ArrL m' (vb n j) L := fun i hi =>
  (hf _ (far_vbL n K j hj1 hj i (by omega))).trans (h i hi)

theorem lm_frame {m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {C : ℕ} (h : ListsMem m n K b S C)
    (hf : ∀ a, Far n K a → m' a = m a) : ListsMem m' n K b S C := by
  have hl : ∀ j ≤ 5, m' (lensB n K b + j) = m (lensB n K b + j) := fun j _ =>
    hf _ (far_up n K _ (by unfold lensB; omega))
  have hl0 : m' (lensB n K b) = m (lensB n K b) := hl 0 (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨arrL_frame 18 le_rfl (by norm_num) _ (sort_len _) h1 hf,
    arrL_frame 19 (by norm_num) (by norm_num) _ (sort_len _) h2 hf,
    by rw [hl0]; exact h3, by rw [hl 1 (by norm_num)]; exact h4, fun hnl => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h5 hnl
  exact ⟨arrL_frame 20 (by norm_num) (by norm_num) _ (sort_len _) g1 hf,
    arrL_frame 21 (by norm_num) (by norm_num) _ (sort_len _) g2 hf,
    arrL_frame 22 (by norm_num) (by norm_num) _ (sort_len _) g3 hf,
    arrL_frame 23 (by norm_num) (by norm_num) _ (sort_len _) g4 hf,
    by rw [hl 2 (by norm_num)]; exact g5, by rw [hl 3 (by norm_num)]; exact g6,
    by rw [hl 4 (by norm_num)]; exact g7, by rw [hl 5 (by norm_num)]; exact g8⟩

def BaseM (m : ℕ → ℤ) (n K b : ℕ) (S : Setup n) (p q C : ℕ) : Prop :=
  StructMem m n K S p q ∧ TablesMem m n K b S (gam p q) ∧ ListsMem m n K b S C

theorem BaseM.frame {m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {p q C : ℕ}
    (h : BaseM m n K b S p q C) (hf : SFrame m m' n K C) : BaseM m' n K b S p q C :=
  ⟨sm_frame h.1 fun a ha => hf.far (by
      unfold Far; rcases ha with ha | ⟨ha1, ha2⟩
      · exact ⟨Or.inl ha, Or.inl (by simp only [vb, cb] at *; nlinarith)⟩
      · exact ⟨Or.inr (by simp only [vb, cb] at *; nlinarith), Or.inl ha2⟩),
    tm_frame h.2.1 fun a ha => hf.far (by
      unfold Far; rcases ha with ⟨ha1, ha2⟩ | ha
      · exact ⟨Or.inr (by simp only [vb, cb] at *; nlinarith), Or.inl ha2⟩
      · exact ⟨Or.inr (by simp only [vb, cb, tbl0, upB] at *; nlinarith),
          Or.inr (by simp only [cb, tbl0, upB] at *; omega)⟩),
    lm_frame h.2.2 fun _ ha => hf.far ha⟩

theorem invW_update (S : Setup n) (γ : ℝ) (m : ℕ → ℤ) (w : Fin n → ℕ) (h : InvW S γ m w)
    (g : Fin n) (x : ℕ) (hx : x ∈ Dset S γ g) :
    InvW S γ (Function.update (Function.update m (vb n 16 + g) (x : ℤ)) (vb n 17 + g)
      (ddig S γ g x : ℤ)) (Function.update w g x) := by
  intro h' hh
  have hv : vb n 17 = vb n 16 + n := by unfold vb; ring
  have hg := g.2
  have hh2 := h'.2
  by_cases e : h' = g
  · subst e
    refine ⟨?_, ?_, by simpa using hx⟩
    · rw [Function.update_of_ne (by omega)]; simp
    · simp
  · have e' : (h' : ℕ) ≠ g := fun h0 => e (Fin.ext h0)
    obtain ⟨a1, a2, a3⟩ := h h' hh
    refine ⟨?_, ?_, by simpa [e] using a3⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simpa [e] using a1
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simpa [e] using a2

theorem sframe_update (m : ℕ → ℤ) (n K C : ℕ) (g : Fin n) (x y : ℤ) :
    SFrame m (Function.update (Function.update m (vb n 16 + g) x) (vb n 17 + g) y) n K C := by
  intro a ha _
  have hv : vb n 18 = vb n 17 + n := by unfold vb; ring
  have hv' : vb n 17 = vb n 16 + n := by unfold vb; ring
  have hg := g.2
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

def NoGood (S : Setup n) (γ : ℝ) (C i : ℕ) (w : Fin n → ℕ) (z : ℤ) (t : ℕ) : Prop :=
  ∀ w' : Fin n → ℕ, (∀ g, g ∉ (ownList S C).drop i → w' g = w g) →
    (∀ g ∈ (ownList S C).drop i, w' g ∈ Dset S γ g) → ¬ Good S γ C w' z t

theorem NoGood.congr {S : Setup n} {γ : ℝ} {C i : ℕ} {w w' : Fin n → ℕ} {z : ℤ} {t : ℕ}
    (h : NoGood S γ C i w z t) (he : ∀ g, g ∉ (ownList S C).drop i → w' g = w g) :
    NoGood S γ C i w' z t := fun w'' h1 h2 =>
  h w'' (fun g hg => (h1 g hg).trans (he g hg)) h2

theorem noGood_end (S : Setup n) (γ : ℝ) (C : ℕ) (w : Fin n → ℕ) (z : ℤ) (t : ℕ)
    (h : ¬ Good S γ C w z t) : NoGood S γ C (ownList S C).length w z t := by
  intro w' h1 _
  have : w' = w := funext fun g => h1 g (by simp)
  rw [this]; exact h

theorem own_drop (S : Setup n) (C i : ℕ) (hi : i < (ownList S C).length) :
    (ownList S C).drop i = (ownList S C)[i] :: (ownList S C).drop (i + 1) ∧
    (ownList S C)[i] ∉ (ownList S C).drop (i + 1) := by
  have hd : (ownList S C).drop i = (ownList S C)[i] :: (ownList S C).drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hnd : (ownList S C).Nodup := Finset.sort_nodup _ _
  refine ⟨hd, ?_⟩
  have h2 := hnd.sublist (List.drop_sublist i (ownList S C))
  rw [hd] at h2
  exact (List.nodup_cons.1 h2).1

theorem noGood_step (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (ownList S C).length)
    (w : Fin n → ℕ) (z : ℤ) (t : ℕ)
    (h : ∀ d < (Dset S γ ((ownList S C)[i])).card,
      NoGood S γ C (i + 1) (Function.update w ((ownList S C)[i]) (dval S γ ((ownList S C)[i]) d)) z t) :
    NoGood S γ C i w z t := by
  obtain ⟨hd, -⟩ := own_drop S C i hi
  intro w' h1 h2
  have hw'g : w' ((ownList S C)[i]) ∈ Dset S γ ((ownList S C)[i]) := h2 _ (by rw [hd]; exact List.mem_cons.2 (Or.inl rfl))
  have hdd := ddig_lt_card S γ _ _ hw'g
  refine h _ hdd w' (fun g' hg' => ?_) (fun g' hg' => h2 g' (by rw [hd]; exact List.mem_cons.2 (Or.inr hg')))
  by_cases e : g' = (ownList S C)[i]
  · subst e; simp [dval_ddig S γ _ _ hw'g]
  · rw [Function.update_of_ne e]
    exact h1 g' (by rw [hd]; simp only [List.mem_cons, not_or]; exact ⟨e, hg'⟩)

end IntervalMaxCutEPTAS.Impl.F6
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

noncomputable def costS (n b : ℕ) (γ : ℝ) (r : ℕ) : ℕ :=
  omegaOf γ ^ r * (LeafC n b + 200 * (r + 1))

theorem costS_succ (n b : ℕ) (γ : ℝ) (r : ℕ) :
    costS n b γ (r + 1) = omegaOf γ * costS n b γ r + 200 * omegaOf γ ^ (r + 1) := by
  unfold costS; ring

def digitRest : Stmt :=
  .set 28 (aV 16 +' v 10) ;; .store (v 28) (v 16) ;;
  .set 28 (aV 17 +' v 10) ;; .store (v 28) (v 15) ;;
  .call iSrch (std5 ++ [v 5, v 6 +' k 1, v 7, v 8]) 14

def digitThen : Stmt :=
  .set 16 (v 15 *' v 12) ;;
  .ite (v 13 <' v 16) (.set 16 (v 13)) .skip ;;
  digitRest

def digitBody : Stmt := .ite (v 14 =' k 0) digitThen .skip

def srchStep : Stmt :=
  .set 28 (aV 18 +' v 6) ;; .set 10 (M (v 28)) ;;
  .set 28 (aV 15 +' v 10) ;; .set 11 (M (v 28)) ;;
  .set 28 (aV 14 +' v 10) ;; .set 12 (M (v 28)) ;;
  .set 28 (aV 13 +' v 10) ;; .set 13 (M (v 28)) ;;
  .set 14 (k 0) ;;
  forL 15 (k 0) (v 11) digitBody ;;
  .set 0 (v 14)

def bodySrch : Stmt :=
  .set 28 (aL 0) ;; .set 9 (M (v 28)) ;;
  .ite (v 6 <' v 9) srchStep (.call iEval (std5 ++ [v 5, v 7, v 8]) 0)

def SrchPost (S : Setup n) (γ : ℝ) (K C : ℕ) (z : ℤ) (t i : ℕ) (m : ℕ → ℤ) (w : Fin n → ℕ)
    (σ' : State) : Prop :=
  ∃ w' : Fin n → ℕ, InvW S γ σ'.mem w' ∧ (∀ g, g ∉ (ownList S C).drop i → w' g = w g) ∧
    SFrame m σ'.mem n K C ∧
    ((σ'.loc 0 = 1 ∧ GoodM S γ K C w' z t σ'.mem) ∨ (σ'.loc 0 = 0 ∧ NoGood S γ C i w z t))

def SrchSpec (P : Program) (lim : Limits) (d n K b p q : ℕ) (S : Setup n) (C : ℕ) (z : ℤ)
    (t i r : ℕ) : Prop :=
  ∀ (m : ℕ → ℤ) (w : Fin n → ℕ), BaseM m n K b S p q C → InvW S (gam p q) m w →
    Ends lim P d bodySrch ⟨frame (stdArgs n K b p q ++ [(C : ℤ), (i : ℤ), z, (t : ℤ)]), m⟩
      (costS n b (gam p q) r) (SrchPost S (gam p q) K C z t i m w)

theorem setAV {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y : ℕ} {s : Stmt} (n j c : ℕ) (hn : σ.loc 0 = n) (hy : σ.loc y = (c : ℤ)) (hj : j ≤ 30)
    (hw : ((3 + (2 + j) * n + (2 + j) : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((vb n j + c : ℕ) : ℤ) ≤ lim.word) (hT : 8 ≤ T)
    (h : Ends lim P d s (σ.setv x ((vb n j + c : ℕ) : ℤ)) (T - 8) Q) :
    Ends lim P d (.seq (.set x (aV j +' v y)) s) σ T Q := by
  obtain ⟨hs, hv⟩ := aV_ok σ n j hn hw
  have e : Expr.val σ (aV j +' v y) = ((vb n j + c : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval] at hv ⊢; rw [hv, hy]; push_cast; ring
  refine Ends.setB ⟨hs, trivial, ?_⟩ (by simp [Expr.cost]; omega) ?_
  · have : Expr.val σ (aV j +' v y) = Op.eval Op.add ((aV j).val σ) ((v y).val σ) := rfl
    rw [← this, e, abs_le]; constructor <;> [linarith [show (0 : ℤ) ≤ ((vb n j + c : ℕ) : ℤ) by positivity]; exact hw2]
  · rw [e]; simpa [Expr.cost] using h

theorem storeV {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {s : Stmt} (a : ℕ) (y : ℕ) (ha : σ.loc 28 = (a : ℤ)) (has : a < lim.space) (hT : 3 ≤ T)
    (h : Ends lim P d s (σ.setm a (σ.loc y)) (T - 3) Q) :
    Ends lim P d (.seq (.store (v 28) (v y)) s) σ T Q := by
  refine Ends.storeB trivial trivial ?_ (by simp [Expr.cost]; omega) ?_
  · simp only [Limits.Addr, Expr.val, ha]; constructor <;> omega
  · simpa [Expr.val, Expr.cost, ha] using h

theorem callLast {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T T' : ℕ} {Q : State → Prop}
    {p : ℕ} {args : List Expr} {x : ℕ} {body : Stmt} (vs : List ℤ) (mem' : ℕ → ℤ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (hvs : args.map (·.val σ) = vs) (hm : σ.mem = mem')
    (h : Ends lim P (d + 1) body ⟨frame vs, mem'⟩ T
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T ≤ T') :
    Ends lim P d (.call p args x) σ T' Q :=
  Ends.mono (Ends.call' hargs hp hd (hvs ▸ hm ▸ h)) hT (fun _ h => h)

set_option maxHeartbeats 1000000 in
theorem srch_base (P : Program) (hE : P[iEval]? = some bodyEval) (hSum : P[iSum]? = some bodySum)
    (hLoc : SpecLocG P) (hH : SpecHornerG P) (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n)
    (C : ℕ) (z : ℤ) (t : ℕ) (hok : Ok lim n K b p q d0) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hDP : DPFacts S (gam p q)) (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hC1 : 1 ≤ C) (hCK : C < K) (ht : t ≤ n) (hd : d + 2 ≤ lim.depth) :
    SrchSpec P lim d n K b p q S C z t (ownList S C).length 0 := by
  intro m w hB hinv
  obtain ⟨hsm, htm, hlm⟩ := hB
  have hK := hok.hK
  obtain ⟨-, hvw, -, hlw, hlsp, -, -⟩ := okB hok
  have hwd := okW hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hlo := hlm.2.2.1
  unfold bodySrch costS
  refine setLb n K b 0 (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by norm_num)
    (hlw 0 (by norm_num)) (by simp [LeafC] <;> omega) ?_
  refine ldB (lensB n K b + 0) (by simp) (hlsp 0 (by norm_num)) (by simp [LeafC] <;> omega) ?_
  refine Ends.iteL (by simp) (by simp [LeafC] <;> omega) ?_ ?_
  · intro hlt
    simp [stdArgs, hlo] at hlt
  · intro _
    refine callLast (T := LeafC n b) (stdArgs n K b p q ++ [(C : ℤ), z, (t : ℤ)]) m ?_ hE (by omega)
      (by simp [std5, stdArgs, Expr.val]) rfl ?_ ?_
    · simp only [List.mem_append]
      rintro e (he | he)
      · exact std5_safe e he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> trivial
    · refine Ends.mono (eval_run P hSum hLoc hH lim (d + 1) d0 n K b p q S m C w z t hok hSb hθ hDP
        hsp hsm htm hlm hC1 hCK hinv ht (by omega)) le_rfl ?_
      rintro σ' ⟨hfr, hres⟩
      have hv : vb n 18 ≤ cb n K 7 := by unfold vb cb; omega
      refine ⟨w, fun g hg => ?_, fun _ _ => rfl, fun a _ ha => hfr a ha, ?_⟩
      · obtain ⟨a1, a2, a3⟩ := hinv g hg
        have hg2 := g.2
        have hv' : vb n 17 = vb n 16 + n := by unfold vb; ring
        have hv'' : vb n 18 = vb n 17 + n := by unfold vb; ring
        refine ⟨?_, ?_, a3⟩
        · rw [hfr _ (fun _ => ⟨by omega, by omega⟩)]; exact a1
        · rw [hfr _ (fun _ => ⟨by omega, by omega⟩)]; exact a2
      · simp only [Function.update_self]
        rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, noGood_end S _ C w z t h2⟩
    · simp [std5, Expr.cost, LeafC]; omega

def DInv (S : Setup n) (γ : ℝ) (K C : ℕ) (z : ℤ) (t i : ℕ) (m : ℕ → ℤ) (w : Fin n → ℕ)
    (g : Fin n) (L0 : ℕ → ℤ) (dd : ℕ) (τ : State) : Prop :=
  (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 28 → τ.loc x = L0 x) ∧ τ.loc 15 = dd ∧
  ∃ w1 : Fin n → ℕ, InvW S γ τ.mem w1 ∧ (∀ h, h ∉ (ownList S C).drop i → w1 h = w h) ∧
    SFrame m τ.mem n K C ∧
    ((τ.loc 14 = 0 ∧ ∀ d' < dd, NoGood S γ C (i + 1) (Function.update w g (dval S γ g d')) z t) ∨
     (τ.loc 14 = 1 ∧ GoodM S γ K C w1 z t τ.mem))

set_option maxHeartbeats 1000000 in
theorem rest_run (P : Program) (hS : P[iSrch]? = some bodySrch) (lim : Limits) (d d0 K b p q : ℕ)
    (S : Setup n) (C : ℕ) (z : ℤ) (t i r : ℕ) (hok : Ok lim n K b p q d0)
    (hi : i < (ownList S C).length) (hd : d < lim.depth)
    (IH : SrchSpec P lim (d + 1) n K b p q S C z t (i + 1) r)
    (m : ℕ → ℤ) (w : Fin n → ℕ) (hB : BaseM m n K b S p q C) (L0 : ℕ → ℤ)
    (h0 : L0 0 = n) (h1 : L0 1 = K) (h2 : L0 2 = b) (h3 : L0 3 = p) (h4 : L0 4 = q)
    (h5 : L0 5 = C) (h6 : L0 6 = i) (h7 : L0 7 = z) (h8 : L0 8 = t)
    (h10 : L0 10 = (((ownList S C)[i] : Fin n) : ℕ))
    (dd : ℕ) (hdd : dd < (Dset S (gam p q) ((ownList S C)[i])).card) (τ : State)
    (hl : ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 28 → τ.loc x = L0 x) (h15 : τ.loc 15 = dd)
    (w1 : Fin n → ℕ) (hinv1 : InvW S (gam p q) τ.mem w1)
    (hag1 : ∀ h, h ∉ (ownList S C).drop i → w1 h = w h) (hfr1 : SFrame m τ.mem n K C)
    (hno : ∀ d' < dd, NoGood S (gam p q) C (i + 1)
      (Function.update w ((ownList S C)[i]) (dval S (gam p q) ((ownList S C)[i]) d')) z t)
    (τ' : State) (hm' : τ'.mem = τ.mem)
    (h16 : τ'.loc 16 = (dval S (gam p q) ((ownList S C)[i]) dd : ℤ))
    (hloc : ∀ y, y ≠ 16 → τ'.loc y = τ.loc y) :
    Ends lim P d digitRest τ' (40 + costS n b (gam p q) r) (fun τ'' => τ''.loc 15 = dd ∧
      DInv S (gam p q) K C z t i m w ((ownList S C)[i]) L0 (dd + 1) (τ''.setv 15 (dd + 1))) := by
  set γ := gam p q with hγ
  set g := (ownList S C)[i] with hg
  set x := dval S γ g dd with hx
  obtain ⟨hxD, hxd⟩ := dval_spec S γ g dd hdd
  obtain ⟨hdrop, hgn⟩ := own_drop S C i hi
  have hlen : (ownList S C).length ≤ n := sort_len _
  have hK := hok.hK
  obtain ⟨-, hvw, hvs, -, -, -, -⟩ := okB hok
  have hwd := okW hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hspw : (lim.space : ℤ) ≤ lim.word := by linarith
  have hN1 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have hgn' := g.2
  have hv17 : vb n 17 = vb n 16 + n := by unfold vb; ring
  have hv18 : vb n 18 = vb n 17 + n := by unfold vb; ring
  have hsp16 : vb n 16 + g < lim.space := by have := hvs 16 (by norm_num); omega
  have hsp17 : vb n 17 + g < lim.space := by have := hvs 17 (by norm_num); omega
  have ew : ∀ a : ℕ, a < lim.space → (a : ℤ) ≤ lim.word := fun a ha => by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast ha.le
    linarith
  have t0 : τ'.loc 0 = n := by rw [hloc 0 (by norm_num), hl 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0]
  have t10 : τ'.loc 10 = ((g : ℕ) : ℤ) := by
    rw [hloc 10 (by norm_num), hl 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10]
  unfold digitRest
  refine setAV n 16 g t0 t10 (by norm_num) (hvw 16 (by norm_num)) (ew _ hsp16) (by omega) ?_
  refine storeV (vb n 16 + g) 16 (by simp) hsp16 (by omega) ?_
  refine setAV n 17 g (by simp [t0]) (by simp [t10]) (by norm_num) (hvw 17 (by norm_num))
    (ew _ hsp17) (by omega) ?_
  refine storeV (vb n 17 + g) 15 (by simp) hsp17 (by omega) ?_
  set m' := Function.update (Function.update τ.mem (vb n 16 + g) (x : ℤ)) (vb n 17 + g) (dd : ℤ)
    with hm'def
  have hfr2 : SFrame m m' n K C := hfr1.trans (sframe_update τ.mem n K C g _ _)
  have hB' : BaseM m' n K b S p q C := hB.frame hfr2
  have hinv2 : InvW S γ m' (Function.update w1 g x) := by
    have := invW_update S γ τ.mem w1 hinv1 g x hxD
    rwa [hxd] at this
  have hi1 : ((i : ℤ) + 1) ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
  refine callLast (T := costS n b γ r) (stdArgs n K b p q ++ [(C : ℤ), ((i + 1 : ℕ) : ℤ), z, (t : ℤ)])
    m' ?_ hS hd ?_ ?_ (Ends.mono (IH m' (Function.update w1 g x) hB' hinv2) le_rfl ?_) ?_
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · trivial
      · refine ⟨trivial, by simp; linarith, ?_⟩
        simp only [Expr.val, Op.eval, State.setm_loc, State.setv_loc, Function.update_apply]
        simp [hloc 6 (by norm_num), hl 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h6,
          abs_le]
        constructor <;> linarith
      · trivial
      · trivial
  · simp [std5, stdArgs, Expr.val, Function.update_apply, hloc _, hl _, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  · simp [hm'def, hm', h16, hloc 15 (by norm_num), h15]
  · rintro σ' ⟨w3, hinv3, hag3, hfr3, hres⟩
    refine ⟨by simp [hloc 15 (by norm_num), h15], ?_, by simp, w3, by simpa using hinv3, ?_,
      by simpa using hfr2.trans hfr3, ?_⟩
    · intro y y14 y15 y16 y28
      simp [Function.update_apply, y14, y15, y28, hloc y y16, hl y y14 y15 y16 y28]
    · intro h hh
      have hh1 : h ∉ (ownList S C).drop (i + 1) := fun hm => hh (by rw [hdrop]; exact List.mem_cons.2 (Or.inr hm))
      have hhg : h ≠ g := fun e => hh (by rw [hdrop, e]; exact List.mem_cons.2 (Or.inl rfl))
      rw [hag3 h hh1, Function.update_of_ne hhg, hag1 h hh]
    · rcases hres with ⟨r1, rG⟩ | ⟨r0, rN⟩
      · right; exact ⟨by simp [r1], by simpa using rG⟩
      · left
        refine ⟨by simp [r0], fun d' hd' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hd' with h' | rfl
        · exact hno d' h'
        · refine rN.congr (fun h hh => ?_)
          by_cases e : h = g
          · subst e; simp [hx]
          · rw [Function.update_of_ne e, Function.update_of_ne e]
            exact (hag1 h (by rw [hdrop]; simp only [List.mem_cons, not_or]; exact ⟨e, hh⟩)).symm
  · simp [std5, Expr.cost]; omega

set_option maxHeartbeats 1000000 in
theorem digit_run (P : Program) (hS : P[iSrch]? = some bodySrch) (lim : Limits) (d d0 K b p q : ℕ)
    (S : Setup n) (C : ℕ) (z : ℤ) (t i r : ℕ) (hok : Ok lim n K b p q d0)
    (hi : i < (ownList S C).length) (hd : d < lim.depth)
    (IH : SrchSpec P lim (d + 1) n K b p q S C z t (i + 1) r)
    (m : ℕ → ℤ) (w : Fin n → ℕ) (hB : BaseM m n K b S p q C) (L0 : ℕ → ℤ)
    (h0 : L0 0 = n) (h1 : L0 1 = K) (h2 : L0 2 = b) (h3 : L0 3 = p) (h4 : L0 4 = q)
    (h5 : L0 5 = C) (h6 : L0 6 = i) (h7 : L0 7 = z) (h8 : L0 8 = t)
    (h10 : L0 10 = (((ownList S C)[i] : Fin n) : ℕ))
    (h12 : L0 12 = (delta S (gam p q) ((ownList S C)[i]) : ℤ))
    (h13 : L0 13 = (gsize S ((ownList S C)[i]) : ℤ))
    (dd : ℕ) (hdd : dd < (Dset S (gam p q) ((ownList S C)[i])).card) (τ : State)
    (hD : DInv S (gam p q) K C z t i m w ((ownList S C)[i]) L0 dd τ) :
    Ends lim P d digitBody τ (60 + costS n b (gam p q) r) (fun τ' => τ'.loc 15 = dd ∧
      DInv S (gam p q) K C z t i m w ((ownList S C)[i]) L0 (dd + 1) (τ'.setv 15 (dd + 1))) := by
  set γ := gam p q with hγ
  set g := (ownList S C)[i] with hg
  obtain ⟨hl, h15, w1, hinv1, hag1, hfr1, hcase⟩ := hD
  have hgG : g ∈ groups S := own_groups S C g ((mem_ownList S C g).1 (List.getElem_mem hi))
  obtain ⟨hγ0, hγ1⟩ := gam_facts p q hok.hp hok.hpq
  have hδ := delta_le S γ hγ0.le hγ1.le g
  have hgs := gsize_le S g
  have hcd := Dset_card_le S γ g
  have hwd := okW hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hN2 := (pow4_ge n).2.1
  have hprod : dd * delta S γ g ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprodz : ((dd * delta S γ g : ℕ) : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by
    calc ((dd * delta S γ g : ℕ) : ℤ) ≤ (((n + 1) * (n + 1) : ℕ) : ℤ) := by exact_mod_cast hprod
      _ = ((n : ℤ) + 1) ^ 2 := by push_cast; ring
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hpos : (0 : ℤ) ≤ ((dd * delta S γ g : ℕ) : ℤ) := by positivity
  have L : ∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 28 → ∀ c, L0 x = c → τ.loc x = c :=
    fun x a b c e c' h => (hl x a b c e).trans h
  unfold digitBody
  refine Ends.iteL (by simp [hw0]) (by simp <;> omega) ?_ ?_
  · intro hz
    simp at hz
    obtain ⟨-, hno⟩ := hcase.resolve_right (fun ⟨e, _⟩ => by rw [e] at hz; norm_num at hz)
    have rest := rest_run P hS lim d d0 K b p q S C z t i r hok hi hd IH m w hB L0 h0 h1 h2 h3 h4
      h5 h6 h7 h8 h10 dd hdd τ hl h15 w1 hinv1 hag1 hfr1 hno
    rw [← hγ] at rest
    unfold digitThen
    refine setV ((dd * delta S γ g : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, true_and]
      rw [h15, L 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h12, abs_le]
      push_cast at hprodz hpos ⊢; constructor <;> linarith
    · simp only [Expr.val, Op.eval]
      rw [h15, L 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h12]; push_cast; ring
    have l13 := L 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h13
    refine Ends.iteB (by simp) (by simp [Cond.cost, Expr.cost] <;> omega) ?_ ?_
    · intro hlt
      have hlt' : gsize S g < dd * delta S γ g := by
        simp [l13] at hlt; exact_mod_cast hlt
      refine Ends.setB (by simp) (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      refine Ends.mono (rest _ (by simp) ?_ ?_) (by simp [Cond.cost, Expr.cost] <;> omega) (fun _ h => h)
      · rw [show dval S (gam p q) ((ownList S C)[i]) dd = gsize S g from min_eq_right hlt'.le]
        simp [l13]
      · intro y hy; simp [Function.update_apply, hy]
    · intro hge
      have hge' : dd * delta S γ g ≤ gsize S g := by
        simp [l13] at hge; exact_mod_cast hge
      refine Ends.skipB (Ends.mono (rest _ (by simp) ?_ ?_) (by simp [Cond.cost, Expr.cost] <;> omega) (fun _ h => h))
      · rw [show dval S (gam p q) ((ownList S C)[i]) dd = dd * delta S γ g from min_eq_left hge']
        simp
      · intro y hy; simp [Function.update_apply, hy]
  · intro hnz
    simp at hnz
    refine Ends.skip' ⟨h15, fun x a b c e => by simp [Function.update_apply, b, hl x a b c e], by simp,
      w1, hinv1, hag1, hfr1, ?_⟩
    rcases hcase with ⟨e, _⟩ | ⟨e, hG⟩
    · exact absurd e hnz
    · right; exact ⟨by simp [e], hG⟩

theorem forCost (N X : ℕ) :
    (k 0).cost + 1 + ((N - 0) * (forOv (v 11) + (60 + X)) + ((v 11).cost + 3)) = 6 + N * (68 + X) := by
  simp only [Expr.cost, forOv, Nat.sub_zero]; ring

set_option maxHeartbeats 1000000 in
theorem loop_run (P : Program) (hS : P[iSrch]? = some bodySrch) (lim : Limits) (d d0 K b p q : ℕ)
    (S : Setup n) (C : ℕ) (z : ℤ) (t i r : ℕ) (hok : Ok lim n K b p q d0)
    (hi : i < (ownList S C).length) (hd : d < lim.depth)
    (IH : SrchSpec P lim (d + 1) n K b p q S C z t (i + 1) r)
    (m : ℕ → ℤ) (w : Fin n → ℕ) (hB : BaseM m n K b S p q C) (hinv : InvW S (gam p q) m w)
    (σ : State) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p)
    (h4 : σ.loc 4 = q) (h5 : σ.loc 5 = C) (h6 : σ.loc 6 = i) (h7 : σ.loc 7 = z) (h8 : σ.loc 8 = t)
    (h10 : σ.loc 10 = (((ownList S C)[i] : Fin n) : ℕ))
    (h11 : σ.loc 11 = ((Dset S (gam p q) ((ownList S C)[i])).card : ℤ))
    (h12 : σ.loc 12 = (delta S (gam p q) ((ownList S C)[i]) : ℤ))
    (h13 : σ.loc 13 = (gsize S ((ownList S C)[i]) : ℤ)) (h14 : σ.loc 14 = 0) (hm : σ.mem = m) :
    Ends lim P d (.seq (forL 15 (k 0) (v 11) digitBody) (.set 0 (v 14))) σ
      (8 + (Dset S (gam p q) ((ownList S C)[i])).card * (68 + costS n b (gam p q) r))
      (SrchPost S (gam p q) K C z t i m w) := by
  set γ := gam p q with hγ
  set g := (ownList S C)[i] with hg
  set N := (Dset S γ g).card with hN
  set X := costS n b γ r with hX
  have hgG : g ∈ groups S := own_groups S C g ((mem_ownList S C g).1 (List.getElem_mem hi))
  have hcd := Dset_card_le S γ g
  have hgs := gsize_le S g
  have hwd := okW hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hNw : (N : ℤ) + 1 ≤ lim.word := by
    have : (N : ℤ) ≤ n + 1 := by exact_mod_cast (show N ≤ n + 1 by omega)
    have := (pow4_ge n).1
    linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  refine Ends.forB (B := 60 + X) 0 N (fun dd τ => DInv S γ K C z t i m w g σ.loc dd τ)
    (by simp [hw0]) (by simp) (Nat.zero_le _) (by push_cast; exact hNw) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x _ hx _ _ => by simp [Function.update_apply, hx], by simp, w, by simpa [hm] using hinv,
      fun _ _ => rfl, by simpa [hm] using SFrame.refl m n K C, Or.inl ⟨by simp [h14], fun d' hd' => absurd hd' (Nat.not_lt_zero _)⟩⟩
  · rintro j τ - hj ⟨hl, h15, -⟩
    exact ⟨h15, trivial, by simp [Expr.val, hl 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h11]⟩
  · intro j τ _ hj hD
    exact digit_run P hS lim d d0 K b p q S C z t i r hok hi hd IH m w hB σ.loc h0 h1 h2 h3 h4 h5 h6 h7
      h8 h10 h12 h13 j hj τ hD
  · rw [forCost]; omega
  · intro τ ⟨hl, h15, w1, hinv1, hag1, hfr1, hcase⟩
    refine Ends.setL (by simp) (by rw [forCost]; simp [Expr.cost] <;> omega) ?_
    refine ⟨w1, by simpa using hinv1, hag1, by simpa using hfr1, ?_⟩
    rcases hcase with ⟨e, hno⟩ | ⟨e, hG⟩
    · right
      exact ⟨by simp [Expr.val, e], noGood_step S γ C i hi w z t hno⟩
    · left
      exact ⟨by simp [Expr.val, e], by simpa using hG⟩

set_option maxHeartbeats 1000000 in
theorem srch_step (P : Program) (hS : P[iSrch]? = some bodySrch) (lim : Limits) (d d0 K b p q : ℕ)
    (S : Setup n) (C : ℕ) (z : ℤ) (t i r : ℕ) (hok : Ok lim n K b p q d0)
    (hDP : DPFacts S (gam p q)) (hi : i < (ownList S C).length) (hd : d < lim.depth)
    (IH : SrchSpec P lim (d + 1) n K b p q S C z t (i + 1) r) :
    SrchSpec P lim d n K b p q S C z t i (r + 1) := by
  intro m w hB hinv
  have hlm := hB.2.2
  have hsm := hB.1
  have hgG : (ownList S C)[i] ∈ groups S :=
    own_groups S C _ ((mem_ownList S C _).1 (List.getElem_mem hi))
  have hlen : (ownList S C).length ≤ n := sort_len _
  have hK := hok.hK
  obtain ⟨-, hvw, hvs, hlw, hlsp, -, -⟩ := okB hok
  have hwd := okW hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have ew : ∀ a : ℕ, a < lim.space → (a : ℤ) ≤ lim.word := fun a ha => by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast ha.le
    linarith
  have hgn := ((ownList S C)[i]).2
  have hsv : ∀ j ≤ 26, ∀ c < n, vb n j + c < lim.space := fun j hj c hc => by
    have := hvs j hj; omega
  have hlo : m (lensB n K b) = ((ownList S C).length : ℤ) := hlm.2.2.1
  have hgm : m (vb n 18 + i) = ((((ownList S C)[i] : Fin n) : ℕ) : ℤ) := hlm.1 i hi
  have hmain : 77 + (Dset S (gam p q) ((ownList S C)[i])).card * (68 + costS n b (gam p q) r) ≤
      costS n b (gam p q) (r + 1) := by
    have hNω : (Dset S (gam p q) ((ownList S C)[i])).card ≤ omegaOf (gam p q) := hDP.hom _ hgG
    have h1 := Nat.mul_le_mul_right (68 + costS n b (gam p q) r) hNω
    have h2 : omegaOf (gam p q) ≤ omegaOf (gam p q) ^ (r + 1) := Nat.le_self_pow (by omega) _
    have h3 := omega_ge (gam p q)
    have h4 : omegaOf (gam p q) * (68 + costS n b (gam p q) r) =
        68 * omegaOf (gam p q) + omegaOf (gam p q) * costS n b (gam p q) r := by ring
    rw [costS_succ]; omega
  unfold bodySrch
  refine Ends.mono ?_ hmain (fun _ h => h)
  refine setLb n K b 0 (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by norm_num)
    (hlw 0 (by norm_num)) (by simp <;> omega) ?_
  refine ldB (lensB n K b + 0) (by simp) (hlsp 0 (by norm_num)) (by simp <;> omega) ?_
  refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
  · intro _
    unfold srchStep
    refine setAV n 18 i (by simp [stdArgs]) (by simp [stdArgs]) (by norm_num) (hvw 18 (by norm_num))
      (ew _ (hsv 18 (by norm_num) i (by omega))) (by simp <;> omega) ?_
    refine ldB (vb n 18 + i) (by simp) (hsv 18 (by norm_num) i (by omega)) (by simp <;> omega) ?_
    refine setAV n 15 _ (by simp [stdArgs]) (by simp [hgm]) (by norm_num) (hvw 15 (by norm_num))
      (ew _ (hsv 15 (by norm_num) _ hgn)) (by simp <;> omega) ?_
    refine ldB (vb n 15 + _) (by simp) (hsv 15 (by norm_num) _ hgn) (by simp <;> omega) ?_
    refine setAV n 14 _ (by simp [stdArgs]) (by simp [hgm]) (by norm_num) (hvw 14 (by norm_num))
      (ew _ (hsv 14 (by norm_num) _ hgn)) (by simp <;> omega) ?_
    refine ldB (vb n 14 + _) (by simp) (hsv 14 (by norm_num) _ hgn) (by simp <;> omega) ?_
    refine setAV n 13 _ (by simp [stdArgs]) (by simp [hgm]) (by norm_num) (hvw 13 (by norm_num))
      (ew _ (hsv 13 (by norm_num) _ hgn)) (by simp <;> omega) ?_
    refine ldB (vb n 13 + _) (by simp) (hsv 13 (by norm_num) _ hgn) (by simp <;> omega) ?_
    refine Ends.setB (by simp [hw0]) (by simp <;> omega) ?_
    refine Ends.mono (loop_run P hS lim d d0 K b p q S C z t i r hok hi hd IH m w hB hinv _
      (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs])
      (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs])
      (by simp [stdArgs]) (by simp [hgm]) (by simp [hsm.crd _ hgG]) (by simp [hsm.dlt _ hgG])
      (by simp [hsm.gsz _ (groups_retained S _ hgG)]) (by simp) (by simp))
      (by simp <;> omega) (fun _ h => h)
  · intro hge
    simp [stdArgs, hlo] at hge
    omega

theorem srch_run (P : Program) (hS : P[iSrch]? = some bodySrch) (hE : P[iEval]? = some bodyEval)
    (hSum : P[iSum]? = some bodySum) (hLoc : SpecLocG P) (hH : SpecHornerG P) (lim : Limits)
    (d0 K b p q : ℕ) (S : Setup n) (C : ℕ) (z : ℤ) (t : ℕ) (hok : Ok lim n K b p q d0)
    (hSb : S.b = b) (hθ : S.θ < 2 * bigM n) (hDP : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (hC1 : 1 ≤ C) (hCK : C < K)
    (ht : t ≤ n) :
    ∀ r i d, (ownList S C).length = i + r → d + r + 2 ≤ lim.depth →
      SrchSpec P lim d n K b p q S C z t i r := by
  intro r
  induction r with
  | zero =>
    intro i d hl hd
    have : i = (ownList S C).length := by omega
    rw [this]
    exact srch_base P hE hSum hLoc hH lim d d0 K b p q S C z t hok hSb hθ hDP hsp hC1 hCK ht hd
  | succ r ih =>
    intro i d hl hd
    exact srch_step P hS lim d d0 K b p q S C z t i r hok hDP (by omega) (by omega)
      (ih (i + 1) (d + 1) (by omega) (by omega))

end IntervalMaxCutEPTAS.Impl.F6
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem ne_bot_enc (a : WithBot ℤ) (h : a ≠ ⊥) : a = ((enc a : ℤ) : WithBot ℤ) := by
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 h
  rw [← hx]; rfl

theorem costS_mono (n b : ℕ) (γ : ℝ) {r r' : ℕ} (h : r ≤ r') : costS n b γ r ≤ costS n b γ r' := by
  unfold costS
  have h1 : omegaOf γ ^ r ≤ omegaOf γ ^ r' := Nat.pow_le_pow_right (by have := omega_ge γ; omega) h
  exact Nat.mul_le_mul h1 (by omega)

def cellRest : Stmt :=
  .set 28 (aL 1) ;; .set 7 (M (v 28)) ;;
  .call iHorner (std5 ++ [aV 19, v 7]) 8 ;;
  .set 28 (aC 5 (v 5)) ;; .set 9 (M (v 28)) ;;
  .set 28 (aC 7 (v 5)) ;; .set 10 (M (v 28)) ;;
  .set 28 (aC 6 (v 5)) ;; .set 11 (M (v 28)) ;;
  .set 11 (v 11 +' v 8 *' (v 9 +' k 1) +' v 10) ;;
  .set 12 (M (v 11)) ;;
  .call iSrch (std5 ++ [v 5, k 0, v 12, v 10]) 0

def bodyCell : Stmt := .call iLists (std5 ++ [v 5]) 6 ;; cellRest

set_option maxHeartbeats 1000000 in
theorem cell_tail (P : Program) (hS : P[iSrch]? = some bodySrch) (hE : P[iEval]? = some bodyEval)
    (hSum : P[iSum]? = some bodySum) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n) (hok : Ok lim n K b p q d0)
    (hSb : S.b = b) (hθ : S.θ < 2 * bigM n) (hDP : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (C : ℕ) (hC1 : 1 ≤ C) (hCK : C < K)
    (m : ℕ → ℤ) (w : Fin n → ℕ) (t : ℕ) (σ : State) (hB : BaseM m n K b S p q C)
    (hinv : InvW S (gam p q) m w)
    (hts : m (cb n K 7 + C) = t) (htW : t ≤ W S C) (hF : F S (gam p q) C w t ≠ ⊥)
    (hd : d + n + 4 ≤ lim.depth)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p)
    (h4 : σ.loc 4 = q) (h5 : σ.loc 5 = C) (hm : σ.mem = m) :
    Ends lim P d cellRest σ (50 * (n + 1) + 192 + costS n b (gam p q) (bigLam b))
      (fun σ' => ∃ (w' : Fin n → ℕ) (z : ℤ), F S (gam p q) C w t = (z : WithBot ℤ) ∧
        InvW S (gam p q) σ'.mem w' ∧ (∀ g, g ∉ own S C → w' g = w g) ∧ SFrame m σ'.mem n K C ∧
        GoodM S (gam p q) K C w' z t σ'.mem) := by
  set γ := gam p q with hγ
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hcell : IsCell n C := ⟨hC1, by omega⟩
  obtain ⟨hγ0, hγ1⟩ := gam_facts p q hok.hp hok.hpq
  obtain ⟨-, hvw, hvs, hlw, hlsp, hcw, -⟩ := okB hok
  have hwd := okW hok
  have hsS := okS hok
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hspw : (lim.space : ℤ) ≤ lim.word := by linarith
  have hlam := hDP.hlam C hcell
  rw [hSb] at hlam
  have hlenO : (ownList S C).length ≤ bigLam b := by
    rw [ownList, Finset.length_sort]; omega
  have hlenR : (recList S C).length ≤ n := sort_len _
  have hlenO' : (ownList S C).length ≤ n := sort_len _
  have hmono := costS_mono n b γ hlenO
  have hw : ∀ g ∈ groups S, w g ∈ Dset S γ g := fun g hg => (hinv g hg).2.2
  have hbd : IsBoundary S γ C w := fun g hg => hw g (recent_groups S C g hg)
  set z := enc (F S γ C w t) with hz
  have hFz : F S γ C w t = (z : WithBot ℤ) := ne_bot_enc _ hF
  obtain ⟨hsm, htm, hlm⟩ := hB
  obtain ⟨hOwn, hRec, hlo, hlr, hNL⟩ := hlm
  have hWC : m (cb n K 5 + C) = (W S C : ℤ) := hsm.wc C hC1 hCK
  obtain ⟨tA1, tA0, tA2, tAE⟩ := htm C hC1 hCK
  set tb := (m (cb n K 6 + C)).toNat with htb
  have htbz : m (cb n K 6 + C) = (tb : ℤ) := by omega
  have tA2' : tb + nRows S γ C * (W S C + 1) ≤ tbl0 n K b + tableTotal S γ := tA2
  set i0 := idxOf S γ (recList S C) w with hi0
  have hi0lt : i0 < nRows S γ C := idxOf_lt' S γ w _ fun g hg =>
    hw g (recent_groups S C g ((mem_recList S C g).1 hg))
  have hWa := W_le S C
  have hroom : tb + i0 * (W S C + 1) + t < tbl0 n K b + tableTotal S γ := by
    have : (i0 + 1) * (W S C + 1) ≤ nRows S γ C * (W S C + 1) := Nat.mul_le_mul_right _ hi0lt
    linarith [this, tA2']
  have hprod : ((recList S C).map (fun g => (Dset S γ g).card)).prod ≤ lim.space := by
    have : nRows S γ C ≤ nRows S γ C * (W S C + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h1 : nRows S γ C ≤ lim.space := by omega
    exact h1
  have hentry : m (tb + i0 * (W S C + 1) + t) = z := tAE w hbd t htW
  have hC0 : (0 : ℤ) ≤ (C : ℤ) := by positivity
  have hWz : (W S C : ℤ) ≤ n := by exact_mod_cast hWa
  have hrz : (tb : ℤ) + (i0 : ℤ) * ((W S C : ℤ) + 1) + (t : ℤ) + 1 ≤ lim.space := by
    have : tb + i0 * (W S C + 1) + t + 1 ≤ lim.space := by omega
    exact_mod_cast this
  have hi0z : (0 : ℤ) ≤ (i0 : ℤ) * ((W S C : ℤ) + 1) := by positivity
  have htbp : (0 : ℤ) ≤ (tb : ℤ) := by positivity
  have htp : (0 : ℤ) ≤ (t : ℤ) := by positivity
  have hA0 : |(W S C : ℤ) + 1| = (W S C : ℤ) + 1 := abs_of_nonneg (by positivity)
  unfold cellRest
  refine setLb n K b 1 h0 h1 h2 (by norm_num) (hlw 1 (by norm_num)) (by simp <;> omega) ?_
  refine ldB (lensB n K b + 1) (by simp) (hlsp 1 (by norm_num)) (by simp <;> omega) ?_
  refine callH hH 19 (recList S C) w hok hSb hθ (by simpa [hm] using hsm) (by simp [h0])
    (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4]) (by simp [hm, hlr])
    (hvw 19 (by norm_num)) (by simpa [hm] using hRec) (by have := hvs 19 (by norm_num); omega)
    (fun g hg => by
      have hgg := recent_groups S C g ((mem_recList S C g).1 hg)
      exact ⟨hgg, by simpa [hm] using (hinv g hgg).2⟩) hprod (by omega)
    (by simp <;> omega) ?_
  refine setC n K 5 (v 5) (C : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h5])
    (by positivity) (by norm_num) (hcw 5 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 5 + C) (by simp) (by unfold cb; omega) (by simp <;> omega) ?_
  refine setC n K 7 (v 5) (C : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h5])
    (by positivity) (by norm_num) (hcw 7 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 7 + C) (by simp) (by unfold cb; omega) (by simp <;> omega) ?_
  refine setC n K 6 (v 5) (C : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h5])
    (by positivity) (by norm_num) (hcw 6 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 6 + C) (by simp) (by unfold cb; omega) (by simp <;> omega) ?_
  refine setV ((tb + i0 * (W S C + 1) + t : ℕ) : ℤ)
    (by simp [hm, htbz, hWC, hts, hA0, abs_le]; constructorm* _ ∧ _ <;> linarith)
    (by simp [hm, htbz, hWC, hts] <;> exact Or.inl rfl) (by simp <;> omega) ?_
  refine ldB (tb + i0 * (W S C + 1) + t) (by simp) (by omega) (by simp <;> omega) ?_
  refine callLast (T := costS n b γ (ownList S C).length)
    (stdArgs n K b p q ++ [(C : ℤ), ((0 : ℕ) : ℤ), z, (t : ℤ)]) m ?_ hS (by omega)
    (by simp [std5, stdArgs, Expr.val, h0, h1, h2, h3, h4, h5, hm, hentry, hts]) (by simp [hm]) ?_
    (by simp [std5, Expr.cost] <;> omega)
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  refine Ends.mono (srch_run P hS hE hSum hLoc hH lim d0 K b p q S C z t hok hSb hθ hDP hsp hC1 hCK
    (by omega) (ownList S C).length 0 (d + 1) (by simp) (by omega) m w
    ⟨hsm, htm, hOwn, hRec, hlo, hlr, hNL⟩ hinv) le_rfl ?_
  rintro σ' ⟨w', hiw, hown, hfr, hres⟩
  refine ⟨w', z, hFz, hiw, fun g hg => hown g (by simpa [mem_ownList] using hg), hfr, ?_⟩
  rcases hres with ⟨-, hg⟩ | ⟨-, hng⟩
  · exact hg
  · exfalso
    obtain ⟨w'', e1, e2, e3⟩ := good_exists S (by rw [hSb]; exact hok.hb) hθ γ hγ0 hγ1 C hcell w hbd
      t htW z hFz
    exact hng w'' (fun g hg => e1 g (by simpa [mem_ownList] using hg))
      (fun g hg => e2 g (by simpa [mem_ownList] using hg)) e3

def CFrame (m m' : ℕ → ℤ) (n K b C : ℕ) : Prop :=
  ∀ a, (a < vb n 16 ∨ vb n 24 ≤ a) → (a < upB n K ∨ upB n K + 2 * b + 8 ≤ a) → TSok n K C a →
    m' a = m a

noncomputable def cellCost (n b : ℕ) (γ : ℝ) : ℕ :=
  500 * (n + b + 1) + 50 * (n + 1) + 200 + costS n b γ (bigLam b)

def CellPost (S : Setup n) (γ : ℝ) (K b C : ℕ) (m : ℕ → ℤ) (w : Fin n → ℕ) (t : ℕ)
    (σ' : State) : Prop :=
  ∃ (w' : Fin n → ℕ) (z : ℤ), F S γ C w t = (z : WithBot ℤ) ∧ InvW S γ σ'.mem w' ∧
    (∀ g, g ∉ own S C → w' g = w g) ∧ CFrame m σ'.mem n K b C ∧ GoodM S γ K C w' z t σ'.mem

set_option maxHeartbeats 1000000 in
theorem cell_run (P : Program) (hS : P[iSrch]? = some bodySrch) (hE : P[iEval]? = some bodyEval)
    (hSum : P[iSum]? = some bodySum) (hL : SpecListsG P) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n) (hok : Ok lim n K b p q d0)
    (hSb : S.b = b) (hθ : S.θ < 2 * bigM n) (hDP : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (C : ℕ) (hC1 : 1 ≤ C) (hCK : C < K)
    (m : ℕ → ℤ) (w : Fin n → ℕ) (t : ℕ) (hsm : StructMem m n K S p q)
    (htm : TablesMem m n K b S (gam p q)) (hinv : InvW S (gam p q) m w)
    (hts : m (cb n K 7 + C) = t) (htW : t ≤ W S C) (hF : F S (gam p q) C w t ≠ ⊥)
    (hd : d + n + 4 ≤ lim.depth) :
    Ends lim P d bodyCell ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), m⟩ (cellCost n b (gam p q))
      (CellPost S (gam p q) K b C m w t) := by
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hsS := okS hok
  obtain ⟨bL, hPL, HL⟩ := hL
  unfold bodyCell cellCost
  refine Ends.callB (T₁ := 500 * (n + b + 1)) (by
      simp only [List.mem_append]
      rintro e (he | he)
      · exact std5_safe e he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; trivial)
    hPL (by omega) (by simp [std5, Expr.cost] <;> omega) ?_
  have hmap : (std5 ++ [v 5]).map (·.val (⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), m⟩ : State)) =
      stdArgs n K b p q ++ [(C : ℤ)] := by simp [std5, stdArgs, Expr.val]
  rw [hmap]
  refine Ends.mono (HL lim (d + 1) d0 n K b p q S m C hok hSb hθ hsm hC1 hCK) le_rfl ?_
  rintro σ1 ⟨o1, r1, lo1, lr1, hNL1, hfr1⟩
  have h24 : vb n 18 + 6 * n = vb n 24 := by unfold vb; ring
  have hout : ∀ a, (a < vb n 18 ∨ vb n 24 ≤ a) → (a < upB n K ∨ upB n K + 2 * b + 8 ≤ a) →
      σ1.mem a = m a := fun a h1 h2 => hfr1 a (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only; omega
    · simp only; omega)
  have hv24 : vb n 24 ≤ cb n K 0 := by unfold vb cb; omega
  have hc7 : cb n K 7 + K = upB n K := by unfold cb upB; ring
  have hc0 : cb n K 0 ≤ cb n K 7 := by unfold cb; omega
  have hv16 : vb n 16 + n = vb n 17 := by unfold vb; ring
  have hv17 : vb n 17 + n = vb n 18 := by unfold vb; ring
  have hsm1 : StructMem σ1.mem n K S p q := sm_frame hsm fun a ha => hout a
    (by rcases ha with ha | ⟨ha1, -⟩
        · left; omega
        · right; omega)
    (by left; rcases ha with ha | ⟨-, ha2⟩
        · unfold vb at ha; unfold upB; omega
        · omega)
  have htm1 : TablesMem σ1.mem n K b S (gam p q) := tm_frame htm fun a ha => hout a
    (by rcases ha with ⟨ha1, -⟩ | ha
        · right; omega
        · right; unfold tbl0 at ha; omega)
    (by rcases ha with ⟨-, ha2⟩ | ha
        · left; omega
        · right; unfold tbl0 at ha; omega)
  have hinv1 : InvW S (gam p q) σ1.mem w := fun g hg => by
    obtain ⟨e1, e2, e3⟩ := hinv g hg
    have hg' := g.2
    refine ⟨?_, ?_, e3⟩
    · rw [hout _ (by left; omega) (by left; unfold vb upB; omega)]; exact e1
    · rw [hout _ (by left; omega) (by left; unfold vb upB; omega)]; exact e2
  have hts1 : σ1.mem (cb n K 7 + C) = t := by
    rw [hout _ (by right; omega) (by left; omega)]; exact hts
  refine Ends.mono (cell_tail P hS hE hSum hLoc hH lim d d0 K b p q S hok hSb hθ hDP hsp C hC1 hCK
    σ1.mem w t _ ⟨hsm1, htm1, o1, r1, lo1, lr1, hNL1⟩ hinv1 hts1 htW hF hd
    (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs]) (by simp [stdArgs])
    (by simp [stdArgs]) (by simp [stdArgs]) rfl) (by simp [std5, Expr.cost]; omega) ?_
  rintro σ' ⟨w', z, hFz, hiw, hown, hfr, hg⟩
  refine ⟨w', z, hFz, hiw, hown, fun a h1 h2 h3 => ?_, hg⟩
  have e1 : a < vb n 16 ∨ vb n 18 ≤ a := by omega
  have e2 : a < vb n 18 ∨ vb n 24 ≤ a := by omega
  rw [hfr a e1 h3]
  exact hout a e2 h2

end IntervalMaxCutEPTAS.Impl.F6
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem bigM_le6 (n : ℕ) : bigM n ≤ 4 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [bigM]
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * n + 1) (by omega)
    show 2 ^ Nat.clog 2 (2 * n + 1) ≤ 4 * n + 1
    have key : 2 ^ Nat.clog 2 (2*n+1) ≤ 2 * 2 ^ (Nat.clog 2 (2*n+1)).pred := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one]; omega)
    omega

theorem Dset_card_le6 (S : Setup n) (γ : ℝ) (g : Fin n) : (Dset S γ g).card ≤ n + 1 := by
  have h : Dset S γ g ⊆ Finset.range (gsize S g + 1) := fun x hx =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (mem_Dset_le S γ g x hx))
  have := Finset.card_le_card h
  rw [Finset.card_range] at this
  have := gsize_le S g
  omega

theorem ddig_gsize (S : Setup n) (γ : ℝ) (g : Fin n) :
    ddig S γ g (gsize S g) = (Dset S γ g).card - 1 := by
  unfold ddig; simp

def initSet : Stmt :=
  .set 28 (aV 13 +' v 6) ;; .set 9 (M (v 28)) ;; .set 28 (aV 16 +' v 6) ;; .store (v 28) (v 9) ;;
  .set 28 (aV 15 +' v 6) ;; .set 9 (M (v 28)) ;; .set 28 (aV 17 +' v 6) ;;
  .store (v 28) (v 9 -' k 1)

def initGrp : Stmt :=
  .set 28 (aV 12 +' v 6) ;; .set 9 (M (v 28)) ;; .ite (v 9 =' v 6) initSet .skip

def initBody : Stmt :=
  .set 28 (aV 8 +' v 6) ;; .set 9 (M (v 28)) ;; .ite (v 9 =' k 0) initGrp .skip

set_option maxHeartbeats 1000000 in
theorem init_body (P : Program) (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n)
    (hok : Ok lim n K b p q d0) (σ : State) (g : Fin n) (h0 : σ.loc 0 = n)
    (h6 : σ.loc 6 = (g : ℕ))
    (hrej : σ.mem (vb n 8 + g) = bit (Rejected S g))
    (hrep : ¬ Rejected S g → σ.mem (vb n 12 + g) = ((rep S g : ℕ) : ℤ))
    (hgsz : ¬ Rejected S g → σ.mem (vb n 13 + g) = (gsize S g : ℤ))
    (hcrd : g ∈ groups S → σ.mem (vb n 15 + g) = ((Dset S (gam p q) g).card : ℤ)) :
    Ends lim P d initBody σ 100 (fun σ' => (∀ i, i ≠ 9 → i ≠ 28 → σ'.loc i = σ.loc i) ∧
      (∀ a, a ≠ vb n 16 + g → a ≠ vb n 17 + g → σ'.mem a = σ.mem a) ∧
      (g ∈ groups S → σ'.mem (vb n 16 + g) = (gsize S g : ℤ) ∧
        σ'.mem (vb n 17 + g) = ((Dset S (gam p q) g).card : ℤ) - 1)) := by
  obtain ⟨haw, hvw, hvs, -, -, -, -⟩ := okB hok
  have hg := g.2
  have hwa : ∀ j ≤ 26, ((vb n j + (g : ℕ) : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    haw _ (by have := hvs j hj; omega)
  have hsa : ∀ j ≤ 26, vb n j + (g : ℕ) < lim.space := fun j hj => by
    have := hvs j hj; omega
  have hv16 : vb n 16 + n = vb n 17 := by unfold vb; ring
  have hcl := Dset_card_le6 S (gam p q) g
  have hcp := Dset_card_pos S (gam p q) g
  have hn1 : ((n : ℕ) : ℤ) + 1 ≤ lim.word := by
    have := haw (n + 1) (by have := hvs 0 (by norm_num); omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by have := haw 0 (by omega); simpa using this
  have hn0 : 0 < n := by omega
  have hne1 : vb n 15 ≠ vb n 16 := by unfold vb; omega
  have hne2 : vb n 17 ≠ vb n 16 := by unfold vb; omega
  have hT17 : (((vb n 17 : ℕ) : ℤ) + ((g : ℕ) : ℤ)).toNat = vb n 17 + g := by omega
  have hT16 : (((vb n 16 : ℕ) : ℤ) + ((g : ℕ) : ℤ)).toNat = vb n 16 + g := by omega
  have hs17 := hsa 17 (by norm_num)
  unfold initBody
  refine setAV n 8 g h0 (by simp [h6]) (by norm_num) (hvw 8 (by norm_num)) (hwa 8 (by norm_num))
    (by norm_num) ?_
  refine ldB (vb n 8 + g) (by simp) (hsa 8 (by norm_num)) (by norm_num) ?_
  refine Ends.iteL (by simp [hw0]) (by simp) ?_ ?_
  · intro hc
    have hnr : ¬ Rejected S g := by
      intro hr; simp [hrej, bit, hr] at hc
    unfold initGrp
    refine setAV n 12 g (by simp [h0]) (by simp [h6]) (by norm_num) (hvw 12 (by norm_num))
      (hwa 12 (by norm_num)) (by simp <;> omega) ?_
    refine ldB (vb n 12 + g) (by simp) (hsa 12 (by norm_num)) (by simp <;> omega) ?_
    refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
    · intro hc2
      have hgr : g ∈ groups S := (groups_iff S g).2 ⟨hnr, Fin.ext (by
        simp [hrep hnr, h6] at hc2; exact_mod_cast hc2)⟩
      unfold initSet
      refine setAV n 13 g (by simp [h0]) (by simp [h6]) (by norm_num) (hvw 13 (by norm_num))
        (hwa 13 (by norm_num)) (by simp <;> omega) ?_
      refine ldB (vb n 13 + g) (by simp) (hsa 13 (by norm_num)) (by simp <;> omega) ?_
      refine setAV n 16 g (by simp [h0]) (by simp [h6]) (by norm_num) (hvw 16 (by norm_num))
        (hwa 16 (by norm_num)) (by simp <;> omega) ?_
      refine storeV (vb n 16 + g) 9 (by simp) (hsa 16 (by norm_num)) (by simp <;> omega) ?_
      refine setAV n 15 g (by simp [h0]) (by simp [h6]) (by norm_num) (hvw 15 (by norm_num))
        (hwa 15 (by norm_num)) (by simp <;> omega) ?_
      refine ldB (vb n 15 + g) (by simp) (hsa 15 (by norm_num)) (by simp <;> omega) ?_
      refine setAV n 17 g (by simp [h0]) (by simp [h6]) (by norm_num) (hvw 17 (by norm_num))
        (hwa 17 (by norm_num)) (by simp <;> omega) ?_
      have e1 : vb n 15 + (g : ℕ) ≠ vb n 16 + g := by unfold vb; omega
      have e2 : vb n 17 + (g : ℕ) ≠ vb n 16 + g := by omega
      have hcz : σ.mem (vb n 15 + g) = ((Dset S (gam p q) g).card : ℤ) := hcrd hgr
      have hcz1 : (0 : ℤ) ≤ ((Dset S (gam p q) g).card : ℤ) - 1 := by
        have : (1 : ℤ) ≤ ((Dset S (gam p q) g).card : ℤ) := by exact_mod_cast hcp
        linarith
      have hcz2 : ((Dset S (gam p q) g).card : ℤ) - 1 ≤ lim.word := by
        have : ((Dset S (gam p q) g).card : ℤ) ≤ (n : ℤ) + 1 := by exact_mod_cast hcl
        linarith
      refine Ends.storeL trivial ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, State.setv_loc, State.setm_mem, State.setv_mem,
          Function.update_apply]
        simp [State.setm, e1, hne1, hcz, abs_le]
        constructorm* _ ∧ _ <;> linarith
      · simp [Limits.Addr, Expr.val]; omega
      · refine ⟨fun i h9 h28 => ?_, fun a ha1 ha2 => ?_, fun _ => ⟨?_, ?_⟩⟩
        · simp [State.setm, State.setv, Function.update_apply, h9, h28]
        · simp [State.setm, State.setv, Function.update_apply, ha1, ha2, hT17, hT16]
        · simp [State.setm, State.setv, Function.update_apply, e2.symm, hgsz hnr, hT17, hT16, hne2, Ne.symm hne2]
        · simp [State.setm, State.setv, Function.update_apply, e1, hcz, hT17, hT16, hne1, hne2]
    · intro hc2
      have hgr : g ∉ groups S := fun hgr => hc2 (by
        have := ((groups_iff S g).1 hgr).2
        simp [hrep hnr, h6, this])
      exact Ends.skip' ⟨fun i h9 h28 => by simp [Function.update_apply, h9, h28],
        fun a _ _ => rfl, fun h => absurd h hgr⟩
  · intro hc
    have hgr : g ∉ groups S := fun hgr => hc (by
      have := groups_retained S g hgr
      simp [hrej, bit, this])
    exact Ends.skip' ⟨fun i h9 h28 => by simp [Function.update_apply, h9, h28],
      fun a _ _ => rfl, fun h => absurd h hgr⟩

def IInv (S : Setup n) (K b p q t : ℕ) (mem0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 5 = t ∧
  σ.loc 6 = j ∧ (∀ a, (a < vb n 16 ∨ vb n 18 ≤ a) → σ.mem a = mem0 a) ∧
  ∀ g : Fin n, (g : ℕ) < j → g ∈ groups S → σ.mem (vb n 16 + g) = (gsize S g : ℤ) ∧
    σ.mem (vb n 17 + g) = ((Dset S (gam p q) g).card : ℤ) - 1

set_option maxHeartbeats 1000000 in
theorem init_step (P : Program) (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n)
    (hok : Ok lim n K b p q d0) (mem0 : ℕ → ℤ) (hsm0 : StructMem mem0 n K S p q) (t j : ℕ)
    (hj : j < n) (σ : State) (hI : IInv S K b p q t mem0 j σ) :
    Ends lim P d initBody σ 100
      (fun σ' => σ'.loc 6 = j ∧ IInv S K b p q t mem0 (j + 1) (σ'.setv 6 (j + 1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hfr, hdone⟩ := hI
  set g : Fin n := ⟨j, hj⟩ with hgdef
  have hv : ∀ i ≤ 15, vb n i + (g : ℕ) < vb n 16 := fun i hi => by
    have : i * n ≤ 15 * n := Nat.mul_le_mul_right n hi
    have := g.2
    unfold vb; nlinarith
  have hv16 : vb n 16 + n = vb n 17 := by unfold vb; ring
  have hv17 : vb n 17 + n = vb n 18 := by unfold vb; ring
  refine Ends.mono (init_body P lim d d0 K b p q S hok σ g h0 (by simp [h6, g])
    (by rw [hfr _ (Or.inl (hv 8 (by norm_num)))]; exact hsm0.rej g)
    (fun h => by rw [hfr _ (Or.inl (hv 12 (by norm_num)))]; exact hsm0.rep g h)
    (fun h => by rw [hfr _ (Or.inl (hv 13 (by norm_num)))]; exact hsm0.gsz g h)
    (fun h => by rw [hfr _ (Or.inl (hv 15 (by norm_num)))]; exact hsm0.crd g h)) le_rfl ?_
  rintro σ' ⟨hloc, hmem, hset⟩
  have hl : ∀ i, i ≠ 9 → i ≠ 28 → σ'.loc i = σ.loc i := hloc
  refine ⟨by rw [hl 6 (by norm_num) (by norm_num)]; exact h6, ?_⟩
  refine ⟨by simp [hl 0 (by norm_num) (by norm_num), h0],
    by simp [hl 1 (by norm_num) (by norm_num), h1], by simp [hl 2 (by norm_num) (by norm_num), h2],
    by simp [hl 3 (by norm_num) (by norm_num), h3], by simp [hl 4 (by norm_num) (by norm_num), h4],
    by simp [hl 5 (by norm_num) (by norm_num), h5], by simp, fun a ha => ?_, fun g' hg' hgr => ?_⟩
  · have hg := g.2
    simp only [State.setv_mem]
    rw [hmem a (by omega) (by omega)]; exact hfr a ha
  · simp only [State.setv_mem]
    by_cases he : (g' : ℕ) = j
    · have : g' = g := Fin.ext he
      subst this; exact hset hgr
    · have hg2 := g'.2
      have hg := g.2
      have hlt : (g' : ℕ) < j := by omega
      rw [hmem _ (by simp [g]; omega) (by simp [g]; omega),
        hmem _ (by simp [g]; omega) (by simp [g]; omega)]
      exact hdone g' hlt hgr

def LocOK (S : Setup n) (γ : ℝ) (C : ℕ) (y : Fin n → ℕ) (ts : ℕ → ℕ) : Prop :=
  F S γ C y (ts C) ≠ ⊥ ∧ ts C ≤ W S C ∧
    (if IsLeaf n C then F S γ C y (ts C) = ((Loc S C y y : ℤ) : WithBot ℤ) ∧ ysize S C y = ts C
     else F S γ C y (ts C) = ((Loc S C y y : ℤ) : WithBot ℤ) +
       childTerm S γ C (2 * C) y y (ts (2 * C)) + childTerm S γ C (2 * C + 1) y y (ts (2 * C + 1)) ∧
       ysize S C y + ts (2 * C) + ts (2 * C + 1) = ts C)

theorem LocOK.agree {S : Setup n} {γ : ℝ} {C : ℕ} {y y' : Fin n → ℕ} {ts : ℕ → ℕ}
    (h : LocOK S γ C y ts) (ha : AgreeLe S C y y') : LocOK S γ C y' ts := by
  have hF := F_agree S γ C y y' (ts C) (ha.mono (Nat.div_le_self C 2))
  have hL := Loc_agree S C y y' ha
  have hY := ysize_agree S C y y' ha
  have h2 : (2 * C) / 2 = C := by omega
  have h3 : (2 * C + 1) / 2 = C := by omega
  have hc0 := childTerm_agree S γ C (2 * C) y y' (ts (2 * C)) (by rw [h2]; exact ha)
  have hc1 := childTerm_agree S γ C (2 * C + 1) y y' (ts (2 * C + 1)) (by rw [h3]; exact ha)
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hF ▸ a1, a2, ?_⟩
  rw [← hF, ← hL, ← hY, ← hc0, ← hc1]; exact a3

theorem LocOK.ts {S : Setup n} {γ : ℝ} {C : ℕ} {y : Fin n → ℕ} {ts ts' : ℕ → ℕ}
    (h : LocOK S γ C y ts) (e0 : ts' C = ts C) (e1 : ts' (2 * C) = ts (2 * C))
    (e2 : ts' (2 * C + 1) = ts (2 * C + 1)) : LocOK S γ C y ts' := by
  unfold LocOK at *; rw [e0, e1, e2]; exact h

theorem frame3 {m0 m : ℕ → ℤ} {x1 l1 x2 l2 x3 l3 a : ℕ}
    (hf : Frame m0 m [(x1, l1), (x2, l2), (x3, l3)]) (h1 : a < x1 ∨ x1 + l1 ≤ a)
    (h2 : a < x2 ∨ x2 + l2 ≤ a) (h3 : a < x3 ∨ x3 + l3 ≤ a) : m a = m0 a :=
  hf a (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption)

theorem frame_base {m0 m : ℕ → ℤ} {K b : ℕ} {S : Setup n} {p q : ℕ} (hK : K = 8 * bigM n)
    (hsm : StructMem m0 n K S p q) (htm : TablesMem m0 n K b S (gam p q))
    (hf : Frame m0 m [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 7, K)]) :
    StructMem m n K S p q ∧ TablesMem m n K b S (gam p q) := by
  have h24 : vb n 16 + 8 * n = vb n 24 := by unfold vb; ring
  have hv24 : vb n 24 ≤ cb n K 0 := by unfold vb cb; omega
  have hc7 : cb n K 7 + K = upB n K := by unfold cb upB; ring
  have hc0 : cb n K 0 ≤ cb n K 7 := by unfold cb; omega
  have hvc : vb n 16 ≤ vb n 24 := by unfold vb; omega
  refine ⟨sm_frame hsm fun a ha => frame3 hf ?_ ?_ ?_, tm_frame htm fun a ha => frame3 hf ?_ ?_ ?_⟩
  · rcases ha with ha | ⟨ha1, -⟩
    · left; exact ha
    · right; omega
  · left; rcases ha with ha | ⟨-, ha2⟩ <;> omega
  · left; rcases ha with ha | ⟨-, ha2⟩ <;> omega
  · right; rcases ha with ⟨ha1, -⟩ | ha
    · omega
    · unfold tbl0 at ha; omega
  · rcases ha with ⟨-, ha2⟩ | ha
    · left; omega
    · right; unfold tbl0 at ha; omega
  · rcases ha with ⟨-, ha2⟩ | ha
    · left; exact ha2
    · right; unfold tbl0 at ha; omega

end IntervalMaxCutEPTAS.Impl.F6
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def RInv (S : Setup n) (K b p q t : ℕ) (mem0 : ℕ → ℤ) (C : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 6 = C ∧
  ∃ (w : Fin n → ℕ) (ts : ℕ → ℕ), ts 1 = t ∧ InvW S (gam p q) σ.mem w ∧
    Frame mem0 σ.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 7, K)] ∧
    (∀ C', IsCell n C' → C ≤ C' → (C' = 1 ∨ C' / 2 < C) →
      σ.mem (cb n K 7 + C') = ts C' ∧ ts C' ≤ W S C' ∧ F S (gam p q) C' w (ts C') ≠ ⊥) ∧
    (∀ C', 1 ≤ C' → C' < C → LocOK S (gam p q) C' w ts)

def cellBody : Stmt := .call iCell (std5 ++ [v 6]) 7

set_option maxHeartbeats 1000000 in
theorem cell_step (P : Program) (hCe : P[iCell]? = some bodyCell)
    (hS : P[iSrch]? = some bodySrch) (hE : P[iEval]? = some bodyEval)
    (hSum : P[iSum]? = some bodySum) (hL : SpecListsG P) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (lim : Limits) (d d0 K b p q : ℕ) (S : Setup n) (hok : Ok lim n K b p q d0)
    (hSb : S.b = b) (hθ : S.θ < 2 * bigM n) (hDP : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (mem0 : ℕ → ℤ)
    (hsm0 : StructMem mem0 n K S p q) (htm0 : TablesMem mem0 n K b S (gam p q)) (t C : ℕ)
    (hC1 : 1 ≤ C) (hCK : C < K) (σ : State) (hI : RInv S K b p q t mem0 C σ)
    (hd : d + n + 5 ≤ lim.depth) :
    Ends lim P d cellBody σ (8 + cellCost n b (gam p q))
      (fun σ' => σ'.loc 6 = C ∧ RInv S K b p q t mem0 (C + 1) (σ'.setv 6 (C + 1))) := by
  have hK := hok.hK
  have hM := F3.bigM_pos n
  obtain ⟨h0, h1, h2, h3, h4, h6, w, ts, hts1, hinv, hfr, hpend, hdone⟩ := hI
  obtain ⟨hsm, htm⟩ := frame_base hK hsm0 htm0 hfr
  have hcell : IsCell n C := ⟨hC1, by omega⟩
  obtain ⟨e1, e2, e3⟩ := hpend C hcell le_rfl (by right; omega)
  have h24 : vb n 16 + 8 * n = vb n 24 := by unfold vb; ring
  have hv24 : vb n 24 ≤ cb n K 0 := by unfold vb cb; omega
  have hc7 : cb n K 7 + K = upB n K := by unfold cb upB; ring
  have hc0 : cb n K 0 ≤ cb n K 7 := by unfold cb; omega
  unfold cellBody
  refine callLast (T := cellCost n b (gam p q)) (stdArgs n K b p q ++ [(C : ℤ)]) σ.mem ?_ hCe
    (by omega) (by simp [std5, stdArgs, Expr.val, h0, h1, h2, h3, h4, h6]) rfl ?_
    (by simp [std5, Expr.cost])
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; trivial
  refine Ends.mono (cell_run P hS hE hSum hL hLoc hH lim (d + 1) d0 K b p q S hok hSb hθ hDP hsp
    C hC1 hCK σ.mem w (ts C) hsm htm hinv e1 e2 e3 (by omega)) le_rfl ?_
  rintro σ' ⟨w', z, hFz, hiw, hown, hcf, hgm⟩
  have hag : ∀ C', C' < C → AgreeLe S C' w w' := fun C' hC' g hg ha =>
    (hown g (fun ho => by have := own_anchor S C g ho; omega)).symm
  have hFC : F S (gam p q) C w' (ts C) = (z : WithBot ℤ) := by
    rw [← F_agree S (gam p q) C w w' (ts C) (hag _ (by omega))]; exact hFz

  have hfr' : Frame mem0 σ'.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 7, K)] := by
    intro a ha
    have ha1 := ha (vb n 16, 8 * n) (by simp)
    have ha2 := ha (upB n K, 2 * b + 8) (by simp)
    have ha3 := ha (cb n K 7, K) (by simp)
    simp only at ha1 ha2 ha3
    rw [hcf a (by omega) ha2 (fun _ => by constructor <;> omega)]
    exact hfr a ha
  refine ⟨by simp [h6], by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4],
    by simp, ?_⟩
  by_cases hleaf : IsLeaf n C
  · have hg := hgm
    unfold GoodM at hg
    rw [if_pos hleaf] at hg
    obtain ⟨hy, hLz⟩ := hg
    have hCl : 4 * bigM n ≤ C := (leaf_iff C hcell).1 hleaf
    refine ⟨w', ts, hts1, hiw, hfr', fun C' hc' hle hor => ?_, fun C' h1' h2' => ?_⟩
    · have hlt : C' / 2 < C := by
        rcases hor with h | h
        · omega
        · have := hc'.2; omega
      obtain ⟨f1, f2, f3⟩ := hpend C' hc' (by omega) (Or.inr hlt)
      refine ⟨?_, f2, ?_⟩
      · show σ'.mem (cb n K 7 + C') = _
        rw [hcf _ (by right; omega) (by left; have := hc'.2; omega) (fun h => by omega)]; exact f1
      · rw [← F_agree S (gam p q) C' w w' (ts C') (hag _ hlt)]; exact f3
    · rcases Nat.lt_or_ge C' C with hlt | hge
      · exact (hdone C' h1' hlt).agree (hag C' hlt)
      · have : C' = C := by omega
        subst this
        refine ⟨by rw [hFC]; exact WithBot.coe_ne_bot, e2, ?_⟩
        rw [if_pos hleaf]
        exact ⟨by rw [hFC, hLz], hy⟩
  · have hg := hgm
    unfold GoodM at hg
    rw [if_neg hleaf] at hg
    obtain ⟨t0, t1, m0, m1, g1, g2, g3, g4, g5, g6⟩ := hg
    have hCl : C < 4 * bigM n := by
      by_contra hc; exact hleaf ((leaf_iff C hcell).2 (by omega))
    set ts' : ℕ → ℕ := Function.update (Function.update ts (2 * C) t0) (2 * C + 1) t1 with hts'
    have hq : ∀ C', C' ≠ 2 * C → C' ≠ 2 * C + 1 → ts' C' = ts C' := fun C' a1 a2 => by
      simp [ts', Function.update_apply, a1, a2]
    have hq0 : ts' (2 * C) = t0 := by simp [ts']
    have hq1 : ts' (2 * C + 1) = t1 := by simp [ts']
    refine ⟨w', ts', by rw [hq 1 (by omega) (by omega)]; exact hts1, hiw, hfr',
      fun C' hc' hle hor => ?_, fun C' h1' h2' => ?_⟩
    · rcases Nat.lt_or_ge (C' / 2) C with hlt | hge
      · obtain ⟨f1, f2, f3⟩ := hpend C' hc' (by omega) (Or.inr hlt)
        rw [hq C' (by omega) (by omega)]
        refine ⟨?_, f2, ?_⟩
        · show σ'.mem (cb n K 7 + C') = _
          rw [hcf _ (by right; omega) (by left; have := hc'.2; omega) (fun h => by omega)]
          exact f1
        · rw [← F_agree S (gam p q) C' w w' (ts C') (hag _ hlt)]; exact f3
      · have hC2 : C' / 2 = C := by
          rcases hor with h | h
          · omega
          · omega
        rcases Nat.even_or_odd' C' with ⟨j, hj | hj⟩
        · have : C' = 2 * C := by omega
          subst this
          exact ⟨by rw [hq0]; exact m0, by rw [hq0]; exact g1, by rw [hq0]; exact g4⟩
        · have : C' = 2 * C + 1 := by omega
          subst this
          exact ⟨by rw [hq1]; exact m1, by rw [hq1]; exact g2, by rw [hq1]; exact g5⟩
    · rcases Nat.lt_or_ge C' C with hlt | hge
      · exact ((hdone C' h1' hlt).agree (hag C' hlt)).ts (hq _ (by omega) (by omega))
          (hq _ (by omega) (by omega)) (hq _ (by omega) (by omega))
      · have : C' = C := by omega
        subst this
        have hqC : ts' C' = ts C' := hq _ (by omega) (by omega)
        refine ⟨by rw [hqC, hFC]; exact WithBot.coe_ne_bot, by rw [hqC]; exact e2, ?_⟩
        rw [if_neg hleaf, hqC, hq0, hq1, hFC]
        exact ⟨g6, g3⟩

theorem bigLam_ge (b : ℕ) : b ≤ bigLam b := by
  unfold bigLam
  have h : 1 ≤ (2 ^ (b + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have h2 : b ≤ 2 * b * (b + 1) := by nlinarith
  calc b ≤ 2 * b * (b + 1) := h2
    _ = 2 * b * (b + 1) * 1 := by ring
    _ ≤ 2 * b * (b + 1) * (2 ^ (b + 1) + 1) ^ 2 := Nat.mul_le_mul_left _ h

theorem arith_cell (A L N b n : ℕ) (hA : 1 ≤ A) (hL : b + 1 ≤ L) (hN : N = n + 1) :
    16 + (500 * (n + b + 1) + 50 * (n + 1) + 200 +
      A * (1000 * (n + 1) + 100 * L ^ 2 + 500 + 200 * L)) ≤ 2566 * (A * L ^ 2 * N) := by
  subst hN
  have hL1 : 1 ≤ L := by omega
  have f0 : n + b + 1 ≤ (n + 1) * L := by nlinarith
  have fL : L ≤ L ^ 2 := by nlinarith
  have fA1 : (n + 1) * L ≤ A * L ^ 2 * (n + 1) := by
    have : (n + 1) * L ≤ (n + 1) * L ^ 2 := Nat.mul_le_mul_left _ fL
    nlinarith
  have fN : n + 1 ≤ A * L ^ 2 * (n + 1) := by nlinarith
  have f1 : 1 ≤ A * L ^ 2 * (n + 1) := by nlinarith
  have fAN : A * (n + 1) ≤ A * L ^ 2 * (n + 1) := by
    have : A * (n + 1) * 1 ≤ A * (n + 1) * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have fAL2 : A * L ^ 2 ≤ A * L ^ 2 * (n + 1) := by nlinarith
  have fA : A ≤ A * L ^ 2 * (n + 1) := by nlinarith
  have fAL : A * L ≤ A * L ^ 2 * (n + 1) := by
    have : A * L ≤ A * L ^ 2 := Nat.mul_le_mul_left _ fL
    nlinarith
  nlinarith

theorem cost_main (n b K : ℕ) (γ : ℝ) (hK : K ≤ 32 * (n + 1)) :
    108 * n + 40 + (K - 1) * (16 + cellCost n b γ) ≤ costDP n b γ := by
  have hA : 1 ≤ omegaOf γ ^ bigLam b := Nat.one_le_pow _ _ (by have := omega_ge γ; omega)
  have hc := arith_cell (omegaOf γ ^ bigLam b) (bigLam b + 1) (n + 1) b n hA
    (by have := bigLam_ge b; omega) rfl
  have hcc : 16 + cellCost n b γ ≤
      2566 * (omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 * (n + 1)) := by
    unfold cellCost costS LeafC; exact hc
  set Y := omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 * (n + 1) with hY
  have hY1 : n + 1 ≤ Y := by
    have : 1 ≤ omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 := by
      have : 1 ≤ (bigLam b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    nlinarith
  have h1 : (K - 1) * (16 + cellCost n b γ) ≤ (32 * (n + 1)) * (2566 * Y) :=
    Nat.mul_le_mul (by omega) hcc
  have h2 : costDP n b γ = 10 ^ 7 * (Y * (n + 1)) + 10 ^ 4 * (n + b + 1) ^ 2 := by
    unfold costDP; rw [hY]; ring
  have h3 : (32 * (n + 1)) * (2566 * Y) = 82112 * (Y * (n + 1)) := by ring
  have h4 : n + 1 ≤ Y * (n + 1) := by nlinarith
  rw [h2]
  omega

end IntervalMaxCutEPTAS.Impl.F6
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

def bodyRecon : Stmt :=
  forL 6 (k 0) (v 0) F6.initBody ;; .set 28 (F6.aC 7 (k 1)) ;; .store (v 28) (v 5) ;;
  forL 6 (k 1) (v 1) F6.cellBody ;; .set 0 (k 0)

def HasRecon (P : Program) : Prop :=
  P[iRecon]? = some bodyRecon ∧ P[F6.iSrch]? = some F6.bodySrch ∧
  P[F6.iSum]? = some F6.bodySum ∧ P[F6.iCell]? = some F6.bodyCell ∧
  P[F6.iEval]? = some F6.bodyEval

end IntervalMaxCutEPTAS.Impl

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem recon_run (P : Program) (hP : HasRecon P) (hL : SpecListsG P) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) (lim : Limits) (d K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (t : ℕ)
    (hok : Ok lim n K b p q d) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hDP : DPFacts S (gam p q)) (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hsm : StructMem mem n K S p q) (htm : TablesMem mem n K b S (gam p q)) (htW : t ≤ W S 1)
    (hF : F S (gam p q) 1 (fun _ => 0) t ≠ ⊥) :
    Ends lim P d bodyRecon ⟨frame (stdArgs n K b p q ++ [(t : ℤ)]), mem⟩ (costDP n b (gam p q))
      (fun σ' => ∃ (y : Fin n → ℕ) (ts : ℕ → ℕ), ts 1 = t ∧ Consist S (gam p q) y ts ∧
        ArrP σ'.mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ)) ∧
        Frame mem σ'.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 7, K)]) := by
  obtain ⟨-, hS, hSum, hCe, hE⟩ := hP
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hsS := okS hok
  obtain ⟨haw, hvw, hvs, hlw, hlsp, hcw, -⟩ := okB hok
  have hKn : K ≤ 32 * (n + 1) := by have := bigM_le6 n; omega
  have hmaster := cost_main n b K (gam p q) hKn
  have hw0 : (0 : ℤ) ≤ lim.word := by have := haw 0 (by omega); simpa using this
  have hw1 : (1 : ℤ) ≤ lim.word := by have := haw 1 (by omega); simpa using this
  have hnw : (n : ℤ) + 1 ≤ lim.word := by
    have := haw (n + 1) (by have := hvs 0 (by norm_num); omega); push_cast at this; exact this
  have hKw : (K : ℤ) + 1 ≤ lim.word := by
    have := haw (K + 1) (by omega); push_cast at this; exact this
  have hfo : forOv (v 1) + (8 + cellCost n b (gam p q)) = 16 + cellCost n b (gam p q) := by
    simp [forOv, Expr.cost]; omega
  have hup : upB n K + 2 * b + 8 ≤ lim.space := by unfold upB; omega
  have hv17 : vb n 17 + n = vb n 18 := by unfold vb; ring
  have h24 : vb n 16 + 8 * n = vb n 24 := by unfold vb; ring
  have h18 : vb n 18 ≤ vb n 24 := by unfold vb; omega
  have hv24 : vb n 24 ≤ cb n K 0 := by unfold vb cb; omega
  have hc7 : cb n K 7 + K = upB n K := by unfold cb upB; ring
  have hc0 : cb n K 0 ≤ cb n K 7 := by unfold cb; omega
  unfold bodyRecon
  refine Ends.forB 0 n 100 (IInv S K b p q t mem) (by simp [Expr.Safe, hw0]) (by simp)
    (Nat.zero_le _) hnw ?_ ?_ ?_ (by simp [Expr.cost, forOv]; omega) ?_
  · refine ⟨by simp [stdArgs], by simp [stdArgs], by simp [stdArgs], by simp [stdArgs],
      by simp [stdArgs], by simp [stdArgs], by simp, fun a _ => rfl, fun g hg => absurd hg (by omega)⟩
  · intro j σ _ _ h
    exact ⟨h.2.2.2.2.2.2.1, trivial, by simp [h.1]⟩
  · intro j σ _ hj h
    exact init_step P lim d d K b p q S hok mem hsm t j hj σ h
  intro σ1 hI1
  obtain ⟨g0, g1, g2, g3, g4, g5, -, gfr, gdone⟩ := hI1
  refine setC n K 7 (k 1) 1 g0 g1 (by simp [Expr.Safe, hw1]) (by simp) (by norm_num) (by norm_num)
    (hcw 7 (by norm_num) 1 (by omega)) (by simp [Expr.cost, forOv]; omega) ?_
  refine storeV (cb n K 7 + 1) 5 (by simp) (by omega) (by simp [Expr.cost, forOv]; omega) ?_
  refine Ends.forB 1 K (8 + cellCost n b (gam p q)) (RInv S K b p q t mem)
    (by simp [Expr.Safe, hw1]) (by simp) (by omega) hKw ?_ ?_ ?_
    (by rw [hfo]; simp [Expr.cost, forOv]; omega) ?_
  ·
    have hm5 : ∀ a, a ≠ cb n K 7 + 1 →
        (((σ1.setv 28 (((cb n K 7 : ℕ) : ℤ) + 1)).setm (cb n K 7 + 1)
          ((σ1.setv 28 (((cb n K 7 : ℕ) : ℤ) + 1)).loc 5)).setv 6 ((1 : ℕ) : ℤ)).mem a = σ1.mem a :=
      fun a ha => by simp [State.setm, Function.update_apply, ha]
    refine ⟨by simp [g0], by simp [g1], by simp [g2], by simp [g3], by simp [g4], by simp,
      fun g => gsize S g, fun _ => t, rfl, fun g hg => ?_, fun a ha => ?_,
      fun C' hc' hle hor => ?_, fun C' h1 h2 => absurd h2 (by omega)⟩
    · have hgg := g.2
      obtain ⟨e1, e2⟩ := gdone g hgg hg
      have hcp := Dset_card_pos S (gam p q) g
      refine ⟨?_, ?_, gsize_mem_Dset S (gam p q) g⟩
      · rw [hm5 _ (by omega)]; exact e1
      · rw [hm5 _ (by omega), e2, ddig_gsize]; push_cast [hcp]; ring
    · have ha1 := ha (vb n 16, 8 * n) (by simp)
      have ha3 := ha (cb n K 7, K) (by simp)
      simp only at ha1 ha3
      rw [hm5 _ (by omega)]
      exact gfr a (by omega)
    · have h1 : C' = 1 := by
        rcases hor with h | h
        · exact h
        · have := hc'.1; omega
      subst h1
      refine ⟨by simp [State.setm, g5], htW, ?_⟩
      rw [← F_agree S (gam p q) 1 (fun _ => 0) (fun g => gsize S g) t (fun g _ hg' => by
        have := anchor_pos S g; omega)]
      exact hF
  · intro j σ _ _ h
    exact ⟨h.2.2.2.2.2.1, trivial, by simp [h.2.1]⟩
  · intro j σ h1 hj h
    exact cell_step P hCe hS hE hSum hL hLoc hH lim d d K b p q S hok hSb hθ hDP hsp mem hsm htm t j
      h1 hj σ h (by have := hok.hdepth; omega)
  intro σ3 hI3
  obtain ⟨-, -, -, -, -, -, w, ts, hts1, hinv, hfr, -, hdone⟩ := hI3
  refine Ends.setL (by simp [Expr.Safe, hw0]) (by rw [hfo]; simp [Expr.cost, forOv]; omega)
    ⟨w, ts, hts1, ⟨fun g hg => (hinv g hg).2.2, fun C hC => ?_⟩, fun g hg => (hinv g hg).1, hfr⟩
  exact hdone C hC.1 (by have := hC.2; omega)

end IntervalMaxCutEPTAS.Impl.F6

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

theorem specRecon (P : Program) (hP : HasRecon P) (hL : SpecListsG P) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) : SpecRecon P :=
  ⟨bodyRecon, hP.1, fun lim d n K b p q S mem t hok hSb hθ hDP hsp hsm htm htW hF =>
    F6.recon_run P hP hL hLoc hH lim d K b p q S mem t hok hSb hθ hDP hsp hsm htm htW hF⟩

end IntervalMaxCutEPTAS.Impl
end


set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light

def progF (m : Stmt) : Program :=
  [m, bodyB, .skip, bodyM, bodyRank, bodyDeg, bodyVert, bodyShift, bodyRound, F3.bodyCells,
   bodyAnchor, F3.bodyGroups, F3.bodyW,
   bodyDP, bodyLists, bodyLoc, bodyHorner, .skip, F5.bodyX, F5.bodyY, F5.bodyBot, F5.bodySum,
   F5.bodyT1, F5.bodyT0, .skip, .skip, .skip, .skip, .skip, .skip,
   bodyArgmax, bodyRecon, F6.bodySrch, F6.bodySum, F6.bodyCell, F6.bodyEval, .skip, .skip, .skip,
   .skip, bodyOutCut, bodyArgBis, bodyBisOut]

theorem progF_specs (m : Stmt) :
    SpecB (progF m) ∧ SpecM (progF m) ∧ SpecRank (progF m) ∧ SpecDeg (progF m) ∧
    SpecVert (progF m) ∧ SpecShift (progF m) ∧ SpecRound (progF m) ∧ SpecCells (progF m) ∧
    SpecAnchor (progF m) ∧ SpecGroups (progF m) ∧ SpecW (progF m) ∧ SpecDP (progF m) ∧
    SpecArgmax (progF m) ∧ SpecRecon (progF m) ∧ SpecOutCut (progF m) ∧
    SpecArgBis (progF m) ∧ SpecBisOut (progF m) := by
  have hL : SpecListsG (progF m) := specListsG _ rfl
  have hLo : SpecLocG (progF m) := specLocG _ rfl
  have hH : SpecHornerG (progF m) := specHornerG _ rfl
  exact ⟨specB _ rfl, specM _ rfl, specRank _ rfl, specDeg _ rfl, specVert _ rfl,
    specShift _ rfl, specRound _ rfl, F3.specCells _ rfl, specAnchor _ rfl, F3.specGroups _ rfl,
    F3.specW _ rfl, specDP _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hL hLo hH, specArgmax _ rfl,
    specRecon _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hL hLo hH, specOutCut _ rfl, specArgBis _ rfl,
    specBisOut _ rfl⟩

theorem progF_cut : CutSpecs (progF mainCut) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -, -⟩ :=
    progF_specs mainCut
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem progF_bis : BisSpecs (progF mainBis) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, h14, -, h16, h17⟩ :=
    progF_specs mainBis
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h16, h14, h17⟩

end IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme in
theorem solution :
    ∃ (P₁ P₂ : Light.Program) (C c : ℕ), ∀ (n p q : ℕ), 0 < p → p < q →
      ∀ {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n), SameComparisons I J →
        (∃ T S : ℕ,
            (T : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            (S : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            Light.Ends ⟨(((n + q + 2) ^ c : ℕ) : ℤ) * (⌈timeF c ((p : ℝ) / q)⌉₊ : ℤ), S, T⟩
              P₁ 0 entry (start (encode J p q)) T (ReportsCut I ((p : ℝ) / q) S)) ∧
        (∃ T S : ℕ,
            (T : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            (S : ℝ) ≤ timeF C ((p : ℝ) / q) * ((n : ℝ) + 1) ^ 2 ∧
            Light.Ends ⟨(((n + q + 2) ^ c : ℕ) : ℤ) * (⌈timeF c ((p : ℝ) / q)⌉₊ : ℤ), S, T⟩
              P₂ 0 entry (start (encode J p q)) T (ReportsBis I ((p : ℝ) / q) S)) :=
  ⟨_, _, IntervalMaxCutEPTAS.Impl.main_abstract _ _ IntervalMaxCutEPTAS.Impl.progF_cut
    IntervalMaxCutEPTAS.Impl.progF_bis⟩
