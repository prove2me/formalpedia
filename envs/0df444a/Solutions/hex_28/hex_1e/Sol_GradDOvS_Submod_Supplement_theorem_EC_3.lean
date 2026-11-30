-- Prove2me | solution 1 for GradDOvS.Submod.Supplement.theorem_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T06:50:54.661579+00:00
-- url     : https://prove2.me/submissions/e40b878c-f7f4-4cd7-9a59-a7e761e3c7eb

import Mathlib
import Definitions.hex_4f.hex_b2.Def_GradDOvS_Submod_Supplement_ConvexExt

open GradDOvS
open GradDOvS.Submod
open GradDOvS.Submod.Supplement

/-- Theorem EC.3, p. ec16 (PDF 54): for an L♮-convex `f` on `X = [N]^d` with convex extension `f̃`
on `[1, N]^d` and a constant `c > 0`, `f` has indifference zone `c` (so `f ∈ MC_c`) if and only if
`f̃` satisfies the weak sharp minimum condition on `[1, N]^d` with `κ = c⁻¹` (in the `ℓ∞` norm). -/
theorem solution (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) (f : (Fin d → ℤ) → ℝ)
    (hf : LNatConvexOn d N f) (c : ℝ) (hc : 0 < c) :
    HasIndifferenceZone d N f c ↔ IsWSM (realBox d N) (convexExt N f) c⁻¹ := by
      classical
      -- Abel summation positivity
      have abel : ∀ (a w : ℕ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
          (∀ k, w (k+1) ≤ w k) → ∀ n, a (n+1) * w n ≤
            a 0 + ∑ k ∈ Finset.range (n+1), (a (k+1) - a k) * w k := by
        intro a w ha hw0 hw1 hwa n
        induction n with
        | zero =>
          simp only [zero_add, Finset.sum_range_one]
          nlinarith [mul_nonneg (ha 0) (sub_nonneg.mpr (hw1 0))]
        | succ n ih =>
          rw [Finset.sum_range_succ]
          nlinarith [mul_nonneg (ha (n+1)) (sub_nonneg.mpr (hwa n)), ih]
      have mono : ∀ (a b w : ℕ → ℝ), (∀ k, b k ≤ a k) → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
          (∀ k, w (k+1) ≤ w k) → ∀ n, 1 ≤ n →
            b 0 + ∑ k ∈ Finset.range n, (b (k+1) - b k) * w k
              ≤ a 0 + ∑ k ∈ Finset.range n, (a (k+1) - a k) * w k := by
        intro a b w hab hw0 hw1 hwa n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h := abel (fun k => a k - b k) w (fun k => sub_nonneg.mpr (hab k)) hw0 hw1 hwa m
        have e : (a 0 - b 0) + ∑ k ∈ Finset.range (m+1), ((a (k+1) - b (k+1)) - (a k - b k)) * w k
            = (a 0 + ∑ k ∈ Finset.range (m+1), (a (k+1) - a k) * w k)
              - (b 0 + ∑ k ∈ Finset.range (m+1), (b (k+1) - b k) * w k) := by
          simp only [sub_mul, Finset.sum_sub_distrib]; ring
        have hpos : 0 ≤ (a (m+1) - b (m+1)) * w m := mul_nonneg (sub_nonneg.mpr (hab _)) (hw0 m)
        linarith
      -- midpoints
      have mid : ∀ s : ℤ, ⌈((s:ℝ))/2⌉ + ⌊((s:ℝ))/2⌋ = s ∧ ⌊((s:ℝ))/2⌋ ≤ ⌈((s:ℝ))/2⌉ ∧
          ⌈((s:ℝ))/2⌉ ≤ ⌊((s:ℝ))/2⌋ + 1 := by
        intro s
        have h1 := Int.floor_le ((s:ℝ)/2)
        have h2 := Int.lt_floor_add_one ((s:ℝ)/2)
        have h3 := Int.le_ceil ((s:ℝ)/2)
        have h4 := Int.ceil_lt_add_one ((s:ℝ)/2)
        have g1 : 2 * ⌊((s:ℝ))/2⌋ ≤ s := by
          have : ((2 * ⌊((s:ℝ))/2⌋ : ℤ) : ℝ) ≤ s := by push_cast; linarith
          exact_mod_cast this
        have g2 : s < 2 * ⌊((s:ℝ))/2⌋ + 2 := by
          have : (s:ℝ) < ((2 * ⌊((s:ℝ))/2⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have g3 : s ≤ 2 * ⌈((s:ℝ))/2⌉ := by
          have : (s:ℝ) ≤ ((2 * ⌈((s:ℝ))/2⌉ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have g4 : 2 * ⌈((s:ℝ))/2⌉ < s + 2 := by
          have : ((2 * ⌈((s:ℝ))/2⌉ : ℤ) : ℝ) < ((s + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      -- discrete sharpness
      have disc : ∀ xs ∈ latticeBox d N, (∀ x ∈ latticeBox d N, x ≠ xs → f xs + c ≤ f x) →
          ∀ z ∈ latticeBox d N, ∀ i, c * |((z i - xs i : ℤ) : ℝ)| ≤ f z - f xs := by
        intro xs hxs hIZ
        have key : ∀ m : ℕ, ∀ z ∈ latticeBox d N, (∀ i, |z i - xs i| ≤ (m:ℤ)) →
            ∀ i, c * |((z i - xs i : ℤ) : ℝ)| ≤ f z - f xs := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ih =>
            intro z hz hzm i
            by_cases hzx : z = xs
            · subst hzx; simp
            by_cases hm : m ≤ 1
            · have h1 := hIZ z hz hzx
              have : |((z i - xs i : ℤ) : ℝ)| ≤ 1 := by
                have h2 := hzm i
                have : |z i - xs i| ≤ 1 := le_trans h2 (by exact_mod_cast hm)
                exact_mod_cast this
              nlinarith
            · have huv : ∀ j, midCeil z xs j + midFloor z xs j = z j + xs j ∧
                  midFloor z xs j ≤ midCeil z xs j ∧ midCeil z xs j ≤ midFloor z xs j + 1 :=
                fun j => mid (z j + xs j)
              have huB : midCeil z xs ∈ latticeBox d N := by
                intro j; have := huv j; have := hz j; have := hxs j; constructor <;> omega
              have hvB : midFloor z xs ∈ latticeBox d N := by
                intro j; have := huv j; have := hz j; have := hxs j; constructor <;> omega
              have hum : ∀ j, |midCeil z xs j - xs j| ≤ ((m-1 : ℕ) : ℤ) := by
                intro j; have := huv j; have h2 := hzm j; rw [abs_le] at h2 ⊢
                push_cast [show 1 ≤ m by omega]; constructor <;> omega
              have hvm : ∀ j, |midFloor z xs j - xs j| ≤ ((m-1 : ℕ) : ℤ) := by
                intro j; have := huv j; have h2 := hzm j; rw [abs_le] at h2 ⊢
                push_cast [show 1 ≤ m by omega]; constructor <;> omega
              have IHu := ih (m-1) (by omega) _ huB hum i
              have IHv := ih (m-1) (by omega) _ hvB hvm i
              have hL := hf z hz xs hxs
              have habs : |((z i - xs i : ℤ) : ℝ)| = |((midCeil z xs i - xs i : ℤ) : ℝ)|
                  + |((midFloor z xs i - xs i : ℤ):ℝ)| := by
                have : |z i - xs i| = |midCeil z xs i - xs i| + |midFloor z xs i - xs i| := by
                  have := huv i
                  rcases le_total (xs i) (z i) with h | h
                  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
                    omega
                  · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
                    omega
                exact_mod_cast this
              rw [habs, mul_add]; linarith
        intro z hz i
        refine key N z hz (fun j => ?_) i
        have := hz j; have := hxs j; rw [abs_le]; constructor <;> omega
      have hcast : ∀ z ∈ latticeBox d N, (fun j => (z j : ℝ)) ∈ realBox d N := by
        intro z hz
        refine ⟨fun j => ?_, fun j => ?_⟩
        · show (1:ℝ) ≤ (z j : ℝ); exact_mod_cast (hz j).1
        · show (z j : ℝ) ≤ (N:ℝ); exact_mod_cast (hz j).2
      -- representation
      have hrep : ∀ x ∈ realBox d N, ∃ (y : Fin d → ℤ) (α : Equiv.Perm (Fin d)) (w : ℕ → ℝ),
          (∀ k, nbrPt y α k ∈ latticeBox d N) ∧ (∀ j, 0 ≤ x j - y j ∧ x j - y j ≤ 1) ∧
          (∀ k, 0 ≤ w k) ∧ (∀ k, w k ≤ 1) ∧ (∀ k, w (k+1) ≤ w k) ∧ (∀ k, d ≤ k → w k = 0) ∧
          (∀ j, w (α.symm j : ℕ) = x j - y j) ∧
          convexExt N f x = f (nbrPt y α 0) +
            ∑ k ∈ Finset.range d, (f (nbrPt y α (k+1)) - f (nbrPt y α k)) * w k := by
        intro x hx
        have hx1 : ∀ j, 1 ≤ x j := fun j => hx.1 j
        have hx2 : ∀ j, x j ≤ N := fun j => hx.2 j
        set y := cubeBase N x with hy
        set r : Fin d → ℝ := fun i => x i - ((y i : ℤ) : ℝ) with hr
        set α := canonPerm r with hα
        have hyb : ∀ j, 1 ≤ y j ∧ y j ≤ (N:ℤ) - 1 := by
          intro j; simp only [hy, cubeBase]; constructor
          · exact le_max_left _ _
          · exact max_le (by omega) (min_le_left _ _)
        have hr01 : ∀ j, 0 ≤ x j - y j ∧ x j - y j ≤ 1 := by
          intro j
          have hf1 : (1:ℤ) ≤ ⌊x j⌋ := Int.le_floor.mpr (by simpa using hx1 j)
          have hfl := Int.floor_le (x j)
          have hfl2 := Int.lt_floor_add_one (x j)
          have hyj : y j = max 1 (min ((N:ℤ)-1) ⌊x j⌋) := rfl
          constructor
          · have : y j ≤ ⌊x j⌋ := by rw [hyj]; exact max_le hf1 (min_le_right _ _)
            have : (y j : ℝ) ≤ ⌊x j⌋ := by exact_mod_cast this
            linarith
          · by_cases h : ⌊x j⌋ ≤ (N:ℤ) - 1
            · have : ⌊x j⌋ ≤ y j := by rw [hyj]; exact le_max_of_le_right (le_min h le_rfl)
              have : (⌊x j⌋:ℝ) ≤ y j := by exact_mod_cast this
              linarith
            · have : (N:ℤ) - 1 ≤ y j := by
                rw [hyj]; exact le_max_of_le_right (le_min le_rfl (by omega))
              have : ((((N:ℤ) - 1 : ℤ)) : ℝ) ≤ (y j : ℝ) := by exact_mod_cast this
              have := hx2 j
              push_cast at *; linarith
        have hanti : Antitone (r ∘ α) := by
          have hm := Tuple.monotone_sort (fun i => - r i)
          intro a b hab
          have := hm hab
          simp only [Function.comp] at this ⊢
          have e : α = Tuple.sort (fun i => - r i) := rfl
          rw [e]; linarith
        let w : ℕ → ℝ := fun k => if h : k < d then r (α ⟨k, h⟩) else 0
        refine ⟨y, α, w, ?_, hr01, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k j; simp only [nbrPt]; have := hyb j; split_ifs <;> constructor <;> omega
        · intro k; simp only [w]; split_ifs
          · exact (hr01 _).1
          · exact le_rfl
        · intro k; simp only [w]; split_ifs
          · exact (hr01 _).2
          · norm_num
        · intro k; simp only [w]; split_ifs with h1 h2 h2
          · exact hanti (show (⟨k,h2⟩ : Fin d) ≤ ⟨k+1, h1⟩ from Fin.mk_le_mk.mpr (by omega))
          · omega
          · exact (hr01 _).1
          · exact le_rfl
        · intro k hk; simp only [w]; rw [dif_neg (by omega)]
        · intro j; simp only [w]; rw [dif_pos (α.symm j).isLt]; simp [r]
        · simp only [convexExt, localLovasz]
          rw [← Fin.sum_univ_eq_sum_range (fun k => (f (nbrPt y α (k+1)) - f (nbrPt y α k)) * w k) d]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          simp only [w, dif_pos k.isLt, Fin.eta, r]
          rfl
      -- lattice points
      have hlat : ∀ z ∈ latticeBox d N, convexExt N f (fun j => (z j : ℝ)) = f z := by
        intro z hz
        obtain ⟨y, α, w, hnb, hr01, hw0, hw1, hwa, hwd, hwα, heq⟩ := hrep _ (hcast z hz)
        rw [heq]
        have hint : ∀ j, (z j - y j = 0 ∨ z j - y j = 1) := by
          intro j
          have h := hr01 j
          have h1 : (0:ℤ) ≤ z j - y j := by
            have : ((0:ℤ):ℝ) ≤ ((z j - y j : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have h2 : z j - y j ≤ 1 := by
            have : ((z j - y j : ℤ) : ℝ) ≤ ((1:ℤ):ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        have hw01 : ∀ k, w k = 0 ∨ w k = 1 := by
          intro k
          by_cases hk : k < d
          · have h := hwα (α ⟨k, hk⟩)
            simp only [Equiv.symm_apply_apply] at h
            rcases hint (α ⟨k,hk⟩) with h' | h'
            · left; rw [h]
              have : ((z (α ⟨k,hk⟩) - y (α ⟨k,hk⟩) : ℤ) : ℝ) = 0 := by rw [h']; simp
              push_cast at this; exact this
            · right; rw [h]
              have : ((z (α ⟨k,hk⟩) - y (α ⟨k,hk⟩) : ℤ) : ℝ) = 1 := by rw [h']; simp
              push_cast at this; exact this
          · left; exact hwd k (by omega)
        have hex : ∃ n, w n = 0 := ⟨d, hwd d le_rfl⟩
        have hmw : w (Nat.find hex) = 0 := Nat.find_spec hex
        have hlt : ∀ k < Nat.find hex, w k = 1 := fun k hk => (hw01 k).resolve_left (Nat.find_min hex hk)
        have hge : ∀ k, Nat.find hex ≤ k → w k = 0 := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hmw
          | succ k hk ih => have := hwa k; have := hw0 (k+1); linarith
        have hmd : Nat.find hex ≤ d := Nat.find_min' hex (hwd d le_rfl)
        have hT1 : ∀ n ≤ Nat.find hex, f (nbrPt y α 0) +
            ∑ k ∈ Finset.range n, (f (nbrPt y α (k+1)) - f (nbrPt y α k)) * w k = f (nbrPt y α n) := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih (by omega), hlt n (by omega)]; ring
        have hT2 : ∀ n, Nat.find hex ≤ n → f (nbrPt y α 0) +
            ∑ k ∈ Finset.range n, (f (nbrPt y α (k+1)) - f (nbrPt y α k)) * w k
            = f (nbrPt y α 0) + ∑ k ∈ Finset.range (Nat.find hex),
              (f (nbrPt y α (k+1)) - f (nbrPt y α k)) * w k := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => rfl
          | succ n hn ih => rw [Finset.sum_range_succ, ← add_assoc, ih, hge n hn]; ring
        rw [hT2 d hmd, hT1 _ le_rfl]
        congr 1
        funext j
        simp only [nbrPt]
        have hwj := hwα j
        by_cases h : ((α.symm j : Fin d) : ℕ) < Nat.find hex
        · rw [if_pos h]
          rw [hlt _ h] at hwj
          have : ((z j - y j : ℤ):ℝ) = ((1:ℤ):ℝ) := by push_cast; linarith
          have : z j - y j = 1 := by exact_mod_cast this
          omega
        · rw [if_neg h]
          rw [hge _ (by omega)] at hwj
          have : ((z j - y j : ℤ):ℝ) = ((0:ℤ):ℝ) := by push_cast; linarith
          have : z j - y j = 0 := by exact_mod_cast this
          omega
      constructor
      · rintro ⟨xs, hxs, hIZ⟩
        have hD := disc xs hxs hIZ
        have hmain : ∀ x ∈ realBox d N, ∀ i, c * |x i - (xs i : ℝ)| ≤ convexExt N f x - f xs := by
          intro x hx i
          obtain ⟨y, α, w, hnb, hr01, hw0, hw1, hwa, hwd, hwα, heq⟩ := hrep x hx
          have hs : ∀ s : ℝ, |s| ≤ 1 → c * s * (x i - xs i) ≤ convexExt N f x - f xs := by
            intro s hs
            let b : ℕ → ℝ := fun k => f xs + c * s * (((nbrPt y α k i : ℤ) : ℝ) - xs i)
            let a : ℕ → ℝ := fun k => f (nbrPt y α k)
            have hba : ∀ k, b k ≤ a k := by
              intro k
              have h1 := hD _ (hnb k) i
              have h2 : s * (((nbrPt y α k i : ℤ) : ℝ) - xs i) ≤ |((nbrPt y α k i - xs i : ℤ) : ℝ)| := by
                push_cast
                calc s * _ ≤ |s * (((nbrPt y α k i : ℤ) : ℝ) - xs i)| := le_abs_self _
                  _ = |s| * |(((nbrPt y α k i : ℤ) : ℝ) - xs i)| := abs_mul _ _
                  _ ≤ 1 * |(((nbrPt y α k i : ℤ) : ℝ) - xs i)| := by gcongr
                  _ = _ := one_mul _
              simp only [a, b]
              have := mul_le_mul_of_nonneg_left h2 hc.le
              nlinarith
            have hM := mono a b w hba hw0 hw1 hwa d hd
            have hTb : b 0 + ∑ k ∈ Finset.range d, (b (k+1) - b k) * w k
                = f xs + c * s * (x i - xs i) := by
              have hb0 : b 0 = f xs + c * s * ((y i : ℝ) - xs i) := by simp [b, nbrPt]
              have hsum : ∑ k ∈ Finset.range d, (b (k+1) - b k) * w k = c * s * (x i - y i) := by
                rw [Finset.sum_eq_single ((α.symm i : Fin d) : ℕ)]
                · simp only [b, nbrPt]
                  rw [if_pos (by omega), if_neg (lt_irrefl _), hwα i]; push_cast; ring
                · intro k _ hk
                  simp only [b, nbrPt]
                  have e : (if ((α.symm i : Fin d) : ℕ) < k + 1 then (1:ℤ) else 0)
                      = if ((α.symm i : Fin d):ℕ) < k then 1 else 0 := by
                    split_ifs <;> first | rfl | omega
                  rw [e]; ring
                · intro h; exact absurd (Finset.mem_range.mpr (α.symm i).isLt) h
              rw [hb0, hsum]; ring
            rw [heq]; simp only [a] at hM; linarith
          have h1 := hs 1 (by simp)
          have h2 := hs (-1) (by simp)
          rcases abs_cases (x i - xs i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
        refine ⟨inv_pos.mpr hc, fun j => (xs j : ℝ), hcast xs hxs, ?_, ?_⟩
        · intro x hx hne
          rw [hlat xs hxs]
          obtain ⟨i, hi⟩ : ∃ i, x i ≠ xs i := by
            by_contra h; push Not at h; exact hne (funext h)
          have := hmain x hx i
          have : 0 < |x i - xs i| := abs_pos.mpr (sub_ne_zero.mpr hi)
          nlinarith
        · intro x hx
          rw [hlat xs hxs]
          have h0 := hmain x hx ⟨0, by omega⟩
          have hR : 0 ≤ convexExt N f x - f xs := le_trans (by positivity) h0
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
          intro i
          rw [Real.norm_eq_abs]
          have := hmain x hx i
          simp only [Pi.sub_apply]
          rw [le_inv_mul_iff₀ hc]
          exact this
      · rintro ⟨hκ, xs, hxs, hstrict, hineq⟩
        have hfin : (latticeBox d N).Finite := by
          have : latticeBox d N = Set.Icc (fun _ => (1:ℤ)) (fun _ => (N:ℤ)) := by
            ext z; simp [latticeBox, Pi.le_def, forall_and]
          rw [this]; exact Set.finite_Icc _ _
        have hne : (latticeBox d N).Nonempty := ⟨fun _ => 1, fun j => ⟨le_rfl, by show (1:ℤ) ≤ N; omega⟩⟩
        obtain ⟨z0, hz0, hz0min⟩ := Set.exists_min_image _ f hfin hne
        have hge : f z0 ≤ convexExt N f xs := by
          obtain ⟨y, α, w, hnb, hr01, hw0, hw1, hwa, hwd, hwα, heq⟩ := hrep xs hxs
          have hM := mono (fun k => f (nbrPt y α k)) (fun _ => f z0) w
            (fun k => hz0min _ (hnb k)) hw0 hw1 hwa d hd
          rw [heq]; simpa using hM
        have hxs_eq : xs = fun j => (z0 j : ℝ) := by
          by_contra hne'
          have := hstrict _ (hcast z0 hz0) (Ne.symm hne')
          rw [hlat z0 hz0] at this; linarith
        subst hxs_eq
        refine ⟨z0, hz0, fun x hx hxne => ?_⟩
        have h := hineq _ (hcast x hx)
        rw [hlat x hx, hlat z0 hz0] at h
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ z0 i := by
          by_contra h'; push Not at h'; exact hxne (funext h')
        have h1 : (1:ℝ) ≤ ‖(fun j => (x j:ℝ)) - fun j => (z0 j : ℝ)‖ := by
          refine le_trans ?_ (norm_le_pi_norm _ i)
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          have : (1:ℤ) ≤ |x i - z0 i| := Int.one_le_abs (sub_ne_zero.mpr hi)
          have : ((1:ℤ):ℝ) ≤ ((|x i - z0 i| : ℤ):ℝ) := by exact_mod_cast this
          push_cast at this; exact this
        have := le_trans h1 h
        rw [le_inv_mul_iff₀ hc] at this; linarith
