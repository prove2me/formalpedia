-- Prove2me | solution 1 for GradDOvS.Submod.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T06:50:40.687718+00:00
-- url     : https://prove2.me/submissions/e7f79b3a-08f5-4735-9df1-8a3966ae92c6

import Mathlib
import Definitions.hex_4f.hex_b2.Def_GradDOvS_Submod_Supplement_ConvexExt

open GradDOvS
open GradDOvS.Submod
open GradDOvS.Submod.Supplement

/-- Theorem 3, p. 22: for an L♮-convex `f` on `X = [N]^d`, the piecewise Lovász extension `f̃` of (7)
is well defined — every point of `[1, N]^d` lies in some hypercube `C_y`, and for every hypercube
`C_y` containing `x` and every consistent permutation `α` of `x - y` the local formula `f̃_y(x)` equals
`f̃(x)` — and `f̃` is convex on `conv(X) = [1, N]^d`. -/
theorem solution (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) (f : (Fin d → ℤ) → ℝ)
    (hf : LNatConvexOn d N f) :
    (∀ x ∈ realBox d N, ∃ y ∈ cubeBases d N, x ∈ cube y) ∧
    (∀ y ∈ cubeBases d N, ∀ x ∈ cube y, ∀ α : Equiv.Perm (Fin d),
        IsConsistentPerm (fun i => x i - ((y i : ℤ) : ℝ)) α →
          convexExt N f x = localLovasz f y α x) ∧
    ConvexOn ℝ (realBox d N) (convexExt N f) := by
      classical
      have CK : ∀ a : ℤ, a ≤ 2 * ⌈(a:ℝ)/2⌉ ∧ 2 * ⌈(a:ℝ)/2⌉ ≤ a + 1 := by
        intro a
        have h1 := Int.le_ceil ((a:ℝ)/2)
        have h2 := Int.ceil_lt_add_one ((a:ℝ)/2)
        constructor
        · have : (a:ℝ) ≤ ((2 * ⌈(a:ℝ)/2⌉ : ℤ):ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((2 * ⌈(a:ℝ)/2⌉ : ℤ):ℝ) < ((a + 2 : ℤ):ℝ) := by push_cast; linarith
          have := (Int.cast_lt (R := ℝ)).mp this
          omega
      have FK : ∀ a : ℤ, 2 * ⌊(a:ℝ)/2⌋ ≤ a ∧ a ≤ 2 * ⌊(a:ℝ)/2⌋ + 1 := by
        intro a
        have h1 := Int.floor_le ((a:ℝ)/2)
        have h2 := Int.lt_floor_add_one ((a:ℝ)/2)
        constructor
        · have : ((2 * ⌊(a:ℝ)/2⌋ : ℤ):ℝ) ≤ (a:ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((a : ℤ):ℝ) < ((2 * ⌊(a:ℝ)/2⌋ + 2 : ℤ):ℝ) := by push_cast; linarith
          have := (Int.cast_lt (R := ℝ)).mp this
          omega
      have MC : ∀ p q : Fin d → ℤ, ∀ j, p j + q j ≤ 2 * midCeil p q j ∧ 2 * midCeil p q j ≤ p j + q j + 1 :=
        fun p q j => CK (p j + q j)
      have MF : ∀ p q : Fin d → ℤ, ∀ j, 2 * midFloor p q j ≤ p j + q j ∧ p j + q j ≤ 2 * midFloor p q j + 1 :=
        fun p q j => FK (p j + q j)
      have hMX : ∀ p ∈ latticeBox d N, ∀ q ∈ latticeBox d N,
          midCeil p q ∈ latticeBox d N ∧ midFloor p q ∈ latticeBox d N := by
        intro p hp q hq
        constructor
        · intro j
          have := MC p q j; have := hp j; have := hq j
          constructor <;> omega
        · intro j
          have := MF p q j; have := hp j; have := hq j
          constructor <;> omega
      -- Part 1
      have hbase : ∀ x ∈ realBox d N, cubeBase N x ∈ cubeBases d N ∧ x ∈ cube (cubeBase N x) := by
        intro x hx
        have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
        constructor
        · intro i
          simp only [cubeBase]
          constructor
          · exact le_max_left _ _
          · exact max_le (by omega) (min_le_left _ _)
        · intro i
          have h1 : (1:ℝ) ≤ x i := hx.1 i
          have h2 : x i ≤ (N:ℝ) := hx.2 i
          have f1 : (1:ℤ) ≤ ⌊x i⌋ := Int.le_floor.mpr (by simpa using h1)
          have f2 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le _
          have f3 : x i < ⌊x i⌋ + 1 := Int.lt_floor_add_one _
          have f4 : ⌊x i⌋ ≤ (N:ℤ) := by
            have : (⌊x i⌋ : ℝ) ≤ ((N:ℤ):ℝ) := by push_cast; linarith
            exact_mod_cast this
          simp only [cubeBase]
          rcases (show max 1 (min ((N:ℤ) - 1) ⌊x i⌋) = ⌊x i⌋ ∨
              (max 1 (min ((N:ℤ) - 1) ⌊x i⌋) = (N:ℤ) - 1 ∧ ⌊x i⌋ = N) by omega) with h | ⟨h, h'⟩
          · rw [h]; exact ⟨f2, f3.le⟩
          · rw [h]
            have : (⌊x i⌋:ℝ) = (N:ℝ) := by exact_mod_cast h'
            push_cast; constructor <;> linarith
      have REIDX : ∀ (α : Equiv.Perm (Fin d)) (D z w : Fin d → ℝ),
          ∑ k, D k * (z (α k) - w (α k)) = ∑ j, D (α.symm j) * (z j - w j) := by
        intro α D z w
        rw [← Equiv.sum_comp α.symm (fun k => D k * (z (α k) - w (α k)))]
        simp
      have AFF : ∀ (c : ℝ) (a w : Fin d → ℝ) (y' : Fin d → ℤ) (α' : Equiv.Perm (Fin d)) (x : Fin d → ℝ),
          localLovasz (fun q => c + ∑ j, a j * (((q j : ℤ):ℝ) - w j)) y' α' x = c + ∑ j, a j * (x j - w j) := by
        intro c a w y' α' x
        simp only [localLovasz]
        have hstep : ∀ k : Fin d, (c + ∑ j, a j * (((nbrPt y' α' ((k:ℕ)+1) j : ℤ):ℝ) - w j)) -
            (c + ∑ j, a j * (((nbrPt y' α' (k:ℕ) j : ℤ):ℝ) - w j)) = a (α' k) := by
          intro k
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (α' k)]
          · simp [nbrPt] <;> ring
          · intro j _ hj
            have hne : ((α'.symm j : Fin d) : ℕ) ≠ (k:ℕ) := by
              intro h; exact hj (α'.symm_apply_eq.mp (Fin.ext h))
            by_cases h1 : ((α'.symm j : Fin d) : ℕ) < k
            · have h2 : ((α'.symm j : Fin d) : ℕ) < k + 1 := by omega
              simp [nbrPt, h1, h2]
            · have h2 : ¬ ((α'.symm j : Fin d) : ℕ) < k + 1 := by omega
              simp [nbrPt, h1, h2]
          · simp
        simp_rw [hstep]
        have h0 : ∀ j, nbrPt y' α' 0 j = y' j := by intro j; simp [nbrPt]
        try simp only [h0]
        rw [Equiv.sum_comp α' (fun j => a j * (x j - ((y' j:ℤ):ℝ))), add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have LIN : ∀ (g1 g2 : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) (α : Equiv.Perm (Fin d)) (x : Fin d → ℝ),
          localLovasz g1 y α x - localLovasz g2 y α x = localLovasz (fun q => g1 q - g2 q) y α x := by
        intro g1 g2 y α x
        simp only [localLovasz]
        rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) from fun A B C D => by ring,
          ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have AFFIN : ∀ (y : Fin d → ℤ) (α : Equiv.Perm (Fin d)) (x z : Fin d → ℝ) (a b : ℝ), a + b = 1 →
          localLovasz f y α (a • x + b • z) = a * localLovasz f y α x + b * localLovasz f y α z := by
        intro y α x z a b hab
        simp only [localLovasz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have hb : b = 1 - a := by linarith
        subst hb
        have : ∀ k : Fin d, (f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) *
            (a * x (α k) + (1 - a) * z (α k) - ((y (α k) : ℤ) : ℝ)) =
            a * ((f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) * (x (α k) - ((y (α k) : ℤ) : ℝ))) +
            (1 - a) * ((f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) * (z (α k) - ((y (α k) : ℤ) : ℝ))) := by
          intro k; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib]
        ring
      have Q : ∀ g : (Fin d → ℤ) → ℝ, ∀ y ∈ cubeBases d N, (∀ p ∈ latticeBox d N, 0 ≤ g p) →
          ∀ x ∈ cube y, ∀ α : Equiv.Perm (Fin d), IsConsistentPerm (fun i => x i - ((y i : ℤ) : ℝ)) α →
          0 ≤ localLovasz g y α x := by
        intro g y hy hg x hx α hα
        obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i =
            if h : i < d then x (α ⟨i, h⟩) - ((y (α ⟨i, h⟩) : ℤ) : ℝ) else 0 := ⟨_, fun i => rfl⟩
        obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ k, G k = g (nbrPt y α k) := ⟨_, fun k => rfl⟩
        have hrange : localLovasz g y α x = G 0 + ∑ k ∈ Finset.range d, (G (k+1) - G k) * u k := by
          simp only [localLovasz]
          rw [← Fin.sum_univ_eq_sum_range]
          congr 1
          · rw [hG]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp [hu, hG, k.2]
        have abel : ∀ n, G 0 + ∑ k ∈ Finset.range n, (G (k+1) - G k) * u k
            = G 0 * (1 - u 0) + ∑ k ∈ Finset.range n, G (k+1) * (u k - u (k+1)) + G n * u n := by
          intro n
          induction n with
          | zero => simp; ring
          | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]; ring
        have hud : u d = 0 := by simp [hu]
        have hGnn : ∀ k, 0 ≤ G k := by
          intro k; rw [hG]; apply hg; intro j
          have := hy j
          simp only [nbrPt]; split_ifs <;> constructor <;> omega
        have hu0 : u 0 ≤ 1 := by
          rw [hu, dif_pos (show 0 < d by omega)]
          have := (hx (α ⟨0, by omega⟩)).2; linarith
        have hmono : ∀ k ∈ Finset.range d, 0 ≤ u k - u (k+1) := by
          intro k hk
          rw [Finset.mem_range] at hk
          by_cases hk1 : k + 1 < d
          · rw [hu, hu, dif_pos hk, dif_pos hk1]
            have := hα (show (⟨k, hk⟩ : Fin d) ≤ ⟨k+1, hk1⟩ from Fin.mk_le_mk.mpr (by omega))
            simp only [Function.comp] at this
            linarith
          · rw [hu, hu, dif_pos hk, dif_neg hk1]
            have := (hx (α ⟨k, hk⟩)).1; linarith
        rw [hrange, abel d, hud]
        have : 0 ≤ G 0 * (1 - u 0) := mul_nonneg (hGnn 0) (by linarith)
        have : 0 ≤ ∑ k ∈ Finset.range d, G (k+1) * (u k - u (k+1)) :=
          Finset.sum_nonneg (fun k hk => mul_nonneg (hGnn _) (hmono k hk))
        linarith
      have M : ∀ y ∈ cubeBases d N, ∀ α : Equiv.Perm (Fin d), ∀ p ∈ latticeBox d N,
          localLovasz f y α (fun j => ((p j : ℤ) : ℝ)) ≤ f p := by
        intro y hy α
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin d → ℤ) → ℝ, ∀ q, ℓ q = localLovasz f y α (fun j => ((q j : ℤ) : ℝ)) :=
          ⟨_, fun q => rfl⟩
        obtain ⟨h, hh⟩ : ∃ h : (Fin d → ℤ) → ℝ, ∀ q, h q = f q - ℓ q := ⟨_, fun q => rfl⟩
        have hyX : y ∈ latticeBox d N := fun j => ⟨(hy j).1, by linarith [(hy j).2]⟩
        have hSX : ∀ k, nbrPt y α k ∈ latticeBox d N := by
          intro k j
          have := hy j
          simp only [nbrPt]; split_ifs <;> constructor <;> omega
        have hℓform : ∀ q, ℓ q = f (nbrPt y α 0) + ∑ k : Fin d, (f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) *
            (((q (α k) : ℤ) : ℝ) - ((y (α k) : ℤ) : ℝ)) := by
          intro q; rw [hℓ]; rfl
        have Hmid : ∀ p q : Fin d → ℤ, ℓ (midCeil p q) + ℓ (midFloor p q) = ℓ p + ℓ q := by
          intro p q
          rw [hℓform, hℓform, hℓform, hℓform]
          have e : ∀ k, ((midCeil p q (α k) : ℤ):ℝ) + ((midFloor p q (α k) : ℤ) : ℝ)
              = ((p (α k) : ℤ) : ℝ) + ((q (α k) : ℤ) : ℝ) := by
            intro k
            have h1 := MC p q (α k); have h2 := MF p q (α k)
            have : midCeil p q (α k) + midFloor p q (α k) = p (α k) + q (α k) := by omega
            exact_mod_cast this
          rw [add_add_add_comm, ← Finset.sum_add_distrib, add_add_add_comm, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          linear_combination (f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) * e k
        have hHmid : ∀ p ∈ latticeBox d N, ∀ q ∈ latticeBox d N,
            h (midCeil p q) + h (midFloor p q) ≤ h p + h q := by
          intro p hp q hq
          rw [hh, hh, hh, hh]
          linarith [hf p hp q hq, Hmid p q]
        have H2 : ∀ k, k ≤ d → h (nbrPt y α k) = 0 := by
          intro k hk
          rw [hh, hℓform]
          have e : ∀ i : Fin d, (f (nbrPt y α ((i:ℕ)+1)) - f (nbrPt y α i)) *
              (((nbrPt y α k (α i) : ℤ) : ℝ) - ((y (α i) : ℤ):ℝ)) =
              if (i:ℕ) < k then (f (nbrPt y α ((i:ℕ)+1)) - f (nbrPt y α i)) else 0 := by
            intro i
            simp only [nbrPt, Equiv.symm_apply_apply]
            split_ifs <;> push_cast <;> ring
          rw [Finset.sum_congr rfl (fun i _ => e i)]
          rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (f (nbrPt y α (i+1)) - f (nbrPt y α i)) else 0) d]
          rw [← Finset.sum_filter]
          have : (Finset.range d).filter (fun i => i < k) = Finset.range k := by
            ext i; simp; omega
          rw [this, Finset.sum_range_sub (fun i => f (nbrPt y α i))]
          ring
        have hchi : ∀ A : Finset (Fin d), (fun j => y j + if j ∈ A then 1 else 0) ∈ latticeBox d N := by
          intro A j
          have := hy j
          dsimp only
          split_ifs <;> constructor <;> omega
        have H3 : ∀ n, ∀ A : Finset (Fin d), A.card = n → 0 ≤ h (fun j => y j + if j ∈ A then 1 else 0) := by
          intro n
          induction n with
          | zero =>
            intro A hA
            rw [Finset.card_eq_zero] at hA; subst hA
            have : (fun j => y j + if j ∈ (∅ : Finset (Fin d)) then 1 else 0) = nbrPt y α 0 := by
              funext j; simp [nbrPt]
            rw [this, H2 0 (Nat.zero_le _)]
          | succ n ih =>
            intro A hA
            have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
            obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image A (fun j => ((α.symm j : Fin d) : ℕ)) hne
            have hkd : ((α.symm j0 : Fin d) : ℕ) < d := (α.symm j0).isLt
            have a2 : ∀ j, ((α.symm j : Fin d) : ℕ) = ((α.symm j0 : Fin d) : ℕ) → j = j0 := by
              intro j e; exact α.symm.injective (Fin.ext e)
            have hc : midCeil (fun j => y j + if j ∈ A then 1 else 0) (nbrPt y α ((α.symm j0 : Fin d) : ℕ))
                = nbrPt y α (((α.symm j0 : Fin d) : ℕ) + 1) := by
              funext j
              have h1 := MC (fun j => y j + if j ∈ A then 1 else 0) (nbrPt y α ((α.symm j0 : Fin d) : ℕ)) j
              simp only [nbrPt] at h1 ⊢
              by_cases hjA : j ∈ A
              · have := hmax j hjA
                try simp only at this
                have hlt' : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ) + 1 := by omega
                by_cases hlt : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ)
                · simp only [hjA, hlt, hlt', if_true] at h1 ⊢; omega
                · simp only [hjA, hlt, hlt', if_true, if_false] at h1 ⊢; omega
              · have hne' : ((α.symm j : Fin d) : ℕ) ≠ ((α.symm j0 : Fin d) : ℕ) := by
                  intro e; rw [a2 j e] at hjA; exact hjA hj0
                by_cases hlt : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ)
                · have hlt' : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ) + 1 := by omega
                  simp only [hjA, hlt, hlt', if_true, if_false] at h1 ⊢; omega
                · have hlt' : ¬ ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ) + 1 := by omega
                  simp only [hjA, hlt, hlt', if_false] at h1 ⊢; omega
            have hf' : midFloor (fun j => y j + if j ∈ A then 1 else 0) (nbrPt y α ((α.symm j0 : Fin d) : ℕ))
                = (fun j => y j + if j ∈ A.erase j0 then 1 else 0) := by
              funext j
              have h1 := MF (fun j => y j + if j ∈ A then 1 else 0) (nbrPt y α ((α.symm j0 : Fin d) : ℕ)) j
              simp only [nbrPt, Finset.mem_erase] at h1 ⊢
              by_cases hjA : j ∈ A
              · have := hmax j hjA
                try simp only at this
                by_cases hj : j = j0
                · subst hj
                  simp only [hjA, lt_irrefl, if_true, if_false, ne_eq, not_true, false_and] at h1 ⊢; omega
                · have hlt : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ) := by
                    have : ((α.symm j : Fin d) : ℕ) ≠ ((α.symm j0 : Fin d) : ℕ) := fun e => hj (a2 j e)
                    omega
                  simp only [hjA, hlt, hj, if_true, ne_eq, not_false_eq_true, and_self] at h1 ⊢; omega
              · by_cases hlt : ((α.symm j : Fin d) : ℕ) < ((α.symm j0 : Fin d) : ℕ)
                · simp only [hjA, hlt, if_true, if_false, and_false] at h1 ⊢; omega
                · simp only [hjA, hlt, if_false, and_false] at h1 ⊢; omega
            have hmidA := hHmid _ (hchi A) _ (hSX ((α.symm j0 : Fin d) : ℕ))
            rw [hc, hf'] at hmidA
            have z1 := H2 (((α.symm j0 : Fin d) : ℕ) + 1) (by omega)
            have z2 := H2 ((α.symm j0 : Fin d) : ℕ) (by omega)
            have := ih (A.erase j0) (by rw [Finset.card_erase_of_mem hj0, hA]; rfl)
            linarith
        have H4 : ∀ B : Finset (Fin d), (fun j => y j - if j ∈ B then 1 else 0) ∈ latticeBox d N →
            0 ≤ h (fun j => y j - if j ∈ B then 1 else 0) := by
          intro B hB
          have hc : midCeil (fun j => y j - if j ∈ B then 1 else 0) (nbrPt y α d)
              = (fun j => y j + if j ∈ Bᶜ then 1 else 0) := by
            funext j
            have h1 := MC (fun j => y j - if j ∈ B then 1 else 0) (nbrPt y α d) j
            have hlt : ((α.symm j : Fin d) : ℕ) < d := (α.symm j).isLt
            simp only [nbrPt, hlt, if_true, Finset.mem_compl] at h1 ⊢
            by_cases hjB : j ∈ B
            · simp only [hjB, if_true, not_true_eq_false, if_false] at h1 ⊢; omega
            · simp only [hjB, if_false, not_false_eq_true, if_true] at h1 ⊢; omega
          have hf' : midFloor (fun j => y j - if j ∈ B then 1 else 0) (nbrPt y α d) = nbrPt y α 0 := by
            funext j
            have h1 := MF (fun j => y j - if j ∈ B then 1 else 0) (nbrPt y α d) j
            have hlt : ((α.symm j : Fin d) : ℕ) < d := (α.symm j).isLt
            simp only [nbrPt, hlt, if_true, Nat.not_lt_zero, if_false] at h1 ⊢
            by_cases hjB : j ∈ B
            · simp only [hjB, if_true] at h1 ⊢; omega
            · simp only [hjB, if_false] at h1 ⊢; omega
          have hm := hHmid _ hB _ (hSX d)
          rw [hc, hf'] at hm
          have := H3 _ Bᶜ rfl
          have z1 := H2 d le_rfl
          have z2 := H2 0 (Nat.zero_le _)
          linarith
        have hy0 : nbrPt y α 0 = y := by funext j; simp [nbrPt]
        have H5 : ∀ p ∈ latticeBox d N, (∀ j, -1 ≤ p j - y j ∧ p j - y j ≤ 1) → 0 ≤ h p := by
          intro p hp hb
          obtain ⟨A, hA⟩ : ∃ A : Finset (Fin d), ∀ j, j ∈ A ↔ p j = y j + 1 :=
            ⟨Finset.univ.filter (fun j => p j = y j + 1), fun j => by simp⟩
          obtain ⟨B, hB⟩ : ∃ B : Finset (Fin d), ∀ j, j ∈ B ↔ p j = y j - 1 :=
            ⟨Finset.univ.filter (fun j => p j = y j - 1), fun j => by simp⟩
          have hc : midCeil p y = (fun j => y j + if j ∈ A then 1 else 0) := by
            funext j; have h1 := MC p y j; have := hb j
            by_cases hj : p j = y j + 1
            · simp only [(hA j).mpr hj, if_true]; omega
            · have : j ∉ A := fun h => hj ((hA j).mp h)
              simp only [this, if_false]; omega
          have hf' : midFloor p y = (fun j => y j - if j ∈ B then 1 else 0) := by
            funext j; have h1 := MF p y j; have := hb j
            by_cases hj : p j = y j - 1
            · simp only [(hB j).mpr hj, if_true]; omega
            · have : j ∉ B := fun h => hj ((hB j).mp h)
              simp only [this, if_false]; omega
          have hm := hHmid p hp y hyX
          have hBX := (hMX p hp y hyX).2
          rw [hc, hf'] at hm
          rw [hf'] at hBX
          have := H3 _ A rfl
          have := H4 B hBX
          have z := H2 0 (Nat.zero_le _)
          rw [hy0] at z
          linarith
        have H6 : ∀ n : ℕ, ∀ p ∈ latticeBox d N,
            (∀ j, -((n:ℤ)+1) ≤ p j - y j ∧ p j - y j ≤ (n:ℤ)+1) → 0 ≤ h p := by
          intro n
          induction n with
          | zero => intro p hp hb; exact H5 p hp (fun j => by have := hb j; omega)
          | succ n ih =>
            intro p hp hb
            have hmx := hMX p hp y hyX
            have b1 := ih (midCeil p y) hmx.1 (fun j => by have := hb j; have := MC p y j; omega)
            have b2 := ih (midFloor p y) hmx.2 (fun j => by have := hb j; have := MF p y j; omega)
            have hm := hHmid p hp y hyX
            have z := H2 0 (Nat.zero_le _)
            rw [hy0] at z
            linarith
        intro p hp
        have := H6 N p hp (fun j => by have := hp j; have := hy j; omega)
        rw [hh, hℓ] at this
        linarith
      have KEY : ∀ y ∈ cubeBases d N, ∀ α : Equiv.Perm (Fin d), ∀ y' ∈ cubeBases d N, ∀ x ∈ cube y',
          ∀ α' : Equiv.Perm (Fin d), IsConsistentPerm (fun i => x i - ((y' i : ℤ) : ℝ)) α' →
          localLovasz f y α x ≤ localLovasz f y' α' x := by
        intro y hy α y' hy' x hx α' hα'
        have hform : (fun q : Fin d → ℤ => localLovasz f y α (fun j => ((q j : ℤ) : ℝ))) =
            (fun q => f (nbrPt y α 0) + ∑ j, (f (nbrPt y α (((α.symm j : Fin d) : ℕ) + 1)) -
              f (nbrPt y α ((α.symm j : Fin d) : ℕ))) * (((q j : ℤ):ℝ) - ((y j:ℤ):ℝ))) := by
          funext q
          simp only [localLovasz]
          rw [REIDX α (fun k => f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) (fun j => ((q j:ℤ):ℝ))
            (fun j => ((y j:ℤ):ℝ))]
        have hval : localLovasz f y α x = f (nbrPt y α 0) + ∑ j, (f (nbrPt y α (((α.symm j : Fin d) : ℕ) + 1)) -
              f (nbrPt y α ((α.symm j : Fin d) : ℕ))) * (x j - ((y j:ℤ):ℝ)) := by
          simp only [localLovasz]
          rw [REIDX α (fun k => f (nbrPt y α ((k:ℕ)+1)) - f (nbrPt y α k)) x (fun j => ((y j:ℤ):ℝ))]
        have h1 := AFF (f (nbrPt y α 0)) (fun j => f (nbrPt y α (((α.symm j : Fin d) : ℕ) + 1)) -
              f (nbrPt y α ((α.symm j : Fin d) : ℕ))) (fun j => ((y j:ℤ):ℝ)) y' α' x
        rw [← hform, ← hval] at h1
        have h2 := LIN f (fun q => localLovasz f y α (fun j => ((q j:ℤ):ℝ))) y' α' x
        have h3 := Q (fun q => f q - localLovasz f y α (fun j => ((q j:ℤ):ℝ))) y' hy'
          (fun p hp => by
            have := M y hy α p hp
            show 0 ≤ f p - localLovasz f y α (fun j => ((p j:ℤ):ℝ)); linarith) x hx α' hα'
        linarith
      have canon : ∀ v : Fin d → ℝ, IsConsistentPerm v (canonPerm v) := by
        intro v i j hij
        have := Tuple.monotone_sort (fun i => - v i) hij
        simp only [Function.comp] at this ⊢
        simp only [canonPerm]
        linarith
      have hbox : ∀ y ∈ cubeBases d N, ∀ x ∈ cube y, x ∈ realBox d N := by
        intro y hy x hx
        constructor
        · intro i
          have := hy i; have := hx i
          have : (1:ℝ) ≤ ((y i : ℤ) : ℝ) := by exact_mod_cast (hy i).1
          show (1:ℝ) ≤ x i
          linarith [(hx i).1]
        · intro i
          have : ((y i : ℤ) : ℝ) ≤ (N:ℝ) - 1 := by
            have := (hy i).2
            have : ((y i : ℤ) : ℝ) ≤ (((N:ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast this
            push_cast at this; linarith
          show x i ≤ (N:ℝ)
          linarith [(hx i).2]
      have hcanon : ∀ x ∈ realBox d N, IsConsistentPerm (fun i => x i - ((cubeBase N x i : ℤ) : ℝ))
          (canonPerm (fun i => x i - ((cubeBase N x i : ℤ) : ℝ))) := fun x _ => canon _
      refine ⟨fun x hx => ⟨cubeBase N x, (hbase x hx).1, (hbase x hx).2⟩, ?_, ?_⟩
      · intro y hy x hx α hα
        have hxb := hbox y hy x hx
        apply le_antisymm
        · exact KEY _ (hbase x hxb).1 _ y hy x hx α hα
        · exact KEY y hy α _ (hbase x hxb).1 x (hbase x hxb).2 _ (hcanon x hxb)
      · refine ⟨convex_Icc _ _, ?_⟩
        intro x hx z hz a b ha hb hab
        have hw : a • x + b • z ∈ realBox d N := (convex_Icc _ _) hx hz ha hb hab
        show localLovasz f _ _ (a • x + b • z) ≤ a • convexExt N f x + b • convexExt N f z
        rw [AFFIN _ _ x z a b hab, smul_eq_mul, smul_eq_mul]
        have k1 := KEY _ (hbase _ hw).1 (canonPerm (fun i => (a • x + b • z) i - ((cubeBase N (a • x + b • z) i : ℤ) : ℝ)))
          _ (hbase x hx).1 x (hbase x hx).2 _ (hcanon x hx)
        have k2 := KEY _ (hbase _ hw).1 (canonPerm (fun i => (a • x + b • z) i - ((cubeBase N (a • x + b • z) i : ℤ) : ℝ)))
          _ (hbase z hz).1 z (hbase z hz).2 _ (hcanon z hz)
        have e1 : convexExt N f x = localLovasz f (cubeBase N x) (canonPerm (fun i => x i - ((cubeBase N x i : ℤ) : ℝ))) x := rfl
        have e2 : convexExt N f z = localLovasz f (cubeBase N z) (canonPerm (fun i => z i - ((cubeBase N z i : ℤ) : ℝ))) z := rfl
        rw [e1, e2]
        nlinarith [mul_le_mul_of_nonneg_left k1 ha, mul_le_mul_of_nonneg_left k2 hb]
