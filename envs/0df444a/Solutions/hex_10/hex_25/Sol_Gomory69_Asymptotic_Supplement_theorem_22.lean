-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_22
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:59.587441+00:00
-- url     : https://prove2.me/submissions/372acdf1-9ccf-42be-a98e-2860af2334f2

import Mathlib
import Definitions.hex_58.hex_6f.Def_Gomory69_Lifting_Lift

open Gomory69

/-- Corrected THEOREM 22: the conclusion is asserted for every face of every `P(ℋ, h₀)` except
the positive multiples of the trivial face `t(ψ g₀) ≥ 0`, for which it fails. -/
theorem solution {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [IsAddCyclic H]
    (hcard : Fintype.card G = Fintype.card H) (ψ : G →+ H) (g₀ : G)
    (t : Gomory69.Lifting.Plus G → ℝ) (ht : ∀ g, 0 ≤ t g)
    (hall : ∀ (π : Gomory69.Lifting.Plus H → ℝ) (π₀ : ℝ),
      Gomory69.Lifting.IsFace H (ψ g₀) π π₀ →
      π₀ ≤ Gomory69.Lifting.liftCoeff ψ π ⬝ᵥ t) :
    ∀ (h₀ : H) (π : Gomory69.Lifting.Plus H → ℝ) (π₀ : ℝ),
      Gomory69.Lifting.IsFace H h₀ π π₀ →
      (0 < π₀ ∨ Gomory69.Lifting.ext π (ψ g₀) = 0) →
      Gomory69.Lifting.ext π (ψ g₀) ≤ Gomory69.Lifting.liftCoeff ψ π ⬝ᵥ t := by
        classical
        intro h₀ π π₀ hface hcase
        obtain ⟨hπne, hvalid, hspan⟩ := hface
        set h : H := ψ g₀ with hh_def
        set N : ℕ := Fintype.card H with hN_def
        have hNpos : 0 < N := Fintype.card_pos
        set x : Lifting.Plus H → ℝ :=
          fun k => ∑ g : Lifting.Plus G, Lifting.ext (Pi.single k (1:ℝ)) (ψ (g : G)) * t g with hx_def
        have hext_sum : ∀ (a : Lifting.Plus H → ℝ) (y : H),
            ∑ k, a k * Lifting.ext (Pi.single k (1:ℝ)) y = Lifting.ext a y := by
          intro a y
          by_cases hy : y = 0
          · simp [Lifting.ext, hy]
          · simp only [Lifting.ext, hy, dif_neg, not_false_eq_true]
            rw [Finset.sum_eq_single ⟨y, hy⟩]
            · simp
            · intro k _ hk
              simp [Pi.single_apply, Ne.symm hk]
            · simp
        have hL : ∀ a : Lifting.Plus H → ℝ, Lifting.liftCoeff ψ a ⬝ᵥ t = a ⬝ᵥ x := by
          intro a
          simp only [dotProduct, Lifting.liftCoeff, hx_def, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← hext_sum a (ψ (g : G)), Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hcont : ∀ v : Lifting.Plus H → ℝ, Continuous (fun a : Lifting.Plus H → ℝ => a ⬝ᵥ v) := by
          intro v
          simp only [dotProduct]
          fun_prop
        have hsum_add : ∀ (s : Lifting.Plus H → ℕ) (k : Lifting.Plus H) (n : ℕ),
            ∑ g, (s + n • Pi.single k 1 : Lifting.Plus H → ℕ) g • (g : H) = ∑ g, s g • (g : H) + n • (k : H) := by
          intro s k n
          simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb
            simp [Pi.single_apply, hb]
          · simp
        have hdot_add : ∀ (a : Lifting.Plus H → ℝ) (s : Lifting.Plus H → ℕ) (k : Lifting.Plus H) (n : ℕ),
            a ⬝ᵥ Lifting.castVec (s + n • Pi.single k 1 : Lifting.Plus H → ℕ) = a ⬝ᵥ Lifting.castVec s + n * a k := by
          intro a s k n
          have : Lifting.castVec (s + n • Pi.single k 1 : Lifting.Plus H → ℕ) =
              Lifting.castVec s + (n : ℝ) • Pi.single k (1:ℝ) := by
            funext g
            simp only [Lifting.castVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            split_ifs <;> simp
          rw [this, dotProduct_add, dotProduct_smul, dotProduct_single]
          simp [smul_eq_mul]
        have hT_add : ∀ (h' : H) (s : Lifting.Plus H → ℕ), s ∈ Lifting.T H h' →
            ∀ k, (s + N • Pi.single k 1 : Lifting.Plus H → ℕ) ∈ Lifting.T H h' := by
          intro h' s hs k
          refine ⟨?_, ?_⟩
          · rw [hsum_add, hs.1, card_nsmul_eq_zero, add_zero]
          · intro h0
            apply hs.2
            funext g
            have := congrFun h0 g
            simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
            omega
        have hyp_sub : ∀ (a : Lifting.Plus H → ℝ) (b : ℝ) (s : Set (Lifting.Plus H → ℝ)),
            (∀ y ∈ s, a ⬝ᵥ y = b) → ∀ y ∈ (affineSpan ℝ s : Set _), a ⬝ᵥ y = b := by
          intro a b s hs y hy
          let Q : AffineSubspace ℝ (Lifting.Plus H → ℝ) :=
            { carrier := {y | a ⬝ᵥ y = b}
              smul_vsub_vadd_mem' := by
                intro c p1 p2 p3 h1 h2 h3
                simp only [Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add] at *
                rw [dotProduct_add, dotProduct_smul, dotProduct_sub, h1, h2, h3]
                simp }
          have : affineSpan ℝ s ≤ Q := affineSpan_le.mpr hs
          exact this hy
        -- tight point and nonnegativity of π
        have htight_ne : ∃ s ∈ Lifting.T H h₀, π ⬝ᵥ Lifting.castVec s = π₀ := by
          obtain ⟨d, hd⟩ : ∃ d, π d ≠ 0 := by
            by_contra hc; push_neg at hc; exact hπne (funext hc)
          have hy : (Pi.single d (π₀ / π d) : Lifting.Plus H → ℝ) ∈ (affineSpan ℝ (Lifting.castVec ''
              {t | t ∈ Lifting.T H h₀ ∧ π ⬝ᵥ Lifting.castVec t = π₀}) : Set _) := by
            rw [hspan]; simp [dotProduct_single, hd]; field_simp
          by_contra hc
          push_neg at hc
          have hemp : {t | t ∈ Lifting.T H h₀ ∧ π ⬝ᵥ Lifting.castVec t = π₀} = ∅ := by
            ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            exact fun ⟨h1, h2⟩ => hc s h1 h2
          rw [hemp, Set.image_empty, AffineSubspace.span_empty] at hy
          simp at hy
        have hπnn : ∀ k, 0 ≤ π k := by
          intro k
          obtain ⟨s, hs, hs'⟩ := htight_ne
          have := hvalid _ (hT_add h₀ s hs k)
          rw [hdot_add, hs'] at this
          have hN : (0:ℝ) < N := by exact_mod_cast hNpos
          nlinarith
        have hext_nn : ∀ y, 0 ≤ Lifting.ext π y := by
          intro y; unfold Lifting.ext; split_ifs
          · exact le_refl _
          · exact hπnn _
        by_cases hz : Lifting.ext π h = 0
        · rw [hz]
          exact Finset.sum_nonneg fun g _ => mul_nonneg (hext_nn _) (ht g)
        have hπ₀ : 0 < π₀ := hcase.resolve_right hz
        -- subadditivity
        have hsub : ∀ a b : H, Lifting.ext π (a + b) ≤ Lifting.ext π a + Lifting.ext π b := by
          intro a b
          by_cases ha : a = 0
          · subst ha; simp [Lifting.ext]
          by_cases hb : b = 0
          · subst hb; simp [Lifting.ext]
          by_cases hab : a + b = 0
          · rw [hab]; simp only [Lifting.ext, dif_pos]; exact add_nonneg (hext_nn a) (hext_nn b)
          set c : Lifting.Plus H := ⟨a + b, hab⟩
          obtain ⟨s, ⟨hs, hs'⟩, hsc⟩ : ∃ s, (s ∈ Lifting.T H h₀ ∧ π ⬝ᵥ Lifting.castVec s = π₀) ∧ 1 ≤ s c := by
            by_contra hcon
            push_neg at hcon
            have hsub0 := hyp_sub (Pi.single c 1) 0 (Lifting.castVec ''
              {t | t ∈ Lifting.T H h₀ ∧ π ⬝ᵥ Lifting.castVec t = π₀}) (by
                rintro _ ⟨s, hs, rfl⟩
                have := hcon s hs
                simp [single_dotProduct, Lifting.castVec]; omega)
            rw [hspan] at hsub0
            obtain ⟨d, hd⟩ : ∃ d, π d ≠ 0 := by
              by_contra hc; push_neg at hc; exact hπne (funext hc)
            by_cases hc0 : π c = 0
            · have hdc : d ≠ c := by rintro rfl; exact hd hc0
              have := hsub0 (Pi.single c 1 + Pi.single d ((π₀ - π c) / π d)) (by
                simp [dotProduct_add, dotProduct_single, hd]; field_simp; ring)
              simp [single_dotProduct, Pi.single_apply, hdc.symm] at this
            · have := hsub0 (Pi.single c (π₀ / π c)) (by
                simp [dotProduct_single, hc0]; field_simp)
              simp [single_dotProduct] at this
              rcases this with h1 | h1
              · linarith
              · exact hc0 h1
          set s₀ : Lifting.Plus H → ℕ := s - Pi.single c 1
          have hs_eq : s = s₀ + 1 • Pi.single c 1 := by
            funext g; simp only [s₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul,
              Pi.single_apply]
            split_ifs with hg
            · subst hg; omega
            · omega
          set a' : Lifting.Plus H := ⟨a, ha⟩
          set b' : Lifting.Plus H := ⟨b, hb⟩
          set s' : Lifting.Plus H → ℕ := (s₀ + 1 • Pi.single a' 1) + 1 • Pi.single b' 1
          have hs'T : s' ∈ Lifting.T H h₀ := by
            refine ⟨?_, ?_⟩
            · have := hs.1
              rw [hs_eq, hsum_add] at this
              rw [hsum_add, hsum_add, ← this]
              simp [a', b', c]; abel
            · intro h0
              have := congrFun h0 b'
              simp [s'] at this
          have := hvalid s' hs'T
          rw [hdot_add, hdot_add] at this
          have h2 := hs'
          rw [hs_eq, hdot_add] at h2
          simp only [Lifting.ext, ha, hb, hab, dif_neg, not_false_eq_true]
          simp at this h2
          linarith
        have hnsmul : ∀ (n : ℕ) (g : Lifting.Plus H), Lifting.ext π (n • (g : H)) ≤ n * π g := by
          intro n g
          induction n with
          | zero => simp [Lifting.ext]
          | succ n ih =>
            rw [succ_nsmul]
            refine (hsub _ _).trans ?_
            have : Lifting.ext π (g : H) = π g := by simp [Lifting.ext, g.2]
            rw [this]; push_cast; linarith
        have hsubsum : ∀ s : Lifting.Plus H → ℕ,
            Lifting.ext π (∑ g, s g • (g : H)) ≤ π ⬝ᵥ Lifting.castVec s := by
          intro s
          have : ∀ F : Finset (Lifting.Plus H),
              Lifting.ext π (∑ g ∈ F, s g • (g : H)) ≤ ∑ g ∈ F, π g * s g := by
            intro F
            induction F using Finset.induction_on with
            | empty => simp [Lifting.ext]
            | insert k F hk ih =>
              rw [Finset.sum_insert hk, Finset.sum_insert hk]
              refine (hsub _ _).trans ?_
              have := hnsmul (s k) k
              linarith [mul_comm (π k) (s k : ℝ)]
          simpa [dotProduct, Lifting.castVec] using this Finset.univ
        have hvalidh : ∀ s ∈ Lifting.T H h, Lifting.ext π h ≤ π ⬝ᵥ Lifting.castVec s := by
          intro s hs; rw [← hs.1]; exact hsubsum s
        rw [hL]
        by_contra hlt
        push_neg at hlt
        have hh0 : h ≠ 0 := by intro h0; apply hz; simp [Lifting.ext, h0]
        set W : Set (Lifting.Plus H → ℕ) := {w | w ∈ Lifting.T H h ∧ ∀ g, w g < N} with hW_def
        have hWfin : W.Finite := by
          apply Set.Finite.subset (Set.finite_univ.image (fun f : Lifting.Plus H → Fin N => fun g => (f g : ℕ)))
          intro w hw
          exact ⟨fun g => ⟨w g, hw.2 g⟩, Set.mem_univ _, rfl⟩
        have hWred : ∀ s ∈ Lifting.T H h, ∃ w ∈ W, ∀ g, w g ≤ s g := by
          intro s hs
          have hsum : ∑ g, (s g % N) • (g : H) = h := by
            rw [← hs.1]
            refine Finset.sum_congr rfl fun g _ => ?_
            conv_rhs => rw [← Nat.mod_add_div (s g) N]
            rw [add_smul, mul_smul, card_nsmul_eq_zero, add_zero]
          refine ⟨fun g => s g % N, ⟨⟨hsum, ?_⟩, fun g => Nat.mod_lt _ hNpos⟩, fun g => Nat.mod_le _ _⟩
          intro h0
          apply hh0
          rw [← hsum]
          have : ∀ g, s g % N = 0 := fun g => congrFun h0 g
          simp [this]
        obtain ⟨w₀, hw₀, -⟩ : ∃ w ∈ W, ∀ g, w g ≤ (Pi.single (⟨h, hh0⟩ : Lifting.Plus H) 1 : Lifting.Plus H → ℕ) g := by
          apply hWred
          refine ⟨?_, ?_⟩
          · rw [Finset.sum_eq_single (⟨h, hh0⟩ : Lifting.Plus H)]
            · simp
            · intro b _ hb; simp [Pi.single_apply, hb]
            · simp
          · intro h0
            have := congrFun h0 ⟨h, hh0⟩
            simp at this
        set δ : ℝ := Lifting.ext π h - π ⬝ᵥ x with hδ
        have hδpos : 0 < δ := by rw [hδ]; linarith
        set a₀ : Lifting.Plus H → ℝ := (1 / δ) • π with ha₀_def
        set M : ℝ := ∑ g, a₀ g + 1 with hM_def
        set K₀ : Set (Lifting.Plus H → ℝ) := {a | (∀ g, 0 ≤ a g) ∧
          (∀ w ∈ W, 1 + a ⬝ᵥ x ≤ a ⬝ᵥ Lifting.castVec w) ∧ ∑ g, a g ≤ M} with hK₀_def
        have ha₀ : a₀ ∈ K₀ := by
          refine ⟨fun g => ?_, fun w hw => ?_, by rw [hM_def]; linarith⟩
          · simp only [ha₀_def, Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (by positivity) (hπnn g)
          · have := hvalidh w hw.1
            simp only [ha₀_def, smul_dotProduct, smul_eq_mul]
            rw [← sub_nonneg]
            have e : 1 / δ * (π ⬝ᵥ Lifting.castVec w) - (1 + 1 / δ * (π ⬝ᵥ x))
                = 1 / δ * (π ⬝ᵥ Lifting.castVec w - Lifting.ext π h) := by
              rw [hδ]; field_simp; ring
            rw [e]
            exact mul_nonneg (by positivity) (by linarith)
        have hK : IsCompact K₀ := by
          apply (isCompact_univ_pi (fun (_ : Lifting.Plus H) => isCompact_Icc (a := (0:ℝ)) (b := M))).of_isClosed_subset
          · have e : K₀ = (⋂ g, {a : Lifting.Plus H → ℝ | 0 ≤ a g}) ∩
                ((⋂ w ∈ W, {a | 1 + a ⬝ᵥ x ≤ a ⬝ᵥ Lifting.castVec w}) ∩ {a | ∑ g, a g ≤ M}) := by
              ext a; simp [K₀]
            rw [e]
            refine IsClosed.inter (isClosed_iInter fun g => isClosed_le continuous_const (continuous_apply g))
              (IsClosed.inter (isClosed_biInter fun w _ => isClosed_le ?_ (hcont _))
                (isClosed_le (by fun_prop) continuous_const))
            exact continuous_const.add (hcont _)
          · intro a ha g _
            exact ⟨ha.1 g, le_trans (Finset.single_le_sum (fun g _ => ha.1 g) (Finset.mem_univ g)) ha.2.2⟩
        have hpert : ∀ a ∈ K₀, ∑ g, a g < M → ∀ d : Lifting.Plus H → ℝ, (∀ g, a g = 0 → d g = 0) →
            (∀ w ∈ W, 1 + a ⬝ᵥ x = a ⬝ᵥ Lifting.castVec w → d ⬝ᵥ x = d ⬝ᵥ Lifting.castVec w) →
            ∀ᶠ ε in nhds (0:ℝ), a + ε • d ∈ K₀ := by
          intro a ha hM d hd0 hdw
          have A : ∀ᶠ ε in nhds (0:ℝ), ∀ g, 0 ≤ (a + ε • d) g := by
            refine Filter.eventually_all.2 fun g => ?_
            by_cases hag : a g = 0
            · exact Filter.Eventually.of_forall fun ε => by simp [hag, hd0 g hag]
            · have hpos : 0 < a g := lt_of_le_of_ne (ha.1 g) (Ne.symm hag)
              have : ∀ᶠ ε in nhds (0:ℝ), (fun _ => (0:ℝ)) ε < (fun ε => a g + ε * d g) ε :=
                ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hpos)
              exact this.mono fun ε hε => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact hε.le
          have B : ∀ᶠ ε in nhds (0:ℝ), ∀ w ∈ W, 1 + (a + ε • d) ⬝ᵥ x ≤ (a + ε • d) ⬝ᵥ Lifting.castVec w := by
            refine (hWfin.eventually_all).2 fun w hw => ?_
            by_cases htw : 1 + a ⬝ᵥ x = a ⬝ᵥ Lifting.castVec w
            · exact Filter.Eventually.of_forall fun ε => by
                simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; rw [hdw w hw htw]; linarith
            · have hlt : 1 + a ⬝ᵥ x < a ⬝ᵥ Lifting.castVec w := lt_of_le_of_ne (ha.2.1 w hw) htw
              have : ∀ᶠ ε in nhds (0:ℝ), (fun ε => 1 + (a ⬝ᵥ x + ε * d ⬝ᵥ x)) ε <
                  (fun ε => a ⬝ᵥ Lifting.castVec w + ε * (d ⬝ᵥ Lifting.castVec w)) ε :=
                ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hlt)
              exact this.mono fun ε hε => by
                simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; simp only at hε; linarith
          have C : ∀ᶠ ε in nhds (0:ℝ), ∑ g, (a + ε • d) g ≤ M := by
            have : ∀ᶠ ε in nhds (0:ℝ), (fun ε => ∑ g, a g + ε * ∑ g, d g) ε < (fun _ => M) ε :=
              ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hM)
            exact this.mono fun ε hε => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
              simp only at hε; linarith
          filter_upwards [A, B, C] with ε h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨amin, hamin, hminOn⟩ := hK.exists_isMinOn ⟨a₀, ha₀⟩
          (continuous_finset_sum _ fun g _ => continuous_apply g).continuousOn
        set m := ∑ g, amin g with hm_def
        set F := K₀ ∩ {a | ∑ g, a g ≤ m} with hF_def
        have hF : IsCompact F := hK.inter_right (isClosed_le (by fun_prop) continuous_const)
        obtain ⟨as, has⟩ := hF.extremePoints_nonempty ⟨amin, hamin, (show ∑ g, amin g ≤ m from le_refl _)⟩
        have hasF : as ∈ F := has.1
        have hasK : as ∈ K₀ := hasF.1
        have hm_le : ∀ a ∈ K₀, m ≤ ∑ g, a g := fun a ha => hminOn ha
        have hasm : ∑ g, as g ≤ m := hasF.2
        have hasM : ∑ g, as g < M := by
          have := hm_le a₀ ha₀; rw [hM_def]; linarith
        have hnopert : ∀ d : Lifting.Plus H → ℝ, (∀ g, as g = 0 → d g = 0) →
            (∀ w ∈ W, 1 + as ⬝ᵥ x = as ⬝ᵥ Lifting.castVec w → d ⬝ᵥ x = d ⬝ᵥ Lifting.castVec w) →
            d = 0 := by
          intro d hd0 hdw
          have e1 := hpert as hasK hasM d hd0 hdw
          have e2 := hpert as hasK hasM (-d) (by intro g hg; simp [hd0 g hg])
            (by intro w hw htw; simp [hdw w hw htw])
          obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
          have s1 := hm_le _ h1
          have s2 := hm_le _ h2
          have hsum1 : ∑ g, (as + ε • d) g = ∑ g, as g + ε * ∑ g, d g := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
          have hsum2 : ∑ g, (as + ε • -d) g = ∑ g, as g - ε * ∑ g, d g := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg]
          have hF1 : as + ε • d ∈ F := ⟨h1, by show _ ≤ m; rw [hsum1]; linarith⟩
          have hF2 : as + ε • -d ∈ F := ⟨h2, by show _ ≤ m; rw [hsum2]; linarith⟩
          have hseg : as ∈ openSegment ℝ (as + ε • d) (as + ε • -d) :=
            ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
              funext g; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring⟩
          have := has.2 hF1 hF2 hseg
          have h3 : ε • d = 0 := by simpa using this
          exact (smul_eq_zero.mp h3).resolve_left (ne_of_gt hε)
        set b : ℝ := 1 + as ⬝ᵥ x with hb_def
        have has_ne : as ≠ 0 := by
          intro h0
          have := hasK.2.1 w₀ hw₀
          rw [h0] at this
          simp at this
          linarith
        have hasval : ∀ s ∈ Lifting.T H h, b ≤ as ⬝ᵥ Lifting.castVec s := by
          intro s hs
          obtain ⟨w, hw, hws⟩ := hWred s hs
          refine (hasK.2.1 w hw).trans ?_
          exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (by simp only [Lifting.castVec]; exact_mod_cast hws g) (hasK.1 g)
        have htight : ∃ w ∈ W, b = as ⬝ᵥ Lifting.castVec w := by
          by_contra hcon
          push_neg at hcon
          have e := hpert as hasK hasM (-as) (by intro g hg; simp [hg])
            (by intro w hw htw; exact absurd htw (hcon w hw))
          obtain ⟨ε, h1, hε⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
          have s1 := hm_le _ h1
          have hsum1 : ∑ g, (as + ε • -as) g = ∑ g, as g - ε * ∑ g, as g := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg]
          rw [hsum1] at s1
          have hε' : (0:ℝ) < ε := hε
          have hnn : 0 ≤ ∑ g, as g := Finset.sum_nonneg fun g _ => hasK.1 g
          have h0 : ∑ g, as g = 0 := by nlinarith
          apply has_ne
          funext g
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hasK.1 g)).1 h0 g (Finset.mem_univ g)
        have hface' : Lifting.IsFace H h as b := by
          refine ⟨has_ne, hasval, ?_⟩
          set Tt := Lifting.castVec '' {t | t ∈ Lifting.T H h ∧ as ⬝ᵥ Lifting.castVec t = b} with hTt
          apply Set.Subset.antisymm
          · intro y hy
            exact hyp_sub as b _ (by rintro _ ⟨s, ⟨_, hs2⟩, rfl⟩; exact hs2) y hy
          · intro y hy
            have hy' : as ⬝ᵥ y = b := hy
            by_contra hyA
            obtain ⟨w₁, hw₁, hw₁t⟩ := htight
            set p := Lifting.castVec w₁ with hp_def
            have hpA : p ∈ affineSpan ℝ Tt := subset_affineSpan ℝ _ ⟨w₁, ⟨hw₁.1, hw₁t.symm⟩, rfl⟩
            have hAsub : ∀ z ∈ (affineSpan ℝ Tt : Set _), as ⬝ᵥ z = b :=
              hyp_sub as b _ (by rintro _ ⟨s, ⟨_, hs2⟩, rfl⟩; exact hs2)
            have hdir : ∀ u ∈ (affineSpan ℝ Tt).direction, as ⬝ᵥ u = 0 := by
              intro u hu
              have h1 := hAsub _ (AffineSubspace.vadd_mem_of_mem_direction hu hpA)
              have h2 := hAsub _ hpA
              simp only [vadd_eq_add, dotProduct_add] at h1
              linarith
            set U := (affineSpan ℝ Tt).direction ⊔ Submodule.span ℝ {x - p} with hU
            have hyU : y - p ∉ U := by
              intro hmem
              obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
              have e1 := hdir u hu
              have e2 : as ⬝ᵥ (y - p) = 0 := by
                rw [dotProduct_sub, hy', hAsub _ hpA, sub_self]
              have e3 : as ⬝ᵥ (x - p) = -1 := by
                rw [dotProduct_sub, hAsub _ hpA, hb_def]; ring
              rw [← huv, dotProduct_add, dotProduct_smul, e1, e3] at e2
              simp at e2
              subst e2
              apply hyA
              have hyp : y = (y - p) +ᵥ p := by simp
              rw [hyp]
              refine AffineSubspace.vadd_mem_of_mem_direction ?_ hpA
              rw [← huv]; simpa using hu
            have hUlt : U < ⊤ := lt_top_iff_ne_top.2 (fun htop => hyU (htop ▸ Submodule.mem_top))
            obtain ⟨ℓ, hℓ0, hUker⟩ := Submodule.exists_le_ker_of_lt_top U hUlt
            set d : Lifting.Plus H → ℝ := fun g => ℓ (fun j => if g = j then 1 else 0) with hd_def
            have hℓd : ∀ v, ℓ v = d ⬝ᵥ v := by
              intro v
              conv_lhs => rw [pi_eq_sum_univ v]
              simp [map_sum, map_smul, dotProduct, hd_def, mul_comm]
            have hℓdir : ∀ u ∈ (affineSpan ℝ Tt).direction, ℓ u = 0 := fun u hu =>
              LinearMap.mem_ker.mp (hUker (Submodule.mem_sup_left hu))
            have hℓx : ℓ (x - p) = 0 :=
              LinearMap.mem_ker.mp (hUker (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
            have hd0 : d = 0 := by
              apply hnopert
              · intro g hg
                have hs := hT_add h w₁ hw₁.1 g
                have hst : as ⬝ᵥ Lifting.castVec (w₁ + N • Pi.single g 1 : Lifting.Plus H → ℕ) = b := by
                  rw [hdot_add, hg, ← hw₁t]; simp
                have hmem : Lifting.castVec (w₁ + N • Pi.single g 1 : Lifting.Plus H → ℕ) ∈ affineSpan ℝ Tt :=
                  subset_affineSpan ℝ _ ⟨_, ⟨hs, hst⟩, rfl⟩
                have := hℓdir _ (AffineSubspace.vsub_mem_direction hmem hpA)
                rw [hℓd, vsub_eq_sub, dotProduct_sub, hdot_add] at this
                have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
                have : (N : ℝ) * d g = 0 := by linarith
                exact (mul_eq_zero.mp this).resolve_left hN
              · intro w hw htw
                have hmem : Lifting.castVec w ∈ affineSpan ℝ Tt :=
                  subset_affineSpan ℝ _ ⟨w, ⟨hw.1, htw.symm⟩, rfl⟩
                have h1 := hℓdir _ (AffineSubspace.vsub_mem_direction hmem hpA)
                rw [hℓd, vsub_eq_sub, dotProduct_sub] at h1
                rw [hℓd, dotProduct_sub] at hℓx
                linarith
            apply hℓ0
            exact LinearMap.ext fun v => by rw [hℓd, hd0]; simp
        have := hall as b hface'
        rw [hL] at this
        rw [hb_def] at this
        linarith
