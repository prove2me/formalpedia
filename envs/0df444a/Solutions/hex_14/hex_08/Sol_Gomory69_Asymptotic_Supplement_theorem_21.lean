-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_21
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:01.626593+00:00
-- url     : https://prove2.me/submissions/88dbe97f-8111-4b93-a2b4-c6f1cff7e5e1

import Mathlib
import Definitions.hex_ba.hex_0a.Def_Gomory69_Asymptotic_Supplement_SpecialFace

open Gomory69
open Gomory69.Asymptotic
open Gomory69.Asymptotic.Supplement

theorem solution {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [IsAddCyclic H]
    (ψ : G →+ H) (honto : Function.Surjective ψ) (horder : 2 < Fintype.card H)
    (g₀ : ψ.ker) (π₁ : Gomory69.Lifting.Plus ψ.ker → ℝ)
    (hπ₁ : Gomory69.Lifting.IsFace ψ.ker g₀ π₁ 1)
    (π₂ : Gomory69.Lifting.Plus H → ℝ) (hspecial : IsSpecial π₂) :
    Gomory69.Lifting.IsFace G (g₀ : G) (combineCoeff ψ π₁ π₂) 1 := by
      classical
      obtain ⟨h₁, hord, hval⟩ := hspecial
      have hnpos : 0 < Fintype.card H := by omega
      have hnR : (0:ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast hnpos
      have huniq : ∀ a b : ℕ, a < Fintype.card H → b < Fintype.card H → a • h₁ = b • h₁ → a = b := by
        intro a b ha hb hab
        rw [nsmul_inj_mod, hord, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
        exact hab
      have hexists : ∀ h : H, ∃ m : ℕ, m < Fintype.card H ∧ m • h₁ = h := by
        have hinj : Function.Injective (fun i : Fin (Fintype.card H) => (i : ℕ) • h₁) := by
          intro i j hij
          exact Fin.ext (huniq _ _ i.2 j.2 hij)
        have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
        intro h
        obtain ⟨i, hi⟩ := hbij.2 h
        exact ⟨i, i.2, hi⟩
      choose q hqlt hqeq using hexists
      have hq_of : ∀ h : H, ∀ m, m < Fintype.card H → m • h₁ = h → q h = m := fun h m hm he =>
        huniq _ _ (hqlt h) hm ((hqeq h).trans he.symm)
      have hq0 : ∀ h : H, q h = 0 ↔ h = 0 := by
        intro h
        constructor
        · intro e; rw [← hqeq h, e, zero_nsmul]
        · intro e; exact hq_of h 0 hnpos (by rw [e, zero_nsmul])
      have hnh : Fintype.card H • h₁ = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero h₁
      have hqneg : ∀ h : H, h ≠ 0 → q (-h) = Fintype.card H - q h := by
        intro h hh
        have hle : q h ≤ Fintype.card H := (hqlt h).le
        have hpos : 0 < q h := Nat.pos_of_ne_zero (fun e => hh ((hq0 h).1 e))
        apply hq_of
        · omega
        · have : (Fintype.card H - q h) • h₁ + q h • h₁ = 0 := by
            rw [← add_nsmul, Nat.sub_add_cancel hle, hnh]
          rw [hqeq] at this
          exact eq_neg_of_add_eq_zero_left this
      have hqadd : ∀ h h' : H, q h + q h' < Fintype.card H → q (h + h') = q h + q h' := by
        intro h h' hlt
        apply hq_of _ _ hlt
        rw [add_nsmul, hqeq, hqeq]
      have hg₀ : ψ (g₀ : G) = 0 := AddMonoidHom.mem_ker.1 g₀.2
      have hπval : ∀ g : Gomory69.Lifting.Plus G, ψ g.1 ≠ 0 →
          combineCoeff ψ π₁ π₂ g = (q (ψ g.1) : ℝ) / Fintype.card H := by
        intro g hg
        have h1 := hval (q (ψ g.1)) (Nat.pos_of_ne_zero (fun h => hg ((hq0 _).1 h))) (hqlt _)
        rw [← h1]
        unfold combineCoeff Gomory69.Lifting.ext
        rw [dif_neg hg, dif_neg (by rw [hqeq]; exact hg)]
        congr 1
        exact Subtype.ext (hqeq _).symm
      -- K-side embedding
      let j : Gomory69.Lifting.Plus ψ.ker → Gomory69.Lifting.Plus G :=
        fun k => ⟨k.1.1, fun h => k.2 (Subtype.ext h)⟩
      have hjinj : Function.Injective j := by
        intro a b h
        have h' : a.1.1 = b.1.1 := congrArg (fun x : Gomory69.Lifting.Plus G => (x : G)) h
        exact Subtype.ext (Subtype.ext h')
      have hπj : ∀ k, combineCoeff ψ π₁ π₂ (j k) = π₁ k := by
        intro k
        unfold combineCoeff
        rw [dif_pos (AddMonoidHom.mem_ker.1 k.1.2)]
      have hreR : ∀ f : Gomory69.Lifting.Plus G → ℝ,
          ∑ g, (if ψ g.1 = 0 then f g else 0) = ∑ k, f (j k) := by
        intro f
        symm
        apply Fintype.sum_of_injective j hjinj
        · intro g hg
          rw [if_neg]
          intro h
          exact hg ⟨⟨⟨g.1, h⟩, fun e => g.2 (congrArg Subtype.val e)⟩, rfl⟩
        · intro k
          rw [if_pos (AddMonoidHom.mem_ker.1 k.1.2)]
      have hreG : ∀ f : Gomory69.Lifting.Plus G → G,
          ∑ g, (if ψ g.1 = 0 then f g else 0) = ∑ k, f (j k) := by
        intro f
        symm
        apply Fintype.sum_of_injective j hjinj
        · intro g hg
          rw [if_neg]
          intro h
          exact hg ⟨⟨⟨g.1, h⟩, fun e => g.2 (congrArg Subtype.val e)⟩, rfl⟩
        · intro k
          rw [if_pos (AddMonoidHom.mem_ker.1 k.1.2)]
      have hdecomp : ∀ t : Gomory69.Lifting.Plus G → ℕ,
          combineCoeff ψ π₁ π₂ ⬝ᵥ Gomory69.Lifting.castVec t =
            π₁ ⬝ᵥ Gomory69.Lifting.castVec (fun k => t (j k)) +
              ((∑ g, t g * q (ψ g.1) : ℕ) : ℝ) / Fintype.card H := by
        intro t
        have hterm : ∀ g : Gomory69.Lifting.Plus G,
            combineCoeff ψ π₁ π₂ g * (t g : ℝ) =
              (if ψ g.1 = 0 then combineCoeff ψ π₁ π₂ g * (t g : ℝ) else 0) +
                ((t g * q (ψ g.1) : ℕ) : ℝ) / Fintype.card H := by
          intro g
          by_cases hg : ψ g.1 = 0
          · rw [if_pos hg, (hq0 _).2 hg]; simp
          · rw [if_neg hg, hπval g hg]; push_cast; ring
        unfold dotProduct Gomory69.Lifting.castVec
        rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_add_distrib, hreR]
        rw [Nat.cast_sum, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl (fun k _ => by rw [hπj])
      have hsumdecomp : ∀ t : Gomory69.Lifting.Plus G → ℕ, (∀ g, ψ g.1 ≠ 0 → t g = 0) →
          ∑ g, t g • (g : G) = ((∑ k, t (j k) • k : ψ.ker) : G) := by
        intro t ht
        have : ∀ g : Gomory69.Lifting.Plus G, t g • (g : G) =
            (if ψ g.1 = 0 then t g • (g : G) else 0) := by
          intro g
          by_cases hg : ψ g.1 = 0
          · rw [if_pos hg]
          · rw [if_neg hg, ht g hg, zero_smul]
        rw [Finset.sum_congr rfl (fun g _ => this g), hreG]
        rw [AddSubgroup.val_finsetSum]
        rfl
      obtain ⟨hne1, hvalid1, hspan1⟩ := hπ₁
      have hk1 : ∃ k₁, π₁ k₁ ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hne1 (funext hcon)
      obtain ⟨k₁, hk₁⟩ := hk1
      have hx₀ : π₁ ⬝ᵥ ((π₁ k₁)⁻¹ • Pi.single k₁ (1:ℝ)) = 1 := by
        rw [dotProduct_smul, dotProduct_single, smul_eq_mul]; field_simp
      have hS₁ne : ∃ t₀, t₀ ∈ Gomory69.Lifting.T ψ.ker g₀ ∧
          π₁ ⬝ᵥ Gomory69.Lifting.castVec t₀ = 1 := by
        by_contra hcon
        have hempty : (Gomory69.Lifting.castVec '' {t | t ∈ Gomory69.Lifting.T ψ.ker g₀ ∧
            π₁ ⬝ᵥ Gomory69.Lifting.castVec t = 1}) = ∅ := by
          rw [Set.image_eq_empty]; ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ht; exact hcon ⟨t, ht⟩
        have hmem : ((π₁ k₁)⁻¹ • Pi.single k₁ (1:ℝ)) ∈ ({x | π₁ ⬝ᵥ x = 1} : Set _) := hx₀
        rw [← hspan1, hempty, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hmem
        exact hmem
      obtain ⟨t₀, ht₀T, ht₀⟩ := hS₁ne
      have hπ₁nn : ∀ k, 0 ≤ π₁ k := by
        intro k
        have hmpos : 0 < addOrderOf (k : ψ.ker) := addOrderOf_pos _
        have hT : t₀ + Pi.single k (addOrderOf (k : ψ.ker)) ∈ Gomory69.Lifting.T ψ.ker g₀ := by
          refine ⟨?_, ?_⟩
          · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            rw [ht₀T.1, Fintype.sum_eq_single k (fun b hb => by rw [Pi.single_eq_of_ne hb, zero_smul])]
            rw [Pi.single_eq_same, addOrderOf_nsmul_eq_zero, add_zero]
          · intro h
            have := congrFun h k
            rw [Pi.add_apply, Pi.single_eq_same] at this
            simp only [Pi.zero_apply] at this
            omega
        have := hvalid1 _ hT
        have hc : Gomory69.Lifting.castVec (t₀ + Pi.single k (addOrderOf (k : ψ.ker))) =
            Gomory69.Lifting.castVec t₀ + Pi.single k ((addOrderOf (k : ψ.ker) : ℕ) : ℝ) := by
          funext x
          by_cases hx : x = k
          · subst hx; simp [Gomory69.Lifting.castVec]
          · simp [Gomory69.Lifting.castVec, Pi.single_eq_of_ne hx]
        rw [hc, dotProduct_add, ht₀, dotProduct_single] at this
        have hmR : (0:ℝ) < ((addOrderOf (k : ψ.ker) : ℕ) : ℝ) := by exact_mod_cast hmpos
        nlinarith
      have hdotnn : ∀ t : Gomory69.Lifting.Plus ψ.ker → ℕ, 0 ≤ π₁ ⬝ᵥ Gomory69.Lifting.castVec t :=
        fun t => Finset.sum_nonneg (fun k _ => mul_nonneg (hπ₁nn k) (Nat.cast_nonneg _))
      have hvalid : ∀ t ∈ Gomory69.Lifting.T G (g₀ : G),
          1 ≤ combineCoeff ψ π₁ π₂ ⬝ᵥ Gomory69.Lifting.castVec t := by
        intro t ht
        rw [hdecomp]
        have hdvd : Fintype.card H ∣ ∑ g, t g * q (ψ g.1) := by
          rw [← hord]
          apply addOrderOf_dvd_of_nsmul_eq_zero
          rw [Finset.sum_smul]
          have := congrArg ψ ht.1
          rw [map_sum, hg₀] at this
          rw [← this]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [map_nsmul, ← smul_smul, hqeq]
        by_cases hN : ∑ g, t g * q (ψ g.1) = 0
        · have hzero : ∀ g : Gomory69.Lifting.Plus G, ψ g.1 ≠ 0 → t g = 0 := by
            intro g hg
            have := (Finset.sum_eq_zero_iff.1 hN) g (Finset.mem_univ _)
            rcases Nat.mul_eq_zero.1 this with h | h
            · exact h
            · exact absurd ((hq0 _).1 h) hg
          have hT1 : (fun k => t (j k)) ∈ Gomory69.Lifting.T ψ.ker g₀ := by
            refine ⟨?_, ?_⟩
            · apply Subtype.ext
              rw [← hsumdecomp t hzero]; exact ht.1
            · intro h
              apply ht.2
              funext g
              by_cases hg : ψ g.1 = 0
              · have := congrFun h ⟨⟨g.1, hg⟩, fun e => g.2 (congrArg Subtype.val e)⟩
                exact this
              · exact hzero g hg
          have := hvalid1 _ hT1
          rw [hN]; simp only [Nat.cast_zero, zero_div, add_zero]; exact this
        · have hge : Fintype.card H ≤ ∑ g, t g * q (ψ g.1) :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
          have : (1:ℝ) ≤ ((∑ g, t g * q (ψ g.1) : ℕ) : ℝ) / Fintype.card H := by
            rw [le_div_iff₀ hnR, one_mul]; exact_mod_cast hge
          linarith [hdotnn (fun k => t (j k))]
      let E : G → Gomory69.Lifting.Plus G → ℝ := fun a g => if (g : G) = a then 1 else 0
      let tN : G → Gomory69.Lifting.Plus G → ℕ := fun a g => if (g : G) = a then 1 else 0
      have hcastE : ∀ a, Gomory69.Lifting.castVec (tN a) = E a := by
        intro a; funext g; simp only [Gomory69.Lifting.castVec, tN, E]; split_ifs <;> simp
      have hcast_add : ∀ s t : Gomory69.Lifting.Plus G → ℕ, Gomory69.Lifting.castVec (s + t) =
          Gomory69.Lifting.castVec s + Gomory69.Lifting.castVec t := by
        intro s t; funext g; simp [Gomory69.Lifting.castVec]
      have hsum_add : ∀ s t : Gomory69.Lifting.Plus G → ℕ, ∑ g, (s + t) g • (g : G) =
          ∑ g, s g • (g:G) + ∑ g, t g • (g:G) := by
        intro s t; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      have hsumN : ∀ a : G, a ≠ 0 → ∑ g, tN a g • (g : G) = a := by
        intro a ha
        rw [Fintype.sum_eq_single ⟨a, ha⟩]
        · simp [tN]
        · intro g hg
          have : (g : G) ≠ a := fun h => hg (Subtype.ext h)
          simp [tN, this]
      have hdotE : ∀ (v : Gomory69.Lifting.Plus G → ℝ) (a : G) (ha : a ≠ 0),
          v ⬝ᵥ E a = v ⟨a, ha⟩ := by
        intro v a ha
        unfold dotProduct
        rw [Fintype.sum_eq_single ⟨a, ha⟩]
        · simp [E]
        · intro g hg
          have : (g : G) ≠ a := fun h => hg (Subtype.ext h)
          simp [E, this]
      have hpos_tN : ∀ a : G, a ≠ 0 → ∀ s : Gomory69.Lifting.Plus G → ℕ, tN a + s ≠ 0 := by
        intro a ha s h
        have := congrFun h ⟨a, ha⟩
        simp [tN] at this
      have hne0 : ∀ a : G, ψ a ≠ 0 → a ≠ 0 := fun a h e => h (by rw [e, map_zero])
      have hπE : ∀ a (ha : ψ a ≠ 0),
          combineCoeff ψ π₁ π₂ ⬝ᵥ E a = (q (ψ a) : ℝ) / Fintype.card H := by
        intro a ha
        rw [hdotE _ a (hne0 a ha)]
        exact hπval ⟨a, hne0 a ha⟩ ha
      set S := Gomory69.Lifting.castVec '' {t | t ∈ Gomory69.Lifting.T G (g₀ : G) ∧
        combineCoeff ψ π₁ π₂ ⬝ᵥ Gomory69.Lifting.castVec t = 1} with hS
      have htight : ∀ t : Gomory69.Lifting.Plus G → ℕ, ∑ g, t g • (g : G) = g₀ → t ≠ 0 →
          combineCoeff ψ π₁ π₂ ⬝ᵥ Gomory69.Lifting.castVec t = 1 →
          Gomory69.Lifting.castVec t ∈ Submodule.span ℝ S := by
        intro t h1 h2 h3
        exact Submodule.subset_span ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have C2 : ∀ a : G, ψ a ≠ 0 → E a + E ((g₀ : G) - a) ∈ Submodule.span ℝ S := by
        intro a ha
        have hb : ψ ((g₀ : G) - a) ≠ 0 := by
          rw [map_sub, hg₀, zero_sub]; exact neg_ne_zero.2 ha
        have hq2 : q (ψ ((g₀:G) - a)) = Fintype.card H - q (ψ a) := by
          rw [map_sub, hg₀, zero_sub]; exact hqneg _ ha
        have hle : q (ψ a) ≤ Fintype.card H := (hqlt _).le
        have := htight (tN a + tN ((g₀:G) - a))
          (by rw [hsum_add, hsumN a (hne0 a ha), hsumN _ (hne0 _ hb)]; abel)
          (hpos_tN a (hne0 a ha) _) (by
            rw [hcast_add, hcastE, hcastE, dotProduct_add, hπE a ha, hπE _ hb, hq2, Nat.cast_sub hle]
            field_simp; ring)
        rwa [hcast_add, hcastE, hcastE] at this
      have C3 : ∀ a b : G, ψ a ≠ 0 → ψ b ≠ 0 → q (ψ a) + q (ψ b) < Fintype.card H →
          E a + E b + E ((g₀ : G) - a - b) ∈ Submodule.span ℝ S := by
        intro a b ha hb hlt
        have hab : q (ψ a + ψ b) = q (ψ a) + q (ψ b) := hqadd _ _ hlt
        have hab0 : ψ a + ψ b ≠ 0 := by
          intro e; rw [e, (hq0 0).2 rfl] at hab
          have := Nat.pos_of_ne_zero (fun e => ha ((hq0 _).1 e)); omega
        have hc : ψ ((g₀ : G) - a - b) = -(ψ a + ψ b) := by rw [map_sub, map_sub, hg₀]; abel
        have hc0 : ψ ((g₀ : G) - a - b) ≠ 0 := by rw [hc]; exact neg_ne_zero.2 hab0
        have hqc : q (ψ ((g₀ : G) - a - b)) = Fintype.card H - (q (ψ a) + q (ψ b)) := by
          rw [hc, hqneg _ hab0, hab]
        have := htight (tN a + tN b + tN ((g₀:G) - a - b))
          (by rw [hsum_add, hsum_add, hsumN a (hne0 a ha), hsumN b (hne0 b hb),
                hsumN _ (hne0 _ hc0)]; abel)
          (by rw [add_assoc]; exact hpos_tN a (hne0 a ha) _)
          (by
            rw [hcast_add, hcast_add, hcastE, hcastE, hcastE, dotProduct_add, dotProduct_add,
              hπE a ha, hπE b hb, hπE _ hc0, hqc, Nat.cast_sub hlt.le]
            push_cast
            field_simp; ring)
        rwa [hcast_add, hcast_add, hcastE, hcastE, hcastE] at this
      have C1 : ∀ a b : G, ψ a ≠ 0 → ψ b ≠ 0 → q (ψ a) + q (ψ b) < Fintype.card H →
          E a + E b - E (a + b) ∈ Submodule.span ℝ S := by
        intro a b ha hb hlt
        have hab : ψ (a + b) ≠ 0 := by
          rw [map_add]; intro e; have h := hqadd _ _ hlt; rw [e, (hq0 0).2 rfl] at h
          have := Nat.pos_of_ne_zero (fun e => ha ((hq0 _).1 e)); omega
        have h3 := C3 a b ha hb hlt
        have h2 := C2 (a + b) hab
        have : E a + E b - E (a + b) = (E a + E b + E ((g₀:G) - a - b)) -
            (E (a + b) + E ((g₀ : G) - (a + b))) := by
          rw [sub_sub (g₀ : G) a b]; abel
        rw [this]; exact Submodule.sub_mem _ h3 h2
      obtain ⟨u, hu⟩ := honto h₁
      have hqu : q (ψ u) = 1 := hq_of _ 1 (by omega) (by rw [one_nsmul, hu])
      have hu0 : ψ u ≠ 0 := fun e => by rw [e, (hq0 0).2 rfl] at hqu; exact absurd hqu (by norm_num)
      set L := Submodule.span ℝ S with hL
      have hshift : ∀ k : G, ψ k = 0 → ψ (u + k) = ψ u := by intro k hk; rw [map_add, hk, add_zero]
      have hcadd : ∀ k k' : G, ψ k = 0 → ψ k' = 0 →
          (E (u + k) - E u) + (E (u + k') - E u) - (E (u + (k + k')) - E u) ∈ L := by
        intro k k' hk hk'
        have hkk : ψ (k + k') = 0 := by rw [map_add, hk, hk', add_zero]
        have h2 : q (ψ (u+k)) + q (ψ (u + k')) < Fintype.card H := by
          rw [hshift k hk, hshift k' hk', hqu]; omega
        have h2' : q (ψ u) + q (ψ (u + (k + k'))) < Fintype.card H := by
          rw [hshift _ hkk, hqu]; omega
        have A := C1 (u + k) (u + k') (by rw [hshift k hk]; exact hu0)
          (by rw [hshift k' hk']; exact hu0) h2
        have B := C1 u (u + (k + k')) hu0 (by rw [hshift _ hkk]; exact hu0) h2'
        have heq : u + k + (u + k') = u + (u + (k + k')) := by abel
        rw [heq] at A
        have : (E (u + k) - E u) + (E (u + k') - E u) - (E (u + (k + k')) - E u) =
            (E (u + k) + E (u + k') - E (u + (u + (k + k')))) -
              (E u + E (u + (k + k')) - E (u + (u + (k + k'))) ) := by abel
        rw [this]; exact L.sub_mem A B
      have Cc : ∀ k : G, ψ k = 0 → E (u + k) - E u ∈ L := by
        intro k hk
        have hind : ∀ m : ℕ, (m : ℝ) • (E (u + k) - E u) - (E (u + m • k) - E u) ∈ L := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hmk : ψ (m • k) = 0 := by rw [map_nsmul, hk, nsmul_zero]
            have := L.add_mem ih (hcadd k (m • k) hk hmk)
            convert this using 1
            rw [succ_nsmul, add_comm (m • k) k]; push_cast; rw [add_smul, one_smul]; abel
        have h := hind (addOrderOf k)
        rw [addOrderOf_nsmul_eq_zero, add_zero, sub_self, sub_zero] at h
        have hpos : (0:ℝ) < (addOrderOf k : ℝ) := by exact_mod_cast addOrderOf_pos k
        have := L.smul_mem ((addOrderOf k : ℝ))⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
      have Cp : ∀ m : ℕ, 1 ≤ m → m < Fintype.card H → ∀ k : G, ψ k = 0 →
          E (m • u + k) - (m : ℝ) • E u ∈ L := by
        intro m hm1
        induction m, hm1 using Nat.le_induction with
        | base => intro _ k hk; simpa using Cc k hk
        | succ m hm ih =>
          intro hmn k hk
          have ih' := ih (by omega) k hk
          have hψa : ψ (m • u + k) = m • h₁ := by rw [map_add, map_nsmul, hu, hk, add_zero]
          have hqa : q (ψ (m • u + k)) = m := hq_of _ m (by omega) hψa.symm
          have ha0 : ψ (m • u + k) ≠ 0 := fun e => by rw [e, (hq0 0).2 rfl] at hqa; omega
          have A := C1 (m • u + k) u ha0 hu0 (by rw [hqa, hqu]; omega)
          have e : (m + 1) • u + k = m • u + k + u := by rw [succ_nsmul]; abel
          rw [e]
          have := L.sub_mem ih' A
          convert this using 1
          push_cast; rw [add_smul, one_smul]; abel
      have Cu : E u ∈ L := by
        have hn1 : 1 ≤ Fintype.card H - 1 := by omega
        have hk₀0 : ψ ((g₀ : G) - u - (Fintype.card H - 1) • u) = 0 := by
          rw [map_sub, map_sub, map_nsmul, hg₀, hu]
          have : (1 + (Fintype.card H - 1)) • h₁ = 0 := by
            rw [Nat.add_sub_cancel' (by omega), hnh]
          rw [add_nsmul, one_nsmul] at this
          rw [zero_sub, sub_eq_add_neg, ← neg_add, this, neg_zero]
        have A := Cp (Fintype.card H - 1) hn1 (by omega) _ hk₀0
        have e : (Fintype.card H - 1) • u + ((g₀ : G) - u - (Fintype.card H - 1) • u) =
            (g₀ : G) - u := by abel
        rw [e] at A
        have B := C2 u hu0
        have := L.sub_mem B A
        have e2 : E u + E ((g₀:G) - u) - (E ((g₀ : G) - u) - ((Fintype.card H - 1 : ℕ) : ℝ) • E u)
            = (Fintype.card H : ℝ) • E u := by
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card H), Nat.cast_one, sub_smul, one_smul]; abel
        rw [e2] at this
        have := L.smul_mem ((Fintype.card H : ℝ))⁻¹ this
        rwa [smul_smul, inv_mul_cancel₀ hnR.ne', one_smul] at this
      let ι : (Gomory69.Lifting.Plus ψ.ker → ℝ) →ₗ[ℝ] (Gomory69.Lifting.Plus G → ℝ) :=
        { toFun := fun x g => if h : ψ g.1 = 0 then
              x ⟨⟨g.1, h⟩, fun e => g.2 (congrArg Subtype.val e)⟩ else 0
          map_add' := by intro x y; funext g; simp only [Pi.add_apply]; split_ifs <;> simp
          map_smul' := by
            intro c x; funext g; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
      set S₁ := Gomory69.Lifting.castVec '' {t | t ∈ Gomory69.Lifting.T ψ.ker g₀ ∧
        π₁ ⬝ᵥ Gomory69.Lifting.castVec t = 1} with hS₁
      have himg : ι '' S₁ ⊆ S := by
        rintro _ ⟨_, ⟨t₁, ⟨ht₁T, ht₁⟩, rfl⟩, rfl⟩
        let t : Gomory69.Lifting.Plus G → ℕ := fun g => if h : ψ g.1 = 0 then
          t₁ ⟨⟨g.1, h⟩, fun e => g.2 (congrArg Subtype.val e)⟩ else 0
        have hoff : ∀ g, ψ g.1 ≠ 0 → t g = 0 := fun g hg => dif_neg hg
        have htj : (fun k => t (j k)) = t₁ := by
          funext k; exact dif_pos (AddMonoidHom.mem_ker.1 k.1.2)
        refine ⟨t, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hsumdecomp t hoff]
          have e : ∀ k, t (j k) = t₁ k := fun k => congrFun htj k
          simp only [e]
          exact congrArg Subtype.val ht₁T.1
        · intro h; apply ht₁T.2; rw [← htj, h]; rfl
        · rw [hdecomp, htj, ht₁]
          have : ∑ g, t g * q (ψ g.1) = 0 := Finset.sum_eq_zero (fun g _ => by
            by_cases hg : ψ g.1 = 0
            · rw [(hq0 _).2 hg, mul_zero]
            · rw [hoff g hg, zero_mul])
          rw [this]; simp
        · funext g
          simp only [Gomory69.Lifting.castVec, ι, t, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> simp
      have hK : ∀ y, y ∈ ((affineSpan ℝ S₁ : AffineSubspace ℝ _) : Set _) →
          y ∈ Submodule.span ℝ S₁ := by
        intro y hy
        refine affineSpan_induction hy (fun x hx => Submodule.subset_span hx) ?_
        intro c a b w ha hb hw
        simp only [vsub_eq_sub, vadd_eq_add]
        exact (Submodule.span ℝ S₁).add_mem
          ((Submodule.span ℝ S₁).smul_mem c ((Submodule.span ℝ S₁).sub_mem ha hb)) hw
      have CK : ∀ k : G, ψ k = 0 → E k ∈ L := by
        intro k hk
        by_cases hk0 : k = 0
        · have : E k = 0 := by
            funext g; simp only [E]; rw [if_neg]
            · rfl
            · intro e; exact g.2 (e.trans hk0)
          rw [this]; exact L.zero_mem
        · let kk : Gomory69.Lifting.Plus ψ.ker := ⟨⟨k, hk⟩, fun e => hk0 (congrArg Subtype.val e)⟩
          have hy : Pi.single kk (1:ℝ) + (1 - π₁ kk) • ((π₁ k₁)⁻¹ • Pi.single k₁ (1:ℝ)) ∈
              Submodule.span ℝ S₁ := by
            apply hK
            rw [hspan1]
            show π₁ ⬝ᵥ (Pi.single kk (1:ℝ) + (1 - π₁ kk) • ((π₁ k₁)⁻¹ • Pi.single k₁ (1:ℝ))) = 1
            rw [dotProduct_add, dotProduct_smul, hx₀, dotProduct_single, smul_eq_mul]; ring
          have hx : ((π₁ k₁)⁻¹ • Pi.single k₁ (1:ℝ)) ∈ Submodule.span ℝ S₁ := by
            apply hK; rw [hspan1]; exact hx₀
          have hsingle : Pi.single kk (1:ℝ) ∈ Submodule.span ℝ S₁ := by
            have := (Submodule.span ℝ S₁).sub_mem hy ((Submodule.span ℝ S₁).smul_mem (1 - π₁ kk) hx)
            rwa [add_sub_cancel_right] at this
          have hmap : ι (Pi.single kk (1:ℝ)) ∈ L := by
            have := Submodule.mem_map_of_mem (f := ι) hsingle
            rw [← Submodule.span_image] at this
            exact Submodule.span_mono himg this
          have : ι (Pi.single kk (1:ℝ)) = E k := by
            funext g
            simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, E]
            by_cases hg : (g : G) = k
            · have hg' : ψ g.1 = 0 := by rw [hg]; exact hk
              rw [dif_pos hg', if_pos hg]
              have : (⟨⟨g.1, hg'⟩, fun e => g.2 (congrArg Subtype.val e)⟩ :
                  Gomory69.Lifting.Plus ψ.ker) = kk := Subtype.ext (Subtype.ext hg)
              rw [this, Pi.single_eq_same]
            · rw [if_neg hg]
              split_ifs with hg'
              · apply Pi.single_eq_of_ne; intro e
                exact hg (congrArg (fun z : Gomory69.Lifting.Plus ψ.ker => (z.1 : G)) e)
              · rfl
          rw [← this]; exact hmap
      have Call : ∀ a : G, E a ∈ L := by
        intro a
        by_cases ha : ψ a = 0
        · exact CK a ha
        · have hm1 : 1 ≤ q (ψ a) := Nat.pos_of_ne_zero (fun e => ha ((hq0 _).1 e))
          have hk : ψ (a - q (ψ a) • u) = 0 := by rw [map_sub, map_nsmul, hu, hqeq, sub_self]
          have A := Cp (q (ψ a)) hm1 (hqlt _) _ hk
          rw [add_sub_cancel] at A
          have := L.add_mem A (L.smul_mem ((q (ψ a) : ℝ)) Cu)
          rwa [sub_add_cancel] at this
      have hSdot : ∀ y ∈ S, combineCoeff ψ π₁ π₂ ⬝ᵥ y = 1 := by
        rintro _ ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      refine ⟨?_, hvalid, ?_⟩
      · intro h
        have := hπE u hu0
        rw [h, zero_dotProduct, hqu] at this
        have hp : (0:ℝ) < ((1:ℕ):ℝ) / Fintype.card H := div_pos (by norm_num) hnR
        linarith
      · ext x
        constructor
        · intro hx
          refine affineSpan_induction hx hSdot ?_
          intro c a b w ha hb hw
          show combineCoeff ψ π₁ π₂ ⬝ᵥ (c • (a -ᵥ b) +ᵥ w) = 1
          rw [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub]
          rw [show combineCoeff ψ π₁ π₂ ⬝ᵥ a = 1 from ha, show combineCoeff ψ π₁ π₂ ⬝ᵥ b = 1 from hb,
            show combineCoeff ψ π₁ π₂ ⬝ᵥ w = 1 from hw]
          simp
        · intro hx
          have hx' : combineCoeff ψ π₁ π₂ ⬝ᵥ x = 1 := hx
          have hxL : x ∈ L := by
            have : x = ∑ g, x g • E g.1 := by
              funext g'
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E]
              rw [Finset.sum_eq_single g']
              · simp
              · intro b _ hb; rw [if_neg (fun e => hb (Subtype.ext e).symm)]; ring
              · simp
            rw [this]; exact L.sum_mem (fun g _ => L.smul_mem _ (Call g.1))
          obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hxL
          have hf : ∑ i, f i = 1 := by
            have := congrArg (fun v => combineCoeff ψ π₁ π₂ ⬝ᵥ v) hsum
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at this
            rw [hx'] at this
            rw [← this]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hSdot _ (gg i).2, mul_one]
          have hmem := affineCombination_mem_affineSpan (k := ℝ) (s := Finset.univ) hf
            (fun i => (gg i : Gomory69.Lifting.Plus G → ℝ))
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hf, hsum] at hmem
          have hle : affineSpan ℝ (Set.range (fun i => (gg i : Gomory69.Lifting.Plus G → ℝ))) ≤
              affineSpan ℝ S := affineSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact (gg i).2)
          exact hle hmem
