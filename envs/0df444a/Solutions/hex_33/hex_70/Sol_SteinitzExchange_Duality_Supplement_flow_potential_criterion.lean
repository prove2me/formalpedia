-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.flow_potential_criterion
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:31.289211+00:00
-- url     : https://prove2.me/submissions/b58f0449-fb4f-45e9-8508-c7dda4d03669

import Mathlib
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_77.hex_73.Def_SteinitzExchange_Duality_Supplement_NetworkOptimality

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement
set_option maxHeartbeats 0

/-- Theorem 7.6, pp. 307–308. Corrected integer addendum: arc weights as well
as the two boundary valuations must be integral. With w=1/2 on one interior
arc, an integer potential cannot exist; see DISPROOF.md. All real-valued
claims and the fixed-potential characterization are retained. -/
theorem solution {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A]
    (tail head : A → N) (Vp Vm : Finset N) (hdisj : Disjoint Vp Vm)
    (lo up : A → ℤ) (w : A → ℝ)
    (Bp : Finset (Vp → ℤ)) (Bm : Finset (Vm → ℤ))
    (hBp : Bp.Nonempty) (hBm : Bm.Nonempty)
    (ωp : (Vp → ℤ) → ℝ) (ωm : (Vm → ℤ) → ℝ)
    (hωp : SatisfiesEXC Bp ωp) (hωm : SatisfiesEXC Bm ωm)
    (φ : A → ℤ) (hφ : IsProblemFlow tail head Vp Vm lo up Bp Bm φ) :
    (IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm φ ↔
      ∃ q : N → ℝ, PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ q) ∧
    ((∀ x ∈ Bp, ∃ k : ℤ, ωp x = k) → (∀ x ∈ Bm, ∃ k : ℤ, ωm x = k) →
      (∀ a, ∃ k : ℤ, w a = k) →
      IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm φ →
      ∃ q : N → ℤ,
        PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ (fun v => (q v : ℝ))) ∧
    (∀ (q : N → ℝ), PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ q →
      ∀ ψ : A → ℤ, IsProblemFlow tail head Vp Vm lo up Bp Bm ψ →
        (IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm ψ ↔
          PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm ψ q)) := by
            classical
            -- key decomposition
            have key : ∀ (q : N → ℝ) (ψ : A → ℤ),
                (∀ v, v ∉ Vp → v ∉ Vm → boundary tail head ψ v = 0) →
                problemValue tail head Vp Vm w ωp ωm ψ =
                  (∑ a, potentialWeight tail head w q a * (ψ a : ℝ)) +
                  (ωp (entranceBd tail head Vp ψ) +
                    pairing (fun v : Vp => q v) (toReal (entranceBd tail head Vp ψ))) +
                  (ωm (exitBd tail head Vm ψ) +
                    pairing (fun v : Vm => q v) (toReal (exitBd tail head Vm ψ))) := by
              intro q ψ hcons
              have h1 : ∑ v, q v * (boundary tail head ψ v : ℝ) =
                  ∑ a, q (tail a) * (ψ a : ℝ) - ∑ a, q (head a) * (ψ a : ℝ) := by
                have ht : ∑ a, q (tail a) * (ψ a : ℝ) =
                    ∑ v, ∑ a ∈ Finset.univ.filter (fun a => tail a = v), q v * (ψ a : ℝ) := by
                  rw [← Finset.sum_fiberwise Finset.univ tail]
                  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
                  rw [(Finset.mem_filter.1 ha).2]
                have hh : ∑ a, q (head a) * (ψ a : ℝ) =
                    ∑ v, ∑ a ∈ Finset.univ.filter (fun a => head a = v), q v * (ψ a : ℝ) := by
                  rw [← Finset.sum_fiberwise Finset.univ head]
                  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
                  rw [(Finset.mem_filter.1 ha).2]
                rw [ht, hh, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun v _ => ?_
                simp only [boundary, Int.cast_sub, Int.cast_sum, mul_sub, Finset.mul_sum]
              have h2 : ∑ v, q v * (boundary tail head ψ v : ℝ) =
                  pairing (fun v : Vp => q v) (toReal (entranceBd tail head Vp ψ)) +
                  pairing (fun v : Vm => q v) (toReal (exitBd tail head Vm ψ)) := by
                simp only [pairing, toReal, entranceBd, exitBd]
                rw [Finset.sum_coe_sort Vp (fun v => q v * (boundary tail head ψ v : ℝ)),
                  Finset.sum_coe_sort Vm (fun v => q v * (boundary tail head ψ v : ℝ)),
                  ← Finset.sum_union hdisj]
                rw [← Finset.sum_subset (Finset.subset_univ (Vp ∪ Vm))]
                intro v _ hv
                rw [Finset.mem_union, not_or] at hv
                rw [hcons v hv.1 hv.2]; simp
              have h3 : ∑ a, potentialWeight tail head w q a * (ψ a : ℝ) =
                  arcWeight w ψ - (∑ a, q (tail a) * (ψ a : ℝ) - ∑ a, q (head a) * (ψ a : ℝ)) := by
                simp only [potentialWeight, arcWeight, add_mul, sub_mul, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib]
                ring
              rw [h3, ← h1, h2]
              simp only [problemValue]; ring
            -- arc-wise inequality
            have arcIneq : ∀ (q : N → ℝ) (φ ψ : A → ℤ),
                (∀ a, (potentialWeight tail head w q a < 0 → φ a = lo a) ∧
                  (0 < potentialWeight tail head w q a → φ a = up a)) →
                (∀ a, lo a ≤ ψ a ∧ ψ a ≤ up a) → ∀ a,
                potentialWeight tail head w q a * (ψ a : ℝ) ≤ potentialWeight tail head w q a * (φ a : ℝ) := by
              intro q φ ψ hc hb a
              rcases lt_trichotomy (potentialWeight tail head w q a) 0 with h | h | h
              · rw [(hc a).1 h]
                exact mul_le_mul_of_nonpos_left (by exact_mod_cast (hb a).1) h.le
              · rw [h]; simp
              · rw [(hc a).2 h]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hb a).2) h.le
            -- sufficiency
            have suff : ∀ (q : N → ℝ) (φ : A → ℤ), IsProblemFlow tail head Vp Vm lo up Bp Bm φ →
                PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ q →
                IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm φ := by
              intro q φ hφ hc ψ hψ
              rw [key q ψ hψ.1.2.1, key q φ hφ.1.2.1]
              have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => arcIneq q φ ψ hc.1 hψ.1.1 a
              have := hc.2.1 _ hψ.1.2.2
              have := hc.2.2 _ hψ.2
              linarith
            -- local optimality implies global optimality for M-concave functions
            have LG : ∀ (S : Finset N) (B : Finset (S → ℤ)) (ω : (S → ℤ) → ℝ) (p : S → ℝ), SatisfiesEXC B ω →
                ∀ x ∈ B, (∀ u v, x - chi u + chi v ∈ B →
                  ω (x - chi u + chi v) + pairing p (toReal (x - chi u + chi v)) ≤ ω x + pairing p (toReal x)) →
                ∀ y ∈ B, ω y + pairing p (toReal y) ≤ ω x + pairing p (toReal x) := by
              intro S B ω p hE x hx hloc
              have hpl : ∀ (a b : S → ℤ), pairing p (toReal (a + b)) = pairing p (toReal a) + pairing p (toReal b) := by
                intro a b; simp [pairing, toReal, mul_add, Finset.sum_add_distrib]
              have hpm : ∀ (a b : S → ℤ), pairing p (toReal (a - b)) = pairing p (toReal a) - pairing p (toReal b) := by
                intro a b; simp [pairing, toReal, mul_sub, Finset.sum_sub_distrib]
              have main : ∀ n : ℕ, ∀ y ∈ B, (∑ v, ((y - x) v).natAbs) = n →
                  ω y + pairing p (toReal y) ≤ ω x + pairing p (toReal x) := by
                intro n
                induction n using Nat.strong_induction_on with
                | _ n ih =>
                intro y hy hn
                by_contra hlt
                push Not at hlt
                have hne : y ≠ x := by rintro rfl; exact lt_irrefl _ hlt
                obtain ⟨u, hu⟩ : ∃ u, 0 < (y - x) u := by
                  by_contra hno
                  push Not at hno
                  obtain ⟨u0, hu0⟩ : ∃ u, y u ≠ x u := by
                    by_contra h; push Not at h; exact hne (funext h)
                  have : 0 < (x - y) u0 := by
                    have := hno u0; simp only [Pi.sub_apply] at this ⊢; omega
                  obtain ⟨v, hv, -⟩ := hE x hx y hy u0 this
                  have := hno v; simp only [Pi.sub_apply] at this hv; omega
                obtain ⟨v, hv, hy', hx', hval⟩ := hE y hy x hx u hu
                have hx'' : x - chi v + chi u ∈ B := by
                  have : x + chi u - chi v = x - chi v + chi u := by abel
                  rwa [this] at hx'
                have hl := hloc v u hx''
                have heq : x + chi u - chi v = x - chi v + chi u := by abel
                rw [heq] at hval
                have huv : u ≠ v := by rintro rfl; omega
                have hdist : (∑ w, ((y - chi u + chi v - x) w).natAbs) + 2 = n := by
                  rw [← hn]
                  have hsplit : ∀ z : S → ℤ, (∑ w, (z w).natAbs) =
                      (z u).natAbs + (z v).natAbs + ∑ w ∈ (Finset.univ.erase u).erase v, (z w).natAbs := by
                    intro z
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm huv, Finset.mem_univ v⟩)]
                    ring
                  rw [hsplit, hsplit (y - x)]
                  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, ((y - chi u + chi v - x) w).natAbs =
                      ∑ w ∈ (Finset.univ.erase u).erase v, ((y - x) w).natAbs := by
                    refine Finset.sum_congr rfl fun w hw => ?_
                    have hwv := Finset.ne_of_mem_erase hw
                    have hwu := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
                    simp [chi, hwv, hwu]
                  rw [hrest]
                  have e1 : (y - chi u + chi v - x) u = (y - x) u - 1 := by
                    simp [chi, huv]; ring
                  have e2 : (y - chi u + chi v - x) v = (y - x) v + 1 := by
                    simp [chi, Ne.symm huv]; ring
                  rw [e1, e2]
                  omega
                have := ih _ (by omega) _ hy' rfl
                rw [hpl, hpm] at this hl
                linarith
              intro y hy
              exact main _ y hy rfl
            -- necessity (hard)
            -- generic Bellman–Ford
            have BF : ∀ (src dst : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → N)
                (valid : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → Prop) (c : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → ℝ),
                (∀ k, 1 ≤ k → k ≤ Fintype.card N → ∀ e : Fin k → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                  (∀ i, valid (e i)) → (∀ i, dst (e i) = src (e (finRotate k i))) → 0 ≤ ∑ i, c (e i)) →
                ∃ p : N → ℝ, ∀ l, valid l → p (dst l) ≤ p (src l) + c l := by
              intro src dst valid c H
              classical
              have HL : ∀ g : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)), g ≠ [] → g.length ≤ Fintype.card N →
                  (∀ a ∈ g, valid a) → g.IsChain (fun a b => dst a = src b) →
                  (∀ x ∈ g.getLast?, ∀ y ∈ g.head?, dst x = src y) → 0 ≤ (g.map c).sum := by
                intro g hg hlen hv hch hcl
                have hk : 1 ≤ g.length := List.length_pos_iff.2 hg
                have hrot : ∀ t : Fin g.length, (finRotate g.length t).val =
                    if t.val + 1 = g.length then 0 else t.val + 1 := by
                  intro t
                  obtain ⟨m, hm⟩ : ∃ m, g.length = m + 1 := ⟨g.length - 1, by omega⟩
                  revert t
                  rw [hm]
                  intro t
                  rw [coe_finRotate]
                  simp [Fin.ext_iff]
                have hge : ∀ (i j : ℕ) (hi : i < g.length) (hj : j < g.length), i = j → g[i] = g[j] := by
                  intros; subst_vars; rfl
                have h := H g.length hk hlen (fun t => g[t.val]) (fun t => hv _ (List.getElem_mem _)) ?_
                · rwa [Fin.sum_univ_fun_getElem] at h
                intro t
                have hr := hrot t
                by_cases ht : t.val + 1 = g.length
                · rw [if_pos ht] at hr
                  have h1 : g.getLast? = some g[t.val] := by
                    rw [List.getLast?_eq_getElem?]
                    rw [show g.length - 1 = t.val by omega]; simp
                  have h2 : g.head? = some g[(finRotate g.length t).val] := by
                    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
                    exact congrArg some (hge _ _ _ _ hr.symm)
                  exact hcl _ h1 _ h2
                · rw [if_neg ht] at hr
                  have := List.isChain_iff_getElem.1 hch t.val (by omega)
                  rw [hge _ _ _ _ hr]
                  exact this
              have DEC : ∀ f : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)), f.length = Fintype.card N + 1 → (∀ a ∈ f, valid a) →
                  f.IsChain (fun a b => dst a = src b) →
                  ∃ g : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)), g.length ≤ Fintype.card N ∧ (∀ a ∈ g, valid a) ∧
                    g.IsChain (fun a b => dst a = src b) ∧ g.getLast? = f.getLast? ∧
                    (g.map c).sum ≤ (f.map c).sum := by
                intro f hfl hfv hfc
                obtain ⟨i, j, hij, hjl, heq⟩ : ∃ i j : ℕ, ∃ _ : i < j, ∃ hj : j < f.length,
                    src (f[i]'(by omega)) = src f[j] := by
                  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
                    (fun t : Fin (Fintype.card N + 1) => src (f[t.val]'(by omega))) (by simp)
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
                  · exact ⟨a, b, h, by omega, he⟩
                  · exact ⟨b, a, h, by omega, he.symm⟩
                have hil : i < f.length := by omega
                obtain ⟨f1, hf1⟩ : ∃ f1, f1 = f.take i := ⟨_, rfl⟩
                obtain ⟨D, hDd⟩ : ∃ D, D = f.drop i := ⟨_, rfl⟩
                obtain ⟨f2, hf2⟩ : ∃ f2, f2 = D.take (j - i) := ⟨_, rfl⟩
                obtain ⟨f3, hf3⟩ : ∃ f3, f3 = D.drop (j - i) := ⟨_, rfl⟩
                have hD : f2 ++ f3 = D := by rw [hf2, hf3]; exact List.take_append_drop _ _
                have hf : f1 ++ (f2 ++ f3) = f := by rw [hD, hf1, hDd]; exact List.take_append_drop _ _
                have hl1 : f1.length = i := by rw [hf1, List.length_take]; omega
                have hl2 : f2.length = j - i := by rw [hf2, hDd, List.length_take, List.length_drop]; omega
                have hl3 : f3.length = f.length - j := by
                  rw [hf3, hDd, List.length_drop, List.length_drop]; omega
                have hh2 : f2.head? = some f[i] := by
                  rw [List.head?_eq_getElem?, hf2, hDd, List.getElem?_take, if_pos (by omega),
                    List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hil]
                have hh3 : f3.head? = some f[j] := by
                  rw [List.head?_eq_getElem?, hf3, hDd, List.getElem?_drop, List.getElem?_drop,
                    show i + (j - i + 0) = j by omega, List.getElem?_eq_getElem hjl]
                have hmem : ∀ a, a ∈ f1 ∨ a ∈ f2 ∨ a ∈ f3 → valid a := by
                  intro a ha
                  apply hfv
                  rw [← hf]
                  simp only [List.mem_append]
                  exact ha
                rw [← hf] at hfc
                obtain ⟨c1, c23, J1⟩ := List.isChain_append.1 hfc
                obtain ⟨c2, c3, J2⟩ := List.isChain_append.1 c23
                have hf2ne : f2 ≠ [] := by
                  intro h; rw [h] at hl2; simp at hl2; omega
                have hf3ne : f3 ≠ [] := by
                  intro h; rw [h] at hl3; simp at hl3; omega
                have hcost2 : 0 ≤ (f2.map c).sum := by
                  apply HL f2 hf2ne (by omega) (fun a ha => hmem a (Or.inr (Or.inl ha))) c2
                  intro x hx y hy
                  rw [hh2] at hy
                  cases hy
                  rw [heq]
                  exact J2 x hx _ hh3
                obtain ⟨z, hz⟩ : ∃ z, f3.getLast? = some z := by
                  cases h : f3.getLast? with
                  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hf3ne
                  | some z => exact ⟨z, rfl⟩
                refine ⟨f1 ++ f3, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [List.length_append]; omega
                · intro a ha
                  rcases List.mem_append.1 ha with h | h
                  · exact hmem a (Or.inl h)
                  · exact hmem a (Or.inr (Or.inr h))
                · refine List.IsChain.append c1 c3 ?_
                  intro x hx y hy
                  rw [hh3] at hy
                  cases hy
                  rw [← heq]
                  refine J1 x hx _ ?_
                  rw [List.head?_append, hh2]; rfl
                · rw [← hf]
                  simp only [List.getLast?_append, hz]
                  rfl
                · rw [← hf]
                  simp only [List.map_append, List.sum_append]
                  linarith
              obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ l, |c l| := ⟨_, rfl⟩
              have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun l _ => abs_nonneg _
              have hlow : ∀ g : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)), -((g.length : ℝ) * M) ≤ (g.map c).sum := by
                intro g
                induction g with
                | nil => simp
                | cons a g ih =>
                  have h1 : |c a| ≤ M := by
                    rw [hM]; exact Finset.single_le_sum (f := fun l => |c l|) (fun l _ => abs_nonneg _)
                      (Finset.mem_univ a)
                  have h2 := neg_abs_le (c a)
                  simp only [List.length_cons, List.map_cons, List.sum_cons]
                  push_cast
                  linarith
              let S : N → Set ℝ := fun v => {r | ∃ g : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)), g.length ≤ Fintype.card N ∧
                (∀ a ∈ g, valid a) ∧ g.IsChain (fun a b => dst a = src b) ∧
                (∀ x ∈ g.getLast?, dst x = v) ∧ r = (g.map c).sum}
              have hbdd : ∀ v, BddBelow (S v) := by
                intro v
                refine ⟨-((Fintype.card N : ℝ) * M), ?_⟩
                rintro r ⟨g, hgl, -, -, -, rfl⟩
                have := hlow g
                have : (g.length : ℝ) * M ≤ (Fintype.card N : ℝ) * M :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hgl) hM0
                linarith
              have hne : ∀ v, (S v).Nonempty := fun v => ⟨0, [], by simp, by simp, by simp, by simp, by simp⟩
              refine ⟨fun v => sInf (S v), fun l hl => ?_⟩
              have hn : 1 ≤ Fintype.card N := Fintype.card_pos_iff.2 ⟨src l⟩
              show sInf (S (dst l)) ≤ sInf (S (src l)) + c l
              rw [← sub_le_iff_le_add]
              apply le_csInf (hne _)
              rintro r ⟨g, hgl, hgv, hgc, hge, rfl⟩
              rw [sub_le_iff_le_add]
              have hfc : (g ++ [l]).IsChain (fun a b => dst a = src b) := by
                refine List.IsChain.append hgc (List.isChain_singleton l) ?_
                intro x hx y hy
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                subst hy
                exact hge x hx
              have hfv : ∀ a ∈ g ++ [l], valid a := by
                intro a ha
                rcases List.mem_append.1 ha with h | h
                · exact hgv a h
                · simp only [List.mem_singleton] at h; subst h; exact hl
              have hfcost : ((g ++ [l]).map c).sum = (g.map c).sum + c l := by simp
              have hflast : (g ++ [l]).getLast? = some l := List.getLast?_concat
              obtain ⟨g', hg'l, hg'v, hg'c, hg'last, hg'cost⟩ : ∃ g' : List (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)),
                  g'.length ≤ Fintype.card N ∧ (∀ a ∈ g', valid a) ∧
                  g'.IsChain (fun a b => dst a = src b) ∧ g'.getLast? = some l ∧
                  (g'.map c).sum ≤ (g.map c).sum + c l := by
                by_cases hlen : (g ++ [l]).length ≤ Fintype.card N
                · exact ⟨_, hlen, hfv, hfc, hflast, hfcost.le⟩
                · have hlen' : (g ++ [l]).length = Fintype.card N + 1 := by
                    simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
                  obtain ⟨g', h1, h2, h3, h4, h5⟩ := DEC _ hlen' hfv hfc
                  exact ⟨g', h1, h2, h3, h4.trans hflast, h5.trans hfcost.le⟩
              refine le_trans (csInf_le (hbdd _) ⟨g', hg'l, hg'v, hg'c, ?_, rfl⟩) hg'cost
              intro x hx
              rw [hg'last] at hx
              cases hx
              rfl
            -- minimal closed walks are simple and have no shortcuts
            have CYC : ∀ (src dst : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → N)
                (T : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → Prop) (k : ℕ)
                (e : Fin k → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)),
                (∀ i, T (e i)) → (∀ i, dst (e i) = src (e (finRotate k i))) →
                (∀ k' < k, 1 ≤ k' → ∀ e' : Fin k' → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm), (∀ i, T (e' i)) →
                  (∀ i, dst (e' i) = src (e' (finRotate k' i))) → False) →
                Function.Injective (fun i => src (e i)) ∧
                ∀ i j, i ≠ j → ∀ f, T f → src f = src (e j) → dst f = dst (e i) → False := by
              intro src dst T k e hT hc hmin
              have hrot : ∀ (n : ℕ) (i : Fin n), ((finRotate n i : Fin n) : ℕ) = (i.val + 1) % n := by
                intro n i
                rcases n with _ | n
                · exact i.elim0
                · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
              have G : ∀ k', 1 ≤ k' → k' < k → ∀ E' : ℕ → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm), (∀ t, T (E' t)) →
                  (∀ t, t + 1 < k' → dst (E' t) = src (E' (t + 1))) →
                  dst (E' (k' - 1)) = src (E' 0) → False := by
                intro k' hk1 hkk E' hT' hc' hcl
                refine hmin k' hkk hk1 (fun i => E' i.val) (fun i => hT' _) (fun i => ?_)
                show dst (E' i.val) = src (E' (finRotate k' i).val)
                rw [hrot]
                rcases Nat.lt_or_ge (i.val + 1) k' with h | h
                · rw [Nat.mod_eq_of_lt h]; exact hc' _ h
                · have hi : i.val = k' - 1 := by have := i.isLt; omega
                  have h2 : (i.val + 1) % k' = 0 := by
                    rw [show i.val + 1 = k' by omega, Nat.mod_self]
                  rw [h2, hi]; exact hcl
              have HE : ∀ (hk : 0 < k) (t : ℕ), dst (e ⟨t % k, Nat.mod_lt _ hk⟩) =
                  src (e ⟨(t + 1) % k, Nat.mod_lt _ hk⟩) := by
                intro hk t
                rw [hc]
                congr 2
                apply Fin.ext
                rw [hrot]
                exact Nat.mod_add_mod t k 1
              have HE0 : ∀ (hk : 0 < k) (i : Fin k), e ⟨i.val % k, Nat.mod_lt _ hk⟩ = e i := by
                intro hk i
                congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
              refine ⟨?_, ?_⟩
              · have key : ∀ a b : Fin k, a.val < b.val → src (e a) = src (e b) → False := by
                  intro a b hab hsab
                  have hk : 0 < k := by have := b.isLt; omega
                  refine G (b.val - a.val) (by omega) (by have := b.isLt; omega)
                    (fun t => e ⟨(a.val + t) % k, Nat.mod_lt _ hk⟩) (fun t => hT _) ?_ ?_
                  · intro t _
                    exact HE hk (a.val + t)
                  · show dst (e ⟨(a.val + (b.val - a.val - 1)) % k, Nat.mod_lt _ hk⟩) =
                      src (e ⟨(a.val + 0) % k, Nat.mod_lt _ hk⟩)
                    rw [HE hk, show a.val + (b.val - a.val - 1) + 1 = b.val by omega, HE0 hk b,
                      Nat.add_zero, HE0 hk a]
                    exact hsab.symm
                intro a b hab
                rcases lt_trichotomy a.val b.val with h | h | h
                · exact (key a b h hab).elim
                · exact Fin.ext h
                · exact (key b a h hab.symm).elim
              · intro i j hij f hTf hfs hfd
                have hk : 0 < k := by have := i.isLt; omega
                have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
                obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, m + 1 < k ∧ (i.val + m + 1) % k = j.val := by
                  rcases Nat.lt_or_ge i.val j.val with h | h
                  · refine ⟨j.val - i.val - 1, by have := j.isLt; omega, ?_⟩
                    rw [show i.val + (j.val - i.val - 1) + 1 = j.val by omega]
                    exact Nat.mod_eq_of_lt j.isLt
                  · refine ⟨j.val + k - i.val - 1, by have := i.isLt; omega, ?_⟩
                    rw [show i.val + (j.val + k - i.val - 1) + 1 = j.val + k by omega, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt j.isLt
                refine G (m + 1) (by omega) hm1
                  (fun t => if t = 0 then f else e ⟨(i.val + t) % k, Nat.mod_lt _ hk⟩) ?_ ?_ ?_
                · intro t
                  by_cases ht : t = 0
                  · simp only [ht, if_true]; exact hTf
                  · simp only [ht, if_false]; exact hT _
                · intro t ht
                  by_cases ht0 : t = 0
                  · subst ht0
                    simp only [if_true, show (0 + 1 = 0) = False by simp, if_false]
                    rw [hfd, ← HE0 hk i]
                    exact HE hk i.val
                  · simp only [ht0, if_false, show (t + 1 = 0) = False by simp]
                    rw [HE hk, Nat.add_assoc]
                · simp only [show m + 1 - 1 = m by omega, if_true]
                  by_cases hm0 : m = 0
                  · subst hm0
                    simp only [if_true]
                    rw [hfd, hfs, ← HE0 hk i, HE hk]
                    congr 2; apply Fin.ext; simpa using hm2
                  · simp only [hm0, if_false]
                    rw [HE hk, hfs]
                    congr 2; exact Fin.ext hm2
            -- multi-exchange lemma for M-concave functions
            have ML : ∀ (S : Finset N) (B : Finset (S → ℤ)) (ω : (S → ℤ) → ℝ), SatisfiesEXC B ω →
                ∀ (d : ℝ) (P : Finset (S × S)) (x : S → ℤ), x ∈ B →
                (∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.2) → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
                (∀ p ∈ P, x - chi p.1 + chi p.2 ∈ B ∧ ω x - ω (x - chi p.1 + chi p.2) ≤ d) →
                (∀ p ∈ P, ∀ q ∈ P, x - chi p.1 + chi q.2 ∈ B → d ≤ ω x - ω (x - chi p.1 + chi q.2)) →
                (∀ p ∈ P, ∀ q ∈ P, p ≠ q → x - chi p.1 + chi q.2 ∈ B →
                  d < ω x - ω (x - chi p.1 + chi q.2)) →
                x - ∑ p ∈ P, (chi p.1 - chi p.2) ∈ B ∧
                  ω x ≤ ω (x - ∑ p ∈ P, (chi p.1 - chi p.2)) + ∑ p ∈ P, (ω x - ω (x - chi p.1 + chi p.2)) := by
              intro S B ω hE d P
              have ev : ∀ (z : S → ℤ) (u v t : S), (z - chi u + chi v) t =
                  z t - (if t = u then 1 else 0) + (if t = v then 1 else 0) := by
                intro z u v t; simp [chi, Pi.single_apply]
              induction P using Finset.induction_on with
              | empty =>
                intro x hx _ _ _ _ _
                simp [hx]
              | insert a s ha ih =>
                intro x hx hd hdist h1 h2 h3
                have has : a ∈ insert a s := Finset.mem_insert_self a s
                have hms : ∀ p ∈ s, p ∈ insert a s := fun p hp => Finset.mem_insert_of_mem hp
                have hpa : ∀ p ∈ s, p ≠ a := fun p hp h => ha (h ▸ hp)
                obtain ⟨hx1, hca⟩ := h1 a has
                -- (i) diagonal exchanges survive at x1
                have hI : ∀ p ∈ s, x - chi a.1 + chi a.2 - chi p.1 + chi p.2 ∈ B ∧
                    ω (x - chi a.1 + chi a.2) - ω (x - chi a.1 + chi a.2 - chi p.1 + chi p.2) ≤
                      ω x - ω (x - chi p.1 + chi p.2) := by
                  intro p hp
                  have n1 : a.1 ≠ a.2 := hd a has a has
                  have n2 := hdist a has p (hms p hp) (hpa p hp).symm
                  have n3 : a.1 ≠ p.2 := hd a has p (hms p hp)
                  have n4 : p.1 ≠ a.2 := hd p (hms p hp) a has
                  have n5 : p.1 ≠ p.2 := hd p (hms p hp) p (hms p hp)
                  obtain ⟨hxp, -⟩ := h1 p (hms p hp)
                  have hpos : 0 < ((x - chi a.1 + chi a.2) - (x - chi p.1 + chi p.2)) a.2 := by
                    rw [Pi.sub_apply, ev, ev]
                    simp [Ne.symm n1, Ne.symm n4, n2.2]
                  obtain ⟨t, ht, hb1, hb2, hv⟩ := hE _ hx1 _ hxp a.2 hpos
                  have htc : t = a.1 ∨ t = p.2 := by
                    by_contra hc
                    push Not at hc
                    rw [Pi.sub_apply, ev, ev] at ht
                    simp only [hc.1, hc.2, if_false] at ht
                    split_ifs at ht <;> omega
                  rcases htc with rfl | rfl
                  · have e1 : x - chi a.1 + chi a.2 - chi a.2 + chi a.1 = x := by abel
                    have e2 : x - chi p.1 + chi p.2 + chi a.2 - chi a.1 =
                        x - chi a.1 + chi a.2 - chi p.1 + chi p.2 := by abel
                    rw [e1, e2] at hv
                    rw [e2] at hb2
                    exact ⟨hb2, by linarith⟩
                  · exfalso
                    have e1 : x - chi a.1 + chi a.2 - chi a.2 + chi p.2 = x - chi a.1 + chi p.2 := by abel
                    have e2 : x - chi p.1 + chi p.2 + chi a.2 - chi p.2 = x - chi p.1 + chi a.2 := by abel
                    rw [e1, e2] at hv
                    rw [e1] at hb1
                    rw [e2] at hb2
                    have s1 := h3 a has p (hms p hp) (hpa p hp).symm hb1
                    have s2 := h3 p (hms p hp) a has (hpa p hp) hb2
                    have s3 := (h1 p (hms p hp)).2
                    linarith
                -- (ii) off-diagonal bounds at x1
                have hII : ∀ p ∈ s, ∀ q ∈ s, x - chi a.1 + chi a.2 - chi p.1 + chi q.2 ∈ B →
                    d ≤ ω (x - chi a.1 + chi a.2) - ω (x - chi a.1 + chi a.2 - chi p.1 + chi q.2) ∧
                    (p ≠ q → d < ω (x - chi a.1 + chi a.2) -
                      ω (x - chi a.1 + chi a.2 - chi p.1 + chi q.2)) := by
                  intro p hp q hq hz
                  have n1 : a.1 ≠ a.2 := hd a has a has
                  have n2 := (hdist a has p (hms p hp) (hpa p hp).symm).1
                  have n3 : a.1 ≠ q.2 := hd a has q (hms q hq)
                  have n4 : p.1 ≠ a.2 := hd p (hms p hp) a has
                  have n6 := (hdist a has q (hms q hq) (hpa q hq).symm).2
                  have hpos : 0 < (x - (x - chi a.1 + chi a.2 - chi p.1 + chi q.2)) a.1 := by
                    have : x - (x - chi a.1 + chi a.2 - chi p.1 + chi q.2) =
                        (0 : S → ℤ) - chi a.2 + chi a.1 - chi q.2 + chi p.1 := by abel
                    rw [this]
                    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, chi, Pi.single_apply]
                    simp [n1, n2, n3]
                  obtain ⟨t, ht, hb1, hb2, hv⟩ := hE _ hx _ hz a.1 hpos
                  have htc : t = a.2 ∨ t = q.2 := by
                    by_contra hc
                    push Not at hc
                    have : x - (x - chi a.1 + chi a.2 - chi p.1 + chi q.2) =
                        (0 : S → ℤ) - chi a.2 + chi a.1 - chi q.2 + chi p.1 := by abel
                    rw [this] at ht
                    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, chi, Pi.single_apply,
                      hc.1, hc.2, if_false] at ht
                    split_ifs at ht <;> omega
                  rcases htc with rfl | rfl
                  · have e2 : x - chi a.1 + chi a.2 - chi p.1 + chi q.2 + chi a.1 - chi a.2 =
                        x - chi p.1 + chi q.2 := by abel
                    rw [e2] at hv hb2
                    have s1 := h2 p (hms p hp) q (hms q hq) hb2
                    refine ⟨by linarith, fun hpq => ?_⟩
                    have s2 := h3 p (hms p hp) q (hms q hq) hpq hb2
                    linarith
                  · have e2 : x - chi a.1 + chi a.2 - chi p.1 + chi q.2 + chi a.1 - chi q.2 =
                        x - chi p.1 + chi a.2 := by abel
                    rw [e2] at hv hb2
                    have s1 := h3 a has q (hms q hq) (hpa q hq).symm hb1
                    have s2 := h2 p (hms p hp) a has hb2
                    have : d < ω (x - chi a.1 + chi a.2) -
                        ω (x - chi a.1 + chi a.2 - chi p.1 + chi q.2) := by linarith
                    exact ⟨this.le, fun _ => this⟩
                obtain ⟨ihB, ihV⟩ := ih (x - chi a.1 + chi a.2) hx1
                  (fun p hp q hq => hd p (hms p hp) q (hms q hq))
                  (fun p hp q hq hpq => hdist p (hms p hp) q (hms q hq) hpq)
                  (fun p hp => ⟨(hI p hp).1, le_trans (hI p hp).2 (h1 p (hms p hp)).2⟩)
                  (fun p hp q hq hz => (hII p hp q hq hz).1)
                  (fun p hp q hq hpq hz => (hII p hp q hq hz).2 hpq)
                have esum : x - ∑ p ∈ insert a s, (chi p.1 - chi p.2) =
                    x - chi a.1 + chi a.2 - ∑ p ∈ s, (chi p.1 - chi p.2) := by
                  rw [Finset.sum_insert ha]; abel
                rw [esum, Finset.sum_insert ha]
                refine ⟨ihB, ?_⟩
                have hle : ∑ p ∈ s, (ω (x - chi a.1 + chi a.2) -
                      ω (x - chi a.1 + chi a.2 - chi p.1 + chi p.2)) ≤
                    ∑ p ∈ s, (ω x - ω (x - chi p.1 + chi p.2)) :=
                  Finset.sum_le_sum fun p hp => (hI p hp).2
                linarith
            -- two consecutive exchanges compose (transitivity)
            have TR : ∀ (S : Finset N) (B : Finset (S → ℤ)) (ω : (S → ℤ) → ℝ), SatisfiesEXC B ω →
                ∀ x ∈ B, ∀ u v t : S, u ≠ v → v ≠ t → x - chi u + chi v ∈ B → x - chi v + chi t ∈ B →
                (u = t → ω (x - chi u + chi v) + ω (x - chi v + chi t) ≤ ω x + ω x) ∧
                (u ≠ t → x - chi u + chi t ∈ B ∧
                  ω (x - chi u + chi v) + ω (x - chi v + chi t) ≤ ω x + ω (x - chi u + chi t)) := by
              intro S B ω hE x hx u v t huv hvt h1 h2
              have hpos : 0 < ((x - chi u + chi v) - (x - chi v + chi t)) v := by
                simp [chi, Ne.symm huv, hvt]
              obtain ⟨s, hs, hb1, hb2, hval⟩ := hE _ h1 _ h2 v hpos
              have hsut : s = u ∨ s = t := by
                by_contra hc
                push Not at hc
                by_cases hsv : s = v
                · subst hsv; omega
                · simp [chi, hc.1, hc.2, hsv] at hs
              constructor
              · intro hut
                subst hut
                have hsu : s = u := hsut.elim id id
                subst hsu
                have e1 : x - chi s + chi v - chi v + chi s = x := by abel
                have e2 : x - chi v + chi s + chi v - chi s = x := by abel
                rw [e1, e2] at hval
                exact hval
              · intro hut
                rcases hsut with hsu | hst
                · subst hsu
                  have e1 : x - chi s + chi v - chi v + chi s = x := by abel
                  have e2 : x - chi v + chi t + chi v - chi s = x - chi s + chi t := by abel
                  rw [e1, e2] at hval
                  rw [e2] at hb2
                  exact ⟨hb2, hval⟩
                · subst hst
                  have e1 : x - chi u + chi v - chi v + chi s = x - chi u + chi s := by abel
                  have e2 : x - chi v + chi s + chi v - chi s = x := by abel
                  rw [e1, e2] at hval
                  rw [e1] at hb1
                  exact ⟨hb1, by linarith⟩
            -- linear perturbation preserves EXC
            have PEXC : ∀ (S : Finset N) (B : Finset (S → ℤ)) (ω : (S → ℤ) → ℝ) (p : S → ℝ),
                SatisfiesEXC B ω → SatisfiesEXC B (fun z => ω z + pairing p (toReal z)) := by
              intro S B ω p hE x hx y hy u hu
              obtain ⟨v, hv, h1, h2, h3⟩ := hE x hx y hy u hu
              refine ⟨v, hv, h1, h2, ?_⟩
              have hpl : ∀ (a b : S → ℤ), pairing p (toReal (a + b)) =
                  pairing p (toReal a) + pairing p (toReal b) := by
                intro a b; simp [pairing, toReal, mul_add, Finset.sum_add_distrib]
              have he : (x - chi u + chi v) + (y + chi u - chi v) = x + y := by abel
              have := hpl (x - chi u + chi v) (y + chi u - chi v)
              rw [he, hpl] at this
              linarith
            have nec : IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm φ →
                ∃ q : N → ℝ, PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ q := by
              intro hopt
              obtain ⟨x, hxdef⟩ : ∃ x, x = entranceBd tail head Vp φ := ⟨_, rfl⟩
              obtain ⟨y, hydef⟩ : ∃ y, y = exitBd tail head Vm φ := ⟨_, rfl⟩
              have hxB : x ∈ Bp := hxdef ▸ hφ.1.2.2
              have hyB : y ∈ Bm := hydef ▸ hφ.2
              obtain ⟨src, hsrc⟩ : ∃ f : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → N,
                  f = Sum.elim tail (Sum.elim head (Sum.elim (fun pr => (pr.1 : N)) (fun pr => (pr.1 : N)))) :=
                ⟨_, rfl⟩
              obtain ⟨dst, hdst⟩ : ∃ f : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → N,
                  f = Sum.elim head (Sum.elim tail (Sum.elim (fun pr => (pr.2 : N)) (fun pr => (pr.2 : N)))) :=
                ⟨_, rfl⟩
              obtain ⟨valid, hvalid⟩ : ∃ f : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → Prop,
                  f = Sum.elim (fun a => φ a < up a) (Sum.elim (fun a => lo a < φ a)
                    (Sum.elim (fun pr => x - chi pr.1 + chi pr.2 ∈ Bp)
                      (fun pr => y - chi pr.1 + chi pr.2 ∈ Bm))) := ⟨_, rfl⟩
              obtain ⟨cost, hcost⟩ : ∃ f : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm) → ℝ,
                  f = Sum.elim (fun a => -w a) (Sum.elim (fun a => w a)
                    (Sum.elim (fun pr => ωp x - ωp (x - chi pr.1 + chi pr.2))
                      (fun pr => ωm y - ωm (y - chi pr.1 + chi pr.2)))) := ⟨_, rfl⟩
              -- a potential for the auxiliary graph is a certificate
              have STEP1 : ∀ q : N → ℝ, (∀ l, valid l → q (dst l) ≤ q (src l) + cost l) →
                  PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ q := by
                intro q hq
                subst hsrc hdst hvalid hcost
                have hpc : ∀ (S : Finset N) (p : S → ℝ) (z : S → ℤ) (u v : S),
                    pairing p (toReal (z - chi u + chi v)) = pairing p (toReal z) - p u + p v := by
                  intro S p z u v
                  simp [pairing, toReal, chi, Pi.single_apply, mul_sub, mul_add, Finset.sum_add_distrib,
                    Finset.sum_sub_distrib]
                refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
                · by_contra hne
                  have hlt : lo a < φ a := lt_of_le_of_ne (hφ.1.1 a).1 (Ne.symm hne)
                  have := hq (Sum.inr (Sum.inl a)) hlt
                  simp only [Sum.elim_inr, Sum.elim_inl] at this
                  unfold potentialWeight at h; linarith
                · by_contra hne
                  have hlt : φ a < up a := lt_of_le_of_ne (hφ.1.1 a).2 hne
                  have := hq (Sum.inl a) hlt
                  simp only [Sum.elim_inl] at this
                  unfold potentialWeight at h; linarith
                · rw [← hxdef]
                  apply LG Vp Bp ωp _ hωp x hxB
                  intro u v hm
                  have := hq (Sum.inr (Sum.inr (Sum.inl (u, v)))) hm
                  simp only [Sum.elim_inr, Sum.elim_inl] at this
                  rw [hpc]; linarith
                · rw [← hydef]
                  apply LG Vm Bm ωm _ hωm y hyB
                  intro u v hm
                  have := hq (Sum.inr (Sum.inr (Sum.inr (u, v)))) hm
                  simp only [Sum.elim_inr, Sum.elim_inl] at this
                  rw [hpc]; linarith
              by_contra hnot
              have hnopot : ¬ ∃ q : N → ℝ, ∀ l, valid l → q (dst l) ≤ q (src l) + cost l :=
                fun ⟨q, hq⟩ => hnot ⟨q, STEP1 q hq⟩
              -- a minimum-mean short closed walk; it is negative
              have MM : ∃ k, 1 ≤ k ∧ k ≤ Fintype.card N ∧ ∃ e : Fin k → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                  (∀ i, valid (e i)) ∧ (∀ i, dst (e i) = src (e (finRotate k i))) ∧ ∑ i, cost (e i) < 0 ∧
                  ∀ k', 1 ≤ k' → k' ≤ Fintype.card N → ∀ e' : Fin k' → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                    (∀ i, valid (e' i)) → (∀ i, dst (e' i) = src (e' (finRotate k' i))) →
                    (∑ i, cost (e i)) * k' ≤ (∑ i, cost (e' i)) * k := by
                classical
                obtain ⟨k1, hk1, hkn1, e1, hv1, hc1, hneg1⟩ : ∃ k, 1 ≤ k ∧ k ≤ Fintype.card N ∧
                    ∃ e : Fin k → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                    (∀ i, valid (e i)) ∧ (∀ i, dst (e i) = src (e (finRotate k i))) ∧
                    ∑ i, cost (e i) < 0 := by
                  by_contra hc
                  push Not at hc
                  exact hnopot (BF src dst valid cost hc)
                obtain ⟨Sw, hSw⟩ : ∃ Sw : Finset (Σ k : Fin (Fintype.card N + 1),
                    (Fin k.val → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm))),
                    Sw = Finset.univ.filter (fun s : Σ k : Fin (Fintype.card N + 1),
                      (Fin k.val → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) => 1 ≤ s.1.val ∧ (∀ i, valid (s.2 i)) ∧
                      (∀ i, dst (s.2 i) = src (s.2 (finRotate _ i)))) := ⟨_, rfl⟩
                have hmem1 : (⟨⟨k1, by omega⟩, e1⟩ : Σ k : Fin (Fintype.card N + 1),
                    (Fin k.val → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm))) ∈ Sw := by
                  rw [hSw, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk1, hv1, hc1⟩
                obtain ⟨s0, hs0, hmin0⟩ := Finset.exists_min_image Sw
                  (fun s => (∑ i, cost (s.2 i)) / (s.1.val : ℝ)) ⟨_, hmem1⟩
                rw [hSw, Finset.mem_filter] at hs0
                obtain ⟨-, hs01, hs0v, hs0c⟩ := hs0
                have hk0pos : (0 : ℝ) < (s0.1.val : ℝ) := by exact_mod_cast hs01
                refine ⟨s0.1.val, hs01, by have := s0.1.isLt; omega, s0.2, hs0v, hs0c, ?_, ?_⟩
                · have h1 := hmin0 _ hmem1
                  have hk1pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
                  have h2 : (∑ i, cost (e1 i)) / (k1 : ℝ) < 0 := div_neg_of_neg_of_pos hneg1 hk1pos
                  have h3 : (∑ i, cost (s0.2 i)) / (s0.1.val : ℝ) < 0 := lt_of_le_of_lt h1 h2
                  by_contra hc
                  push Not at hc
                  exact absurd h3 (not_lt.2 (div_nonneg hc hk0pos.le))
                · intro k' hk1' hkn' e' hv' hc'
                  have hmem' : (⟨⟨k', by omega⟩, e'⟩ : Σ k : Fin (Fintype.card N + 1),
                      (Fin k.val → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm))) ∈ Sw := by
                    rw [hSw, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk1', hv', hc'⟩
                  have h1 := hmin0 _ hmem'
                  have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk1'
                  simp only at h1
                  rwa [div_le_div_iff₀ hk0pos hk'pos] at h1
              obtain ⟨k, hk1, hkn, e, hev, hec, hneg, hmin⟩ := MM
              obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = -(∑ i, cost (e i)) / k := ⟨_, rfl⟩
              have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
              have hδ : 0 < δ := by rw [hδdef]; apply div_pos <;> linarith
              obtain ⟨p, hp⟩ := BF src dst valid (fun l => cost l + δ) (by
                intro k' hk1' hkn' e' hv' hc'
                have := hmin k' hk1' hkn' e' hv' hc'
                have hk'pos : (0 : ℝ) < k' := by exact_mod_cast hk1'
                rw [Finset.sum_add_distrib]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [hδdef]
                have h2 : -(∑ i, cost (e' i)) ≤ (k' : ℝ) * (-(∑ i, cost (e i)) / k) := by
                  rw [mul_div_assoc', le_div_iff₀ hkpos]; linarith
                linarith)
              -- telescoping on a closed walk
              have TEL : ∀ (k' : ℕ) (e' : Fin k' → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)),
                  (∀ i, dst (e' i) = src (e' (finRotate k' i))) →
                  ∑ i, p (dst (e' i)) = ∑ i, p (src (e' i)) := by
                intro k' e' hc'
                simp_rw [hc']
                exact Equiv.sum_comp (finRotate k') (fun i => p (src (e' i)))
              have tight : ∀ i, cost (e i) + δ + p (src (e i)) - p (dst (e i)) = 0 := by
                have hnn : ∀ i ∈ Finset.univ, 0 ≤ cost (e i) + δ + p (src (e i)) - p (dst (e i)) :=
                  fun i _ => by have := hp (e i) (hev i); linarith
                have hsum : ∑ i, (cost (e i) + δ + p (src (e i)) - p (dst (e i))) = 0 := by
                  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, TEL k e hec]
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  rw [hδdef]; field_simp; ring
                intro i
                exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
              -- minimal tight closed walk
              have hex : ∃ k0, 1 ≤ k0 ∧ ∃ e0 : Fin k0 → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                  (∀ i, valid (e0 i) ∧ cost (e0 i) + δ + p (src (e0 i)) - p (dst (e0 i)) = 0) ∧
                  (∀ i, dst (e0 i) = src (e0 (finRotate k0 i))) :=
                ⟨k, hk1, e, fun i => ⟨hev i, tight i⟩, hec⟩
              classical
              obtain ⟨hk0, e0, hT0, hc0⟩ := Nat.find_spec hex
              have hminw : ∀ k' < Nat.find hex, 1 ≤ k' → ∀ e' : Fin k' → A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm),
                  (∀ i, valid (e' i) ∧ cost (e' i) + δ + p (src (e' i)) - p (dst (e' i)) = 0) →
                  (∀ i, dst (e' i) = src (e' (finRotate k' i))) → False :=
                fun k' hk' h1 e' hT hc => Nat.find_min hex hk' ⟨h1, e', hT, hc⟩
              obtain ⟨hinj, hshort⟩ := CYC src dst
                (fun l => valid l ∧ cost l + δ + p (src l) - p (dst l) = 0) _ e0 hT0 hc0 hminw
              -- the final contradiction: the walk improves φ
              have FIN : False := by
                obtain ⟨Sc, hScdef⟩ : ∃ Sc : Finset (A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)),
                    Sc = Finset.univ.image e0 := ⟨_, rfl⟩
                obtain ⟨P, hPdef⟩ : ∃ P : Finset (Vp × Vp), P = Finset.univ.filter
                    (fun pr => (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ∈ Sc) :=
                  ⟨_, rfl⟩
                obtain ⟨Q, hQdef⟩ : ∃ Q : Finset (Vm × Vm), Q = Finset.univ.filter
                    (fun pr => (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ∈ Sc) :=
                  ⟨_, rfl⟩
                obtain ⟨F, hFdef⟩ : ∃ F : Finset A, F = Finset.univ.filter
                    (fun a => (Sum.inl a : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ∈ Sc) := ⟨_, rfl⟩
                obtain ⟨R, hRdef⟩ : ∃ R : Finset A, R = Finset.univ.filter
                    (fun a => (Sum.inr (Sum.inl a) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ∈ Sc) := ⟨_, rfl⟩
                obtain ⟨ψ, hψdef⟩ : ∃ ψ : A → ℤ, ψ = fun a => φ a + (if a ∈ F then 1 else 0) -
                    (if a ∈ R then 1 else 0) := ⟨_, rfl⟩
                -- the modified flow respects the box and conservation, with the expected boundaries
                have FLOW0 : (∀ a, lo a ≤ ψ a ∧ ψ a ≤ up a) ∧
                    (∀ v, v ∉ Vp → v ∉ Vm → boundary tail head ψ v = 0) ∧
                    entranceBd tail head Vp ψ = x - ∑ pr ∈ P, (chi pr.1 - chi pr.2) ∧
                    exitBd tail head Vm ψ = y - ∑ pr ∈ Q, (chi pr.1 - chi pr.2) := by
                  have he0inj : Function.Injective e0 := fun i j h => hinj (by simp only [h])
                  have hFR : ∀ a, a ∈ F → a ∈ R → False := by
                    intro a haF haR
                    rw [hFdef, Finset.mem_filter, hScdef, Finset.mem_image] at haF
                    rw [hRdef, Finset.mem_filter, hScdef, Finset.mem_image] at haR
                    obtain ⟨-, i, -, hi⟩ := haF
                    obtain ⟨-, j, -, hj⟩ := haR
                    have h1 := (hT0 i).2
                    have h2 := (hT0 j).2
                    rw [hi] at h1
                    rw [hj] at h2
                    rw [hsrc, hdst, hcost] at h1 h2
                    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
                    linarith
                  have hFv : ∀ a, a ∈ F → φ a < up a := by
                    intro a haF
                    rw [hFdef, Finset.mem_filter, hScdef, Finset.mem_image] at haF
                    obtain ⟨-, i, -, hi⟩ := haF
                    have h1 := (hT0 i).1
                    rw [hi, hvalid] at h1
                    exact h1
                  have hRv : ∀ a, a ∈ R → lo a < φ a := by
                    intro a haR
                    rw [hRdef, Finset.mem_filter, hScdef, Finset.mem_image] at haR
                    obtain ⟨-, i, -, hi⟩ := haR
                    have h1 := (hT0 i).1
                    rw [hi, hvalid] at h1
                    exact h1
                  have hbal : ∀ v : N, ∑ l ∈ Sc, ((if src l = v then (1:ℤ) else 0) -
                      (if dst l = v then 1 else 0)) = 0 := by
                    intro v
                    rw [hScdef, Finset.sum_image (fun i _ j _ h => he0inj h)]
                    rw [Finset.sum_sub_distrib, sub_eq_zero]
                    simp_rw [hc0]
                    exact (Equiv.sum_comp (finRotate _) (fun i => if src (e0 i) = v then (1:ℤ) else 0)).symm
                  have hsplit : ∀ v : N,
                      ∑ a ∈ F, ((if tail a = v then (1:ℤ) else 0) - (if head a = v then 1 else 0)) +
                      (∑ a ∈ R, ((if head a = v then (1:ℤ) else 0) - (if tail a = v then 1 else 0)) +
                      (∑ pr ∈ P, ((if (pr.1 : N) = v then (1:ℤ) else 0) - (if (pr.2 : N) = v then 1 else 0)) +
                      ∑ pr ∈ Q, ((if (pr.1 : N) = v then (1:ℤ) else 0) - (if (pr.2 : N) = v then 1 else 0))))
                        = 0 := by
                    intro v
                    have h := hbal v
                    rw [← Finset.univ_inter Sc, ← Finset.sum_ite_mem] at h
                    simp only [Fintype.sum_sum_type, hsrc, hdst, Sum.elim_inl, Sum.elim_inr] at h
                    rw [hFdef, hRdef, hPdef, hQdef]
                    simp only [Finset.sum_filter]
                    exact h
                  have hbd : ∀ v, boundary tail head ψ v = boundary tail head φ v +
                      ∑ a ∈ F, ((if tail a = v then (1:ℤ) else 0) - (if head a = v then 1 else 0)) +
                      ∑ a ∈ R, ((if head a = v then (1:ℤ) else 0) - (if tail a = v then 1 else 0)) := by
                    intro v
                    have hpt : ∀ a, ((if tail a = v then ψ a else 0) - (if head a = v then ψ a else 0)) =
                        ((if tail a = v then φ a else 0) - (if head a = v then φ a else 0)) +
                        (if a ∈ F then ((if tail a = v then (1:ℤ) else 0) - (if head a = v then 1 else 0))
                          else 0) +
                        (if a ∈ R then ((if head a = v then (1:ℤ) else 0) - (if tail a = v then 1 else 0))
                          else 0) := by
                      intro a; rw [hψdef]; dsimp only; split_ifs <;> ring
                    simp only [boundary, Finset.sum_filter]
                    rw [← Finset.univ_inter F, ← Finset.sum_ite_mem, ← Finset.univ_inter R,
                      ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
                      Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib,
                      Finset.sum_add_distrib]
                  have hext : ∀ v, boundary tail head ψ v = boundary tail head φ v +
                      ∑ pr ∈ P, ((if (pr.2 : N) = v then (1:ℤ) else 0) - (if (pr.1 : N) = v then 1 else 0)) +
                      ∑ pr ∈ Q, ((if (pr.2 : N) = v then (1:ℤ) else 0) - (if (pr.1 : N) = v then 1 else 0)) := by
                    intro v
                    rw [hbd v]
                    have := hsplit v
                    simp only [Finset.sum_sub_distrib] at this ⊢
                    linarith
                  have hP0 : ∀ v, v ∉ Vp → ∑ pr ∈ P, ((if (pr.2 : N) = v then (1:ℤ) else 0) -
                      (if (pr.1 : N) = v then 1 else 0)) = 0 := by
                    intro v hv
                    refine Finset.sum_eq_zero (fun pr _ => ?_)
                    have h1 : (pr.1 : N) ≠ v := fun h => hv (h ▸ pr.1.2)
                    have h2 : (pr.2 : N) ≠ v := fun h => hv (h ▸ pr.2.2)
                    simp [h1, h2]
                  have hQ0 : ∀ v, v ∉ Vm → ∑ pr ∈ Q, ((if (pr.2 : N) = v then (1:ℤ) else 0) -
                      (if (pr.1 : N) = v then 1 else 0)) = 0 := by
                    intro v hv
                    refine Finset.sum_eq_zero (fun pr _ => ?_)
                    have h1 : (pr.1 : N) ≠ v := fun h => hv (h ▸ pr.1.2)
                    have h2 : (pr.2 : N) ≠ v := fun h => hv (h ▸ pr.2.2)
                    simp [h1, h2]
                  have hchi : ∀ (S : Finset N) (u : S) (pr : S × S),
                      ((if (pr.2 : N) = u then (1:ℤ) else 0) - (if (pr.1 : N) = u then 1 else 0)) =
                        -((chi pr.1 - chi pr.2) u) := by
                    intro S u pr
                    simp only [chi, Pi.sub_apply, Pi.single_apply, Subtype.coe_inj]
                    by_cases h1 : u = pr.1 <;> by_cases h2 : u = pr.2 <;> simp [h1, h2, eq_comm]
                  refine ⟨fun a => ?_, fun v hvp hvm => ?_, ?_, ?_⟩
                  · have hb := hφ.1.1 a
                    rw [hψdef]
                    dsimp only
                    by_cases hF : a ∈ F <;> by_cases hR : a ∈ R
                    · exact (hFR a hF hR).elim
                    · have := hFv a hF
                      simp only [hF, hR, if_true, if_false]
                      omega
                    · have := hRv a hR
                      simp only [hF, hR, if_true, if_false]
                      omega
                    · simp only [hF, hR, if_false]
                      omega
                  · rw [hext v, hφ.1.2.1 v hvp hvm, hP0 v hvp, hQ0 v hvm]
                    ring
                  · funext u
                    have hu : (u : N) ∉ Vm := Finset.disjoint_left.1 hdisj u.2
                    show boundary tail head ψ u = _
                    rw [hext u, hQ0 u hu, hxdef]
                    simp only [entranceBd, Pi.sub_apply, Finset.sum_apply]
                    rw [Finset.sum_congr rfl (fun pr _ => hchi Vp u pr), Finset.sum_neg_distrib]
                    simp only [Pi.sub_apply]
                    ring
                  · funext u
                    have hu : (u : N) ∉ Vp := Finset.disjoint_right.1 hdisj u.2
                    show boundary tail head ψ u = _
                    rw [hext u, hP0 u hu, hydef]
                    simp only [exitBd, Pi.sub_apply, Finset.sum_apply]
                    rw [Finset.sum_congr rfl (fun pr _ => hchi Vm u pr), Finset.sum_neg_distrib]
                    simp only [Pi.sub_apply]
                    ring
                -- the boundary exchanges are realisable, with the predicted gain
                have MLP : x - ∑ pr ∈ P, (chi pr.1 - chi pr.2) ∈ Bp ∧
                    ωp x + pairing (fun v : Vp => p v) (toReal x) + δ * P.card ≤
                      ωp (x - ∑ pr ∈ P, (chi pr.1 - chi pr.2)) +
                        pairing (fun v : Vp => p v) (toReal (x - ∑ pr ∈ P, (chi pr.1 - chi pr.2))) := by
                  have hsl : ∀ pr : Vp × Vp, src (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) = pr.1 := by
                    intro pr; rw [hsrc]; rfl
                  have hdl : ∀ pr : Vp × Vp, dst (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) = pr.2 := by
                    intro pr; rw [hdst]; rfl
                  have hvl : ∀ pr : Vp × Vp, valid (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ↔
                      x - chi pr.1 + chi pr.2 ∈ Bp := by
                    intro pr; rw [hvalid]; rfl
                  have hcl : ∀ pr : Vp × Vp, cost (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) =
                      ωp x - ωp (x - chi pr.1 + chi pr.2) := by
                    intro pr; rw [hcost]; rfl
                  have hmem : ∀ pr ∈ P, ∃ i, e0 i = (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) := by
                    intro pr h
                    rw [hPdef, Finset.mem_filter, hScdef, Finset.mem_image] at h
                    obtain ⟨-, i, -, hi⟩ := h
                    exact ⟨i, hi⟩
                  have hpc : ∀ (z : Vp → ℤ) (u v : Vp),
                      pairing (fun v : Vp => p v) (toReal (z - chi u + chi v)) =
                        pairing (fun v : Vp => p v) (toReal z) - p u + p v := by
                    intro z u v
                    simp [pairing, toReal, chi, Pi.single_apply, mul_sub, mul_add, Finset.sum_add_distrib,
                      Finset.sum_sub_distrib]
                  obtain ⟨ωh, hωh⟩ : ∃ f : (Vp → ℤ) → ℝ,
                      f = fun z => ωp z + pairing (fun v : Vp => p v) (toReal z) := ⟨_, rfl⟩
                  have hc : ∀ pr : Vp × Vp, ωh x - ωh (x - chi pr.1 + chi pr.2) =
                      cost (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) + p pr.1 - p pr.2 := by
                    intro pr; rw [hωh, hcl]; dsimp only; rw [hpc]; ring
                  have hE : SatisfiesEXC Bp ωh := by rw [hωh]; exact PEXC Vp Bp ωp (fun v => p v) hωp
                  -- facts about labels on the walk
                  have htight : ∀ pr ∈ P, x - chi pr.1 + chi pr.2 ∈ Bp ∧
                      cost (Sum.inr (Sum.inr (Sum.inl pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) + δ + p pr.1 - p pr.2 = 0 := by
                    intro pr hpr
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    have h1 := hT0 i
                    rw [hi, hsl, hdl, hvl] at h1
                    exact h1
                  have hlow : ∀ pr : Vp × Vp, x - chi pr.1 + chi pr.2 ∈ Bp →
                      -δ ≤ ωh x - ωh (x - chi pr.1 + chi pr.2) := by
                    intro pr hpr
                    have h1 := hp _ ((hvl pr).2 hpr)
                    simp only [hsl, hdl] at h1
                    rw [hc]; linarith
                  have hloop : ∀ pr ∈ P, pr.1 ≠ pr.2 := by
                    intro pr hpr heq
                    have h1 := (htight pr hpr).2
                    rw [hcl, heq, sub_add_cancel] at h1
                    linarith
                  have ha : ∀ pr ∈ P, ∀ qr ∈ P, pr.1 ≠ qr.2 := by
                    intro pr hpr qr hqr heq
                    have hq1 := hloop qr hqr
                    have hp1 := hloop pr hpr
                    obtain ⟨hqB, hqt⟩ := htight qr hqr
                    obtain ⟨hpB, hpt⟩ := htight pr hpr
                    rw [hcl] at hqt hpt
                    rw [heq] at hpB hpt hp1
                    have hTR := TR Vp Bp ωp hωp x hxB qr.1 qr.2 pr.2 hq1 hp1 hqB hpB
                    by_cases hut : qr.1 = pr.2
                    · have := hTR.1 hut
                      have e1 : ωp (x - chi qr.1 + chi qr.2) = ωp (x - chi pr.2 + chi qr.2) := by rw [hut]
                      rw [hut] at hqt
                      linarith
                    · obtain ⟨hB3, h3⟩ := hTR.2 hut
                      have h4 := hlow (qr.1, pr.2) hB3
                      rw [hc, hcl] at h4
                      dsimp only at h4
                      linarith
                  have hb : ∀ pr ∈ P, ∀ qr ∈ P, pr ≠ qr → pr.1 ≠ qr.1 ∧ pr.2 ≠ qr.2 := by
                    intro pr hpr qr hqr hne
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    obtain ⟨j, hj⟩ := hmem qr hqr
                    have hij : i ≠ j := by
                      rintro rfl
                      rw [hi] at hj
                      exact hne (by simpa using hj)
                    refine ⟨fun h => hij (hinj ?_), fun h => hij ?_⟩
                    · show src (e0 i) = src (e0 j)
                      rw [hi, hj, hsl, hsl, h]
                    · have h2 : src (e0 (finRotate _ i)) = src (e0 (finRotate _ j)) := by
                        rw [← hc0, ← hc0, hi, hj, hdl, hdl, h]
                      exact (finRotate _).injective (hinj h2)
                  have hdiag : ∀ pr ∈ P, x - chi pr.1 + chi pr.2 ∈ Bp ∧
                      ωh x - ωh (x - chi pr.1 + chi pr.2) = -δ := by
                    intro pr hpr
                    obtain ⟨hB1, h1⟩ := htight pr hpr
                    refine ⟨hB1, ?_⟩
                    rw [hc]; linarith
                  have he : ∀ pr ∈ P, ∀ qr ∈ P, pr ≠ qr → x - chi pr.1 + chi qr.2 ∈ Bp →
                      -δ < ωh x - ωh (x - chi pr.1 + chi qr.2) := by
                    intro pr hpr qr hqr hne hB
                    have hl := hlow (pr.1, qr.2) hB
                    dsimp only at hl
                    rcases lt_or_eq_of_le hl with hlt | heq
                    · exact hlt
                    exfalso
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    obtain ⟨j, hj⟩ := hmem qr hqr
                    have hij : j ≠ i := by
                      rintro rfl
                      rw [hi] at hj
                      exact hne (by simpa using hj)
                    have hv := (hvl (pr.1, qr.2)).2 hB
                    have hc2 := hc (pr.1, qr.2)
                    dsimp only at hc2
                    refine hshort j i hij _ ⟨hv, ?_⟩ ?_ ?_
                    · simp only [hsl, hdl]; linarith
                    · rw [hi, hsl, hsl]
                    · rw [hj, hdl, hdl]
                  obtain ⟨hmemB, hval⟩ := ML Vp Bp ωh hE (-δ) P x hxB ha hb
                    (fun pr hpr => ⟨(hdiag pr hpr).1, (hdiag pr hpr).2.le⟩)
                    (fun pr _ qr _ hB => hlow (pr.1, qr.2) hB) he
                  refine ⟨hmemB, ?_⟩
                  have hsum : ∑ pr ∈ P, (ωh x - ωh (x - chi pr.1 + chi pr.2)) = ∑ pr ∈ P, (-δ) :=
                    Finset.sum_congr rfl (fun pr hpr => (hdiag pr hpr).2)
                  rw [hsum, Finset.sum_const, nsmul_eq_mul, hωh] at hval
                  dsimp only at hval
                  linarith
                have MLQ : y - ∑ pr ∈ Q, (chi pr.1 - chi pr.2) ∈ Bm ∧
                    ωm y + pairing (fun v : Vm => p v) (toReal y) + δ * Q.card ≤
                      ωm (y - ∑ pr ∈ Q, (chi pr.1 - chi pr.2)) +
                        pairing (fun v : Vm => p v) (toReal (y - ∑ pr ∈ Q, (chi pr.1 - chi pr.2))) := by
                  have hsl : ∀ pr : Vm × Vm, src (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) = pr.1 := by
                    intro pr; rw [hsrc]; rfl
                  have hdl : ∀ pr : Vm × Vm, dst (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) = pr.2 := by
                    intro pr; rw [hdst]; rfl
                  have hvl : ∀ pr : Vm × Vm, valid (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) ↔
                      y - chi pr.1 + chi pr.2 ∈ Bm := by
                    intro pr; rw [hvalid]; rfl
                  have hcl : ∀ pr : Vm × Vm, cost (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) =
                      ωm y - ωm (y - chi pr.1 + chi pr.2) := by
                    intro pr; rw [hcost]; rfl
                  have hmem : ∀ pr ∈ Q, ∃ i, e0 i = (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) := by
                    intro pr h
                    rw [hQdef, Finset.mem_filter, hScdef, Finset.mem_image] at h
                    obtain ⟨-, i, -, hi⟩ := h
                    exact ⟨i, hi⟩
                  have hpc : ∀ (z : Vm → ℤ) (u v : Vm),
                      pairing (fun v : Vm => p v) (toReal (z - chi u + chi v)) =
                        pairing (fun v : Vm => p v) (toReal z) - p u + p v := by
                    intro z u v
                    simp [pairing, toReal, chi, Pi.single_apply, mul_sub, mul_add, Finset.sum_add_distrib,
                      Finset.sum_sub_distrib]
                  obtain ⟨ωh, hωh⟩ : ∃ f : (Vm → ℤ) → ℝ,
                      f = fun z => ωm z + pairing (fun v : Vm => p v) (toReal z) := ⟨_, rfl⟩
                  have hc : ∀ pr : Vm × Vm, ωh y - ωh (y - chi pr.1 + chi pr.2) =
                      cost (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) + p pr.1 - p pr.2 := by
                    intro pr; rw [hωh, hcl]; dsimp only; rw [hpc]; ring
                  have hE : SatisfiesEXC Bm ωh := by rw [hωh]; exact PEXC Vm Bm ωm (fun v => p v) hωm
                  -- facts about labels on the walk
                  have htight : ∀ pr ∈ Q, y - chi pr.1 + chi pr.2 ∈ Bm ∧
                      cost (Sum.inr (Sum.inr (Sum.inr pr)) : A ⊕ A ⊕ (Vp × Vp) ⊕ (Vm × Vm)) + δ + p pr.1 - p pr.2 = 0 := by
                    intro pr hpr
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    have h1 := hT0 i
                    rw [hi, hsl, hdl, hvl] at h1
                    exact h1
                  have hlow : ∀ pr : Vm × Vm, y - chi pr.1 + chi pr.2 ∈ Bm →
                      -δ ≤ ωh y - ωh (y - chi pr.1 + chi pr.2) := by
                    intro pr hpr
                    have h1 := hp _ ((hvl pr).2 hpr)
                    simp only [hsl, hdl] at h1
                    rw [hc]; linarith
                  have hloop : ∀ pr ∈ Q, pr.1 ≠ pr.2 := by
                    intro pr hpr heq
                    have h1 := (htight pr hpr).2
                    rw [hcl, heq, sub_add_cancel] at h1
                    linarith
                  have ha : ∀ pr ∈ Q, ∀ qr ∈ Q, pr.1 ≠ qr.2 := by
                    intro pr hpr qr hqr heq
                    have hq1 := hloop qr hqr
                    have hp1 := hloop pr hpr
                    obtain ⟨hqB, hqt⟩ := htight qr hqr
                    obtain ⟨hpB, hpt⟩ := htight pr hpr
                    rw [hcl] at hqt hpt
                    rw [heq] at hpB hpt hp1
                    have hTR := TR Vm Bm ωm hωm y hyB qr.1 qr.2 pr.2 hq1 hp1 hqB hpB
                    by_cases hut : qr.1 = pr.2
                    · have := hTR.1 hut
                      have e1 : ωm (y - chi qr.1 + chi qr.2) = ωm (y - chi pr.2 + chi qr.2) := by rw [hut]
                      rw [hut] at hqt
                      linarith
                    · obtain ⟨hB3, h3⟩ := hTR.2 hut
                      have h4 := hlow (qr.1, pr.2) hB3
                      rw [hc, hcl] at h4
                      dsimp only at h4
                      linarith
                  have hb : ∀ pr ∈ Q, ∀ qr ∈ Q, pr ≠ qr → pr.1 ≠ qr.1 ∧ pr.2 ≠ qr.2 := by
                    intro pr hpr qr hqr hne
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    obtain ⟨j, hj⟩ := hmem qr hqr
                    have hij : i ≠ j := by
                      rintro rfl
                      rw [hi] at hj
                      exact hne (by simpa using hj)
                    refine ⟨fun h => hij (hinj ?_), fun h => hij ?_⟩
                    · show src (e0 i) = src (e0 j)
                      rw [hi, hj, hsl, hsl, h]
                    · have h2 : src (e0 (finRotate _ i)) = src (e0 (finRotate _ j)) := by
                        rw [← hc0, ← hc0, hi, hj, hdl, hdl, h]
                      exact (finRotate _).injective (hinj h2)
                  have hdiag : ∀ pr ∈ Q, y - chi pr.1 + chi pr.2 ∈ Bm ∧
                      ωh y - ωh (y - chi pr.1 + chi pr.2) = -δ := by
                    intro pr hpr
                    obtain ⟨hB1, h1⟩ := htight pr hpr
                    refine ⟨hB1, ?_⟩
                    rw [hc]; linarith
                  have he : ∀ pr ∈ Q, ∀ qr ∈ Q, pr ≠ qr → y - chi pr.1 + chi qr.2 ∈ Bm →
                      -δ < ωh y - ωh (y - chi pr.1 + chi qr.2) := by
                    intro pr hpr qr hqr hne hB
                    have hl := hlow (pr.1, qr.2) hB
                    dsimp only at hl
                    rcases lt_or_eq_of_le hl with hlt | heq
                    · exact hlt
                    exfalso
                    obtain ⟨i, hi⟩ := hmem pr hpr
                    obtain ⟨j, hj⟩ := hmem qr hqr
                    have hij : j ≠ i := by
                      rintro rfl
                      rw [hi] at hj
                      exact hne (by simpa using hj)
                    have hv := (hvl (pr.1, qr.2)).2 hB
                    have hc2 := hc (pr.1, qr.2)
                    dsimp only at hc2
                    refine hshort j i hij _ ⟨hv, ?_⟩ ?_ ?_
                    · simp only [hsl, hdl]; linarith
                    · rw [hi, hsl, hsl]
                    · rw [hj, hdl, hdl]
                  obtain ⟨hmemB, hval⟩ := ML Vm Bm ωh hE (-δ) Q y hyB ha hb
                    (fun pr hpr => ⟨(hdiag pr hpr).1, (hdiag pr hpr).2.le⟩)
                    (fun pr _ qr _ hB => hlow (pr.1, qr.2) hB) he
                  refine ⟨hmemB, ?_⟩
                  have hsum : ∑ pr ∈ Q, (ωh y - ωh (y - chi pr.1 + chi pr.2)) = ∑ pr ∈ Q, (-δ) :=
                    Finset.sum_congr rfl (fun pr hpr => (hdiag pr hpr).2)
                  rw [hsum, Finset.sum_const, nsmul_eq_mul, hωh] at hval
                  dsimp only at hval
                  linarith
                -- arc part of the gain
                have ARC : ∑ a, potentialWeight tail head w p a * (ψ a : ℝ) =
                    ∑ a, potentialWeight tail head w p a * (φ a : ℝ) + δ * (F.card + R.card) := by
                  have hF : ∀ a ∈ F, potentialWeight tail head w p a = δ := by
                    intro a ha
                    rw [hFdef, Finset.mem_filter, hScdef, Finset.mem_image] at ha
                    obtain ⟨i, -, hi⟩ := ha.2
                    have := (hT0 i).2
                    rw [hi, hcost, hsrc, hdst] at this
                    simp only [Sum.elim_inl] at this
                    simp only [potentialWeight]; linarith
                  have hR : ∀ a ∈ R, potentialWeight tail head w p a = -δ := by
                    intro a ha
                    rw [hRdef, Finset.mem_filter, hScdef, Finset.mem_image] at ha
                    obtain ⟨i, -, hi⟩ := ha.2
                    have := (hT0 i).2
                    rw [hi, hcost, hsrc, hdst] at this
                    simp only [Sum.elim_inl, Sum.elim_inr] at this
                    simp only [potentialWeight]; linarith
                  have e1 : ∀ a, potentialWeight tail head w p a * (ψ a : ℝ) =
                      potentialWeight tail head w p a * (φ a : ℝ) +
                      ((if a ∈ F then potentialWeight tail head w p a else 0) -
                       (if a ∈ R then potentialWeight tail head w p a else 0)) := by
                    intro a
                    rw [hψdef]
                    by_cases h1 : a ∈ F <;> by_cases h2 : a ∈ R <;> simp only [h1, h2, if_true, if_false] <;>
                      push_cast <;> ring
                  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [← Finset.sum_filter, ← Finset.sum_filter]
                  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
                  rw [Finset.sum_congr rfl hF, Finset.sum_congr rfl hR]
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  ring
                have CARD : 1 ≤ F.card + R.card + P.card + Q.card := by
                  have hl : e0 ⟨0, hk0⟩ ∈ Sc := by rw [hScdef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                  rcases h : e0 ⟨0, hk0⟩ with a | a | pr | pr
                  · have : a ∈ F := by rw [hFdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h ▸ hl⟩
                    have := Finset.card_pos.2 ⟨a, this⟩; omega
                  · have : a ∈ R := by rw [hRdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h ▸ hl⟩
                    have := Finset.card_pos.2 ⟨a, this⟩; omega
                  · have : pr ∈ P := by rw [hPdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h ▸ hl⟩
                    have := Finset.card_pos.2 ⟨pr, this⟩; omega
                  · have : pr ∈ Q := by rw [hQdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h ▸ hl⟩
                    have := Finset.card_pos.2 ⟨pr, this⟩; omega
                have hψP : IsProblemFlow tail head Vp Vm lo up Bp Bm ψ :=
                  ⟨⟨FLOW0.1, FLOW0.2.1, FLOW0.2.2.1 ▸ MLP.1⟩, FLOW0.2.2.2 ▸ MLQ.1⟩
                have hle := hopt ψ hψP
                rw [key p ψ FLOW0.2.1, key p φ hφ.1.2.1, ARC, FLOW0.2.2.1, FLOW0.2.2.2, ← hxdef, ← hydef] at hle
                have hc : (1 : ℝ) ≤ F.card + R.card + P.card + Q.card := by exact_mod_cast CARD
                nlinarith [MLP.2, MLQ.2]
              exact FIN
            have necInt : (∀ x ∈ Bp, ∃ k : ℤ, ωp x = k) → (∀ x ∈ Bm, ∃ k : ℤ, ωm x = k) →
                (∀ a, ∃ k : ℤ, w a = k) →
                IsOptimalFlow tail head Vp Vm lo up w Bp Bm ωp ωm φ →
                ∃ q : N → ℤ,
                  PotentialCertificate tail head Vp Vm lo up w Bp Bm ωp ωm φ (fun v => (q v : ℝ)) := by
              intro hip him hiw hopt
              obtain ⟨q, hq⟩ := nec hopt
              have hpc : ∀ (S : Finset N) (p : S → ℝ) (x : S → ℤ) (u v : S),
                  pairing p (toReal (x - chi u + chi v)) = pairing p (toReal x) - p u + p v := by
                intro S p x u v
                simp [pairing, toReal, chi, Pi.single_apply, mul_sub, mul_add, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib]
              have roundB : ∀ (S : Finset N) (B : Finset (S → ℤ)) (ω : (S → ℤ) → ℝ) (p : S → ℝ),
                  SatisfiesEXC B ω → (∀ x ∈ B, ∃ k : ℤ, ω x = k) → ∀ x ∈ B,
                  (∀ y ∈ B, ω y + pairing p (toReal y) ≤ ω x + pairing p (toReal x)) →
                  ∀ y ∈ B, ω y + pairing (fun v => ((⌊p v⌋ : ℤ) : ℝ)) (toReal y) ≤
                    ω x + pairing (fun v => ((⌊p v⌋ : ℤ) : ℝ)) (toReal x) := by
                intro S B ω p hE hint x hx hmax
                apply LG S B ω _ hE x hx
                intro u v hm
                have h1 := hmax _ hm
                rw [hpc] at h1 ⊢
                obtain ⟨k1, hk1⟩ := hint x hx
                obtain ⟨k2, hk2⟩ := hint _ hm
                rw [hk1, hk2] at h1 ⊢
                have h2 : p v ≤ p u + ((k1 - k2 : ℤ) : ℝ) := by push_cast; linarith
                have h3 : ⌊p v⌋ ≤ ⌊p u⌋ + (k1 - k2) := by
                  have := Int.floor_mono h2
                  rwa [Int.floor_add_intCast] at this
                have h4 : ((⌊p v⌋ : ℤ) : ℝ) ≤ ((⌊p u⌋ : ℤ) : ℝ) + (k1 : ℝ) - (k2 : ℝ) := by
                  have : ((⌊p v⌋ : ℤ) : ℝ) ≤ ((⌊p u⌋ + (k1 - k2) : ℤ) : ℝ) := by exact_mod_cast h3
                  push_cast at this; linarith
                linarith
              refine ⟨fun v => ⌊q v⌋, fun a => ⟨fun h => ?_, fun h => ?_⟩,
                roundB Vp Bp ωp (fun v => q v) hωp hip _ hφ.1.2.2 hq.2.1,
                roundB Vm Bm ωm (fun v => q v) hωm him _ hφ.2 hq.2.2⟩
              · obtain ⟨k, hk⟩ := hiw a
                by_contra hne
                have hlt : lo a < φ a := lt_of_le_of_ne (hφ.1.1 a).1 (Ne.symm hne)
                have hpw : 0 ≤ potentialWeight tail head w q a := by
                  by_contra h'
                  exact hne ((hq.1 a).1 (not_le.mp h'))
                simp only [potentialWeight, hk] at hpw h
                have e1 : q (tail a) ≤ q (head a) + ((k : ℤ) : ℝ) := by linarith
                have e2 := Int.floor_mono e1
                rw [Int.floor_add_intCast] at e2
                have e3 : ((⌊q (tail a)⌋ : ℤ) : ℝ) ≤ ((⌊q (head a)⌋ + k : ℤ) : ℝ) := by exact_mod_cast e2
                push_cast at e3
                linarith
              · obtain ⟨k, hk⟩ := hiw a
                by_contra hne
                have hlt : φ a < up a := lt_of_le_of_ne (hφ.1.1 a).2 hne
                have hpw : potentialWeight tail head w q a ≤ 0 := by
                  by_contra h'
                  exact hne ((hq.1 a).2 (not_le.mp h'))
                simp only [potentialWeight, hk] at hpw h
                have e1 : q (head a) + ((k : ℤ) : ℝ) ≤ q (tail a) := by linarith
                have e2 := Int.floor_mono e1
                rw [Int.floor_add_intCast] at e2
                have e3 : ((⌊q (head a)⌋ + k : ℤ) : ℝ) ≤ ((⌊q (tail a)⌋ : ℤ) : ℝ) := by exact_mod_cast e2
                push_cast at e3
                linarith
            refine ⟨⟨nec, fun ⟨q, hq⟩ => suff q φ hφ hq⟩, necInt, ?_⟩
            intro q hq ψ hψ
            refine ⟨fun hopt => ?_, fun hc => suff q ψ hψ hc⟩
            have hφopt := suff q φ hφ hq
            have heq : problemValue tail head Vp Vm w ωp ωm ψ = problemValue tail head Vp Vm w ωp ωm φ :=
              le_antisymm (hφopt ψ hψ) (hopt φ hφ)
            rw [key q ψ hψ.1.2.1, key q φ hφ.1.2.1] at heq
            have hai := arcIneq q φ ψ hq.1 hψ.1.1
            have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hai a
            have hp := hq.2.1 _ hψ.1.2.2
            have hm := hq.2.2 _ hψ.2
            have hsumeq : ∑ a, potentialWeight tail head w q a * (ψ a : ℝ) =
                ∑ a, potentialWeight tail head w q a * (φ a : ℝ) := by linarith
            have hpeq : ωp (entranceBd tail head Vp ψ) +
                    pairing (fun v : Vp => q v) (toReal (entranceBd tail head Vp ψ)) =
                ωp (entranceBd tail head Vp φ) +
                    pairing (fun v : Vp => q v) (toReal (entranceBd tail head Vp φ)) := by linarith
            have hmeq : ωm (exitBd tail head Vm ψ) +
                    pairing (fun v : Vm => q v) (toReal (exitBd tail head Vm ψ)) =
                ωm (exitBd tail head Vm φ) +
                    pairing (fun v : Vm => q v) (toReal (exitBd tail head Vm φ)) := by linarith
            have hpt : ∀ a, potentialWeight tail head w q a * (ψ a : ℝ) =
                potentialWeight tail head w q a * (φ a : ℝ) :=
              fun a => (Finset.sum_eq_sum_iff_of_le fun a _ => hai a).1 hsumeq a (Finset.mem_univ a)
            refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
            · have := hpt a
              rw [(hq.1 a).1 h] at this
              exact_mod_cast mul_left_cancel₀ h.ne this
            · have := hpt a
              rw [(hq.1 a).2 h] at this
              exact_mod_cast mul_left_cancel₀ h.ne' this
            · rw [hpeq]; exact hq.2.1 x hx
            · rw [hmeq]; exact hq.2.2 x hx
