-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.matching_valuation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:59.781179+00:00
-- url     : https://prove2.me/submissions/01787aa4-8e0d-4699-a2fd-c44fdfc39615

import Mathlib
import Definitions.hex_a7.hex_fc.Def_SteinitzExchange_Duality_Supplement_ValuatedMatroid
import Definitions.hex_52.hex_fa.Def_SteinitzExchange_Duality_Supplement_MatchingInduction

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 306, Theorem 7.3. Let `G = (V⁺, V⁻, A)` be a bipartite graph, `w : A → ℝ`,
and `M⁺ = (V⁺, ℬ⁺)` a matroid with valuation `ω⁺ : ℬ⁺ → ℝ`. Let
`ℬ̃ = {∂⁻M | M matching, ∂⁺M ∈ ℬ⁺}`, assumed nonempty, and
`ω̃(X) = max{w(M) + ω⁺(∂⁺M) | M matching, ∂⁺M ∈ ℬ⁺, ∂⁻M = X}` (7.7). Then `ω̃` is a valuation
of `(V⁻, ℬ̃)`. -/
theorem solution {P Q A : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype A]
    (src : A → P) (dst : A → Q) (w : A → ℝ) (ℬp : Finset (Finset P)) (ωp : Finset P → ℝ)
    (hM : IsValuatedMatroid ℬp ωp) (hne : (matchingBase src dst ℬp).Nonempty) :
    IsValuatedMatroid (matchingBase src dst ℬp) (matchingValue src dst w ℬp ωp) := by
      set_option maxHeartbeats 0 in
        classical
        have NET : ∀ {N : Type (max u_1 u_2)} {A : Type u_3} [Fintype N] [DecidableEq N] [Fintype A] (chi : N → N → ℤ),
            (∀ u v : N, (chi u : N → ℤ) v = if v = u then 1 else 0) → ∀ (tail head : A → N)
            (lo up : A → ℤ) (w : A → ℝ), (∀ a, lo a ≤ up a) → ∀ (R0 : (N → ℤ) → ℝ → Prop),
            (∃ f : (N → ℤ) → ℝ, (∀ z r, R0 z r → r ≤ f z ∧ R0 z (f z)) ∧
              ∀ x ∈ {z | ∃ r, R0 z r}, ∀ y ∈ {z | ∃ r, R0 z r}, ∀ u : N, y u < x u →
              ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ {z | ∃ r, R0 z r} ∧
                y + chi u - chi v ∈ {z | ∃ r, R0 z r} ∧
                f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v)) →
            ∃ f : (N → ℤ) → ℝ, (∀ z r, (∃ φ : A → ℤ, (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (r - ∑ a ∈ Finset.univ, φ a * w a)) → r ≤ f z ∧
                (∃ φ : A → ℤ, (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (f z - ∑ a ∈ Finset.univ, φ a * w a))) ∧
              ∀ x ∈ {z | ∃ r, ∃ φ : A → ℤ, (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (r - ∑ a ∈ Finset.univ, φ a * w a)},
              ∀ y ∈ {z | ∃ r, ∃ φ : A → ℤ, (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (r - ∑ a ∈ Finset.univ, φ a * w a)}, ∀ u : N, y u < x u →
              ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ {z | ∃ r, ∃ φ : A → ℤ,
                (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (r - ∑ a ∈ Finset.univ, φ a * w a)} ∧
                y + chi u - chi v ∈ {z | ∃ r, ∃ φ : A → ℤ,
                (∀ a ∈ Finset.univ, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tail a) - chi (head a)))
                  (r - ∑ a ∈ Finset.univ, φ a * w a)} ∧
                f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) := by
          intro N A _ _ _ chi hchi tail head lo up w hloup R0 hR0
          classical
          obtain ⟨E, hE⟩ : ∃ E : Set (N → ℤ) → ((N → ℤ) → ℝ) → Prop, ∀ S f, E S f ↔
              ∀ x ∈ S, ∀ y ∈ S, ∀ u : N, y u < x u →
                ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ S ∧ y + chi u - chi v ∈ S ∧
                  f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) :=
            ⟨fun S f => _, fun _ _ => Iff.rfl⟩
          have chi_app : ∀ u v : N, (chi u : N → ℤ) v = if v = u then 1 else 0 := by
            exact hchi
          have core : ∀ (S : Set (N → ℤ)) (f : (N → ℤ) → ℝ), E S f → ∀ (a b : N), a ≠ b → ∀ (c : ℝ)
              (X Y : N → ℤ), X ∈ S → Y ∈ S → ∀ u : N, 0 < X u - Y u + (chi a u - chi b u) →
              ∃ v : N, X v - Y v + (chi a v - chi b v) < 0 ∧
                ∃ x2 ∈ S, ∃ y2 ∈ S, ∃ i j : ℤ, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧
                  x2 = X - chi u + chi v + i • (chi a - chi b) ∧
                  y2 = Y + chi u - chi v - j • (chi a - chi b) ∧
                  f X + f Y ≤ f x2 + f y2 + ((i : ℝ) - j) * c := by
            intro S f hEf a b hab c X Y hX hY u hu
            rw [hE] at hEf
            have hba : b ≠ a := hab.symm
            have haa : (chi a : N → ℤ) a = 1 := by simp [chi_app]
            have hbb : (chi b : N → ℤ) b = 1 := by simp [chi_app]
            have hab0 : (chi a : N → ℤ) b = 0 := by simp [chi_app, hba]
            have hba0 : (chi b : N → ℤ) a = 0 := by simp [chi_app, hab]
            have huu : (chi u : N → ℤ) u = 1 := by simp [chi_app]
            by_cases h1 : Y u < X u
            · obtain ⟨v, hv, hx1, hy1, hf1⟩ := hEf X hX Y hY u h1
              by_cases hDv : X v - Y v + (chi a v - chi b v) < 0
              · exact ⟨v, hDv, _, hx1, _, hy1, 0, 0, by simp, by simp, by simp, by simp, by simpa using hf1⟩
              have hva : v = a := by
                by_contra hne
                have : (chi a : N → ℤ) v = 0 := by simp [chi_app, hne]
                have h2 : 0 ≤ (chi b : N → ℤ) v := by rw [chi_app]; split_ifs <;> simp
                omega
              subst hva
              rw [haa, hba0] at hDv
              have hua : u ≠ v := by rintro rfl; omega
              by_cases hDb : X b - Y b + (chi v b - chi b b) < 0
              · refine ⟨b, hDb, _, hx1, _, hy1, 1, 1, by simp, by simp, ?_, ?_, by simpa using hf1⟩
                · module
                · module
              rw [hab0, hbb] at hDb
              by_cases hub : u = b
              · subst hub
                rw [hab0, hbb] at hu
                have hx1v : X v - chi u v + chi v v = X v + 1 := by rw [hba0, haa]; ring
                obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 v (by
                  simp only [Pi.add_apply, Pi.sub_apply]; rw [hba0, haa]; omega)
                simp only [Pi.add_apply, Pi.sub_apply] at ht
                have htv : t ≠ v := by rintro rfl; rw [hba0, haa] at ht; omega
                have hcv : (chi v : N → ℤ) t = 0 := by simp [chi_app, htv]
                have htu : t ≠ u := by rintro rfl; rw [hab0, hbb] at ht; omega
                have hcu : (chi u : N → ℤ) t = 0 := by simp [chi_app, htu]
                rw [hcv, hcu] at ht
                refine ⟨t, by rw [hcv, hcu]; omega, _, hx2, _, hy2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · simp only [Int.cast_zero, sub_self, zero_mul, add_zero]; linarith
              have huv0 : (chi u : N → ℤ) v = 0 := by simp [chi_app, hua.symm]
              have hub0 : (chi u : N → ℤ) b = 0 := by simp [chi_app, Ne.symm hub]
              have hvu0 : (chi v : N → ℤ) u = 0 := by simp [chi_app, hua]
              have hbu0 : (chi b : N → ℤ) u = 0 := by simp [chi_app, hub]
              obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 b (by
                  simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
              simp only [Pi.add_apply, Pi.sub_apply] at ht
              have htv : t ≠ v := by rintro rfl; rw [huv0, haa] at ht; omega
              have htb : t ≠ b := by rintro rfl; rw [hub0, hab0] at ht; omega
              have hcv : (chi v : N → ℤ) t = 0 := by simp [chi_app, htv]
              have hcb : (chi b : N → ℤ) t = 0 := by simp [chi_app, htb]
              by_cases htu : t = u
              swap
              · have hcu : (chi u : N → ℤ) t = 0 := by simp [chi_app, htu]
                rw [hcv, hcu] at ht
                refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
                · module
                · module
                · simp only [sub_self, zero_mul, add_zero]; linarith
              subst htu
              rw [hcv, huu] at ht
              have hXc : X + (chi v - chi b) ∈ S := by
                convert hx2 using 1; module
              have key : ∀ s : N, s ≠ t → s ≠ v → s ≠ b → X - chi b + chi s ∈ S →
                  (X - chi t + chi s + (chi v - chi b) ∈ S ∧
                    f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                      f X + f (X - chi t + chi s + (chi v - chi b))) ∨
                  (X - chi t + chi s ∈ S ∧
                    f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                      f (X + (chi v - chi b)) + f (X - chi t + chi s)) := by
                intro s hst hsv hsb hs
                have e1 : (chi s : N → ℤ) s = 1 := by simp [chi_app]
                have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
                have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
                have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
                obtain ⟨r, hr, hr1, hr2, hr3⟩ := hEf _ hs _ hx1 s (by
                  simp only [Pi.add_apply, Pi.sub_apply]; rw [e1, e2, e3, e4]; omega)
                simp only [Pi.add_apply, Pi.sub_apply] at hr
                by_cases hrb : r = b
                · subst hrb
                  left
                  have q1 : X - chi r + chi s - chi s + chi r = X := by module
                  have q2 : X - chi t + chi v + chi s - chi r = X - chi t + chi s + (chi v - chi r) := by
                    module
                  rw [q1, q2] at hr3
                  rw [q2] at hr2
                  exact ⟨hr2, hr3⟩
                have hrv : r = v := by
                  by_contra hne
                  have g1 : (chi b : N → ℤ) r = 0 := by simp [chi_app, hrb]
                  have g2 : (chi v : N → ℤ) r = 0 := by simp [chi_app, hne]
                  have g3 : 0 ≤ (chi s : N → ℤ) r := by rw [chi_app]; split_ifs <;> simp
                  have g4 : 0 ≤ (chi t : N → ℤ) r := by rw [chi_app]; split_ifs <;> simp
                  omega
                subst hrv
                right
                have q1 : X - chi b + chi s - chi s + chi r = X + (chi r - chi b) := by module
                have q2 : X - chi t + chi r + chi s - chi r = X - chi t + chi s := by
                  module
                rw [q1, q2] at hr3
                rw [q2] at hr2
                exact ⟨hr2, hr3⟩
              by_cases hp : f (X + (chi v - chi b)) + c ≤ f X
              · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf X hX _ hy1 b (by
                  simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
                simp only [Pi.add_apply, Pi.sub_apply] at hs
                have hst : s ≠ t := by rintro rfl; rw [huu, hvu0] at hs; omega
                have hsv : s ≠ v := by rintro rfl; rw [huv0, haa] at hs; omega
                have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0] at hs; omega
                have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
                have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
                have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
                rw [e3, e4] at hs
                refine ⟨s, by rw [e4, e2]; omega, ?_⟩
                rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
                · refine ⟨_, k1, _, hs2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
                  · module
                  · module
                  · simp only [sub_self, zero_mul, add_zero]; linarith
                · refine ⟨_, k1, _, hs2, 0, 1, by simp, by simp, ?_, ?_, ?_⟩
                  · module
                  · module
                  · push_cast; linarith
              · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf _ hXc _ hy1 v (by
                  simp only [Pi.add_apply, Pi.sub_apply]; rw [huv0, haa, hba0]; omega)
                simp only [Pi.add_apply, Pi.sub_apply] at hs
                have hst : s ≠ t := by rintro rfl; rw [huu, hvu0, hbu0] at hs; omega
                have hsv : s ≠ v := by rintro rfl; rw [huv0, haa, hba0] at hs; omega
                have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0, hbb] at hs; omega
                have e2 : (chi b : N → ℤ) s = 0 := by simp [chi_app, hsb]
                have e3 : (chi t : N → ℤ) s = 0 := by simp [chi_app, hst]
                have e4 : (chi v : N → ℤ) s = 0 := by simp [chi_app, hsv]
                rw [e2, e3, e4] at hs
                have q : X + (chi v - chi b) - chi v + chi s = X - chi b + chi s := by module
                rw [q] at hs1 hs3
                refine ⟨s, by rw [e4, e2]; omega, ?_⟩
                rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
                · refine ⟨_, k1, _, hs2, 1, 0, by simp, by simp, ?_, ?_, ?_⟩
                  · module
                  · module
                  · push_cast; linarith
                · refine ⟨_, k1, _, hs2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
                  · module
                  · module
                  · push_cast; linarith
            · have hua : u = a := by
                by_contra hne
                have : (chi a : N → ℤ) u = 0 := by simp [chi_app, hne]
                have h2 : 0 ≤ (chi b : N → ℤ) u := by rw [chi_app]; split_ifs <;> simp
                omega
              subst hua
              rw [haa, hba0] at hu
              by_cases hDb : X b - Y b + (chi u b - chi b b) < 0
              · refine ⟨b, hDb, _, hX, _, hY, 1, 1, by simp, by simp, ?_, ?_, by simp⟩
                · module
                · module
              rw [hab0, hbb] at hDb
              obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hX _ hY b (by omega)
              have htv : t ≠ u := by rintro rfl; omega
              have htb : t ≠ b := by rintro rfl; omega
              have hcv : (chi u : N → ℤ) t = 0 := by simp [chi_app, htv]
              have hcb : (chi b : N → ℤ) t = 0 := by simp [chi_app, htb]
              refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · simp only [sub_self, zero_mul, add_zero]; linarith
          obtain ⟨M, hM⟩ : ∃ M : ((N → ℤ) → ℝ → Prop) → Prop, ∀ R, M R ↔
              ∃ f : (N → ℤ) → ℝ, (∀ z r, R z r → r ≤ f z ∧ R z (f z)) ∧ E {z | ∃ r, R z r} f :=
            ⟨fun R => _, fun _ => Iff.rfl⟩
          have unit : ∀ R, M R → ∀ (a b : N) (c : ℝ),
              M (fun z r => R z r ∨ R (z + (chi a - chi b)) (r - c)) := by
            intro R hMR a b c
            rw [hM] at hMR ⊢
            obtain ⟨f, hf, hEf⟩ := hMR
            set S : Set (N → ℤ) := {z | ∃ r, R z r} with hS
            set d : N → ℤ := chi a - chi b with hd
            have hSf : ∀ z, z ∈ S → R z (f z) := fun z ⟨r, hr⟩ => (hf z r hr).2
            obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : (N → ℤ) → ℝ, (∀ z ∈ S, f z ≤ g z) ∧
                (∀ z, z + d ∈ S → f (z + d) + c ≤ g z) ∧
                (∀ z, (z ∈ S ∨ z + d ∈ S) → (z ∈ S ∧ g z = f z) ∨ (z + d ∈ S ∧ g z = f (z + d) + c)) := by
              refine ⟨fun z => if z ∈ S then if z + d ∈ S then max (f z) (f (z + d) + c) else f z
                else f (z + d) + c, ?_, ?_, ?_⟩
              · intro z hz
                simp only [hz, if_true]
                split_ifs
                · exact le_max_left _ _
                · exact le_rfl
              · intro z hz
                simp only [hz, if_true]
                split_ifs
                · exact le_max_right _ _
                · exact le_rfl
              · intro z hz
                by_cases h1 : z ∈ S
                · by_cases h2 : z + d ∈ S
                  · simp only [h1, h2, if_true, true_and]
                    rcases max_choice (f z) (f (z + d) + c) with h | h
                    · left; exact h
                    · right; exact h
                  · left; simp [h1, h2]
                · have h2 : z + d ∈ S := by tauto
                  right; simp [h1, h2]
            have hS' : {z | ∃ r, R z r ∨ R (z + d) (r - c)} = {z | z ∈ S ∨ z + d ∈ S} := by
              ext z
              constructor
              · rintro ⟨r, h | h⟩
                · exact Or.inl ⟨r, h⟩
                · exact Or.inr ⟨_, h⟩
              · rintro (⟨r, h⟩ | ⟨r, h⟩)
                · exact ⟨r, Or.inl h⟩
                · exact ⟨r + c, Or.inr (by simpa using h)⟩
            refine ⟨g, ?_, ?_⟩
            · have hatt : ∀ z, (z ∈ S ∨ z + d ∈ S) → R z (g z) ∨ R (z + d) (g z - c) := by
                intro z hz
                rcases hg3 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; rw [h2]; exact hSf z h1
                · right; rw [h2]; simpa using hSf _ h1
              rintro z r (h | h)
              · have hz : z ∈ S := ⟨r, h⟩
                exact ⟨(hf z r h).1.trans (hg1 z hz), hatt z (Or.inl hz)⟩
              · have hz : z + d ∈ S := ⟨_, h⟩
                have h1 := (hf _ _ h).1
                have h2 := hg2 z hz
                exact ⟨by linarith, hatt z (Or.inr hz)⟩
            · rw [hS']
              have hgz : ∀ z z2, z2 ∈ S → ∀ i : ℤ, (i = 0 ∨ i = 1) → z2 = z + i • d →
                  (z ∈ {z | z ∈ S ∨ z + d ∈ S}) ∧ f z2 + i * c ≤ g z := by
                rintro z z2 hz2 i (rfl | rfl) rfl
                · simp only [zero_smul, add_zero] at hz2 ⊢
                  exact ⟨Or.inl hz2, by simpa using hg1 z hz2⟩
                · simp only [one_smul] at hz2 ⊢
                  exact ⟨Or.inr hz2, by simpa using hg2 z hz2⟩
              by_cases hab : a = b
              · have hd0 : d = 0 := by rw [hd, hab, sub_self]
                have hgf : ∀ z ∈ S, g z = f z + max 0 c := by
                  intro z hz
                  have h1 := hg1 z hz
                  have h2 := hg2 z (by simpa [hd0] using hz)
                  have h3 := hg3 z (Or.inl hz)
                  rw [hd0, add_zero] at h2 h3
                  rcases le_total 0 c with hc | hc
                  · rw [max_eq_right hc]
                    rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                  · rw [max_eq_left hc]
                    rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                have hSS : {z | z ∈ S ∨ z + d ∈ S} = S := by
                  ext z; simp [hd0]
                rw [hSS]
                rw [hE] at hEf ⊢
                intro x hx y hy u hu
                obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx y hy u hu
                refine ⟨v, hv, h1, h2, ?_⟩
                rw [hgf _ hx, hgf _ hy, hgf _ h1, hgf _ h2]
                linarith
              have hc1 := core S f hEf a b hab c
              have hc2 := core S f hEf b a (Ne.symm hab) (-c)
              rw [hE] at hEf ⊢
              intro x hx y hy u hu
              have hdv : ∀ v, d v = chi a v - chi b v := fun v => by rw [hd]; rfl
              rcases hg3 x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hg3 y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
              · obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx1 y hy1 u hu
                obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 0 (by simp) (by simp)
                obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 0 (by simp) (by simp)
                refine ⟨v, hv, p1, q1, ?_⟩
                push_cast at p2 q2
                linarith
              · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc1 x (y + d) hx1 hy1 u (by
                  rw [Pi.add_apply, hdv]; linarith)
                rw [Pi.add_apply, hdv] at hv
                obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 i hi eX
                obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 (1 - j) (by omega) (by
                  rw [eY, ← hd]; module)
                refine ⟨v, by linarith, p1, q1, ?_⟩
                push_cast at p2 q2
                rw [hx2, hy2]
                linarith
              · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc2 (x + d) y hx1 hy1 u (by
                  rw [Pi.add_apply, hdv]; linarith)
                rw [Pi.add_apply, hdv] at hv
                obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 (1 - i) (by omega) (by
                  rw [eX, hd]; module)
                obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 j hj (by
                  rw [eY, hd]; module)
                refine ⟨v, by linarith, p1, q1, ?_⟩
                push_cast at p2 q2
                rw [hx2, hy2]
                linarith
              · obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx1 _ hy1 u (by simpa using hu)
                obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 1 (by simp) (by module)
                obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 1 (by simp) (by module)
                refine ⟨v, by simpa using hv, p1, q1, ?_⟩
                push_cast at p2 q2
                rw [hx2, hy2]
                linarith
          have transl : ∀ R, M R → ∀ (e : N → ℤ) (c : ℝ), M (fun z r => R (z + e) (r - c)) := by
            intro R hMR e c
            rw [hM] at hMR ⊢
            obtain ⟨f, hf, hEf⟩ := hMR
            refine ⟨fun z => f (z + e) + c, ?_, ?_⟩
            · intro z r h
              obtain ⟨h1, h2⟩ := hf _ _ h
              exact ⟨by linarith, by simpa using h2⟩
            · rw [hE] at hEf ⊢
              have hmem : ∀ z, (z ∈ {z | ∃ r, R (z + e) (r - c)}) ↔ z + e ∈ {z | ∃ r, R z r} := by
                intro z
                constructor
                · rintro ⟨r, h⟩; exact ⟨_, h⟩
                · rintro ⟨r, h⟩; exact ⟨r + c, by simpa using h⟩
              intro x hx y hy u hu
              rw [hmem] at hx hy
              obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx _ hy u (by simpa using hu)
              have q1 : x + e - chi u + chi v = x - chi u + chi v + e := by module
              have q2 : y + e + chi u - chi v = y + chi u - chi v + e := by module
              rw [q1, q2] at h3
              rw [q1] at h1
              rw [q2] at h2
              refine ⟨v, by simpa using hv, (hmem _).2 h1, (hmem _).2 h2, ?_⟩
              show _ ≤ (_ : ℝ)
              linarith
          have arc : ∀ R, M R → ∀ (a b : N) (c : ℝ) (l k : ℤ), l ≤ k →
              M (fun z r => ∃ t : ℤ, l ≤ t ∧ t ≤ k ∧ R (z + t • (chi a - chi b)) (r - t * c)) := by
            intro R hMR a b c l k hlk
            induction k, hlk using Int.leInduction with
            | base =>
              convert transl R hMR (l • (chi a - chi b)) (l * c) using 3
              rename_i z r
              constructor
              · rintro ⟨t, h1, h2, h3⟩
                obtain rfl : t = l := by omega
                exact h3
              · intro h
                exact ⟨l, le_rfl, le_rfl, h⟩
            | succ k hk ih =>
              convert unit _ ih a b c using 3
              rename_i z r
              constructor
              · rintro ⟨t, h1, h2, h3⟩
                by_cases ht : t ≤ k
                · exact Or.inl ⟨t, h1, ht, h3⟩
                · refine Or.inr ⟨k, hk, le_rfl, ?_⟩
                  obtain rfl : t = k + 1 := by omega
                  convert h3 using 1
                  · module
                  · push_cast; ring
              · rintro (⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩)
                · exact ⟨t, h1, by omega, h3⟩
                · refine ⟨t + 1, by omega, by omega, ?_⟩
                  convert h3 using 1
                  · module
                  · push_cast; ring
          have arcs : ∀ R, M R → ∀ s : Finset A, M (fun z r => ∃ φ : A → ℤ,
              (∀ a ∈ s, lo a ≤ φ a ∧ φ a ≤ up a) ∧
              R (z + ∑ a ∈ s, φ a • (chi (tail a) - chi (head a))) (r - ∑ a ∈ s, φ a * w a)) := by
            intro R hMR s
            induction s using Finset.induction_on with
            | empty => simpa using hMR
            | insert a s has ih =>
              convert arc _ ih (tail a) (head a) (w a) (lo a) (up a) (hloup a) using 3
              rename_i z r
              constructor
              · rintro ⟨φ, h1, h2⟩
                refine ⟨φ a, (h1 a (by simp)).1, (h1 a (by simp)).2, φ,
                  fun b hb => h1 b (by simp [hb]), ?_⟩
                rw [Finset.sum_insert has, Finset.sum_insert has] at h2
                convert h2 using 1
                · rw [add_assoc]
                · ring
              · rintro ⟨t, h1, h2, φ, h3, h4⟩
                refine ⟨Function.update φ a t, ?_, ?_⟩
                · intro b hb
                  by_cases hba : b = a
                  · subst hba; simp [h1, h2]
                  · rw [Function.update_of_ne hba]
                    exact h3 b (by simpa [hba] using hb)
                · rw [Finset.sum_insert has, Finset.sum_insert has, Function.update_self]
                  have e1 : ∀ b ∈ s, Function.update φ a t b = φ b := by
                    intro b hb
                    apply Function.update_of_ne
                    rintro rfl; exact has hb
                  rw [Finset.sum_congr rfl (fun b hb => by rw [e1 b hb]),
                    Finset.sum_congr (g := fun b => (φ b : ℝ) * w b) rfl (fun b hb => by rw [e1 b hb])]
                  convert h4 using 1
                  · rw [add_assoc]
                  · ring
          have hfin := arcs R0 ((hM R0).2 (by
            obtain ⟨f, hf1, hf2⟩ := hR0
            exact ⟨f, hf1, (hE _ _).2 hf2⟩)) Finset.univ
          rw [hM] at hfin
          obtain ⟨f, hf1, hf2⟩ := hfin
          exact ⟨f, hf1, (hE _ _).1 hf2⟩
        let N := P ⊕ Q
        let chi : N → N → ℤ := fun u v => if v = u then 1 else 0
        let xp : Finset P → N → ℤ := fun B n => Sum.elim (fun p => if p ∈ B then 1 else 0) (fun _ => 0) n
        let xq : Finset Q → N → ℤ := fun B n => Sum.elim (fun _ => 0) (fun q => if q ∈ B then 1 else 0) n
        let dec : (N → ℤ) → Finset P := fun z => Finset.univ.filter (fun p => z (.inl p) = 1)
        have dec_xp : ∀ B, dec (xp B) = B := by
          intro B; ext p; simp [dec, xp]
        have xp_inj : Function.Injective xp := by
          intro B C h
          simpa only [dec_xp] using congrArg dec h
        let R0 : (N → ℤ) → ℝ → Prop := fun z r => ∃ B ∈ ℬp, z = xp B ∧ r = ωp B
        have hR0 : ∃ f : (N → ℤ) → ℝ, (∀ z r, R0 z r → r ≤ f z ∧ R0 z (f z)) ∧
            ∀ x ∈ {z | ∃ r, R0 z r}, ∀ y ∈ {z | ∃ r, R0 z r}, ∀ u : N, y u < x u →
            ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ {z | ∃ r, R0 z r} ∧
              y + chi u - chi v ∈ {z | ∃ r, R0 z r} ∧
              f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) := by
          refine ⟨fun z => ωp (dec z), ?_, ?_⟩
          · rintro z r ⟨B, hB, rfl, rfl⟩
            simp only [dec_xp]
            exact ⟨le_rfl, B, hB, rfl, rfl⟩
          · rintro x ⟨r, B, hB, rfl, rfl⟩ y ⟨s, C, hC, rfl, rfl⟩ u hu
            rcases u with p | q
            · have hp : p ∈ B \ C := by
                by_cases hb : p ∈ B <;> by_cases hc : p ∈ C <;> simp [xp, hb, hc] at hu ⊢
              obtain ⟨v, hv, hB', hC', hw⟩ := hM.2 B hB C hC p hp
              have hpB := (Finset.mem_sdiff.1 hp).1
              have hpC := (Finset.mem_sdiff.1 hp).2
              have hvC := (Finset.mem_sdiff.1 hv).1
              have hvB := (Finset.mem_sdiff.1 hv).2
              have hpv : p ≠ v := by rintro rfl; exact hvB hpB
              have ep : xp B - chi (.inl p) + chi (.inl v) = xp (insert v (B.erase p)) := by
                funext n
                rcases n with t | t
                · by_cases htp : t = p
                  · subst t; simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, hpB, hpv]
                  · by_cases htv : t = v
                    · subst t; simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, hvB, hpv.symm]
                    · simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, htp, htv]
                · simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi]
              have ec : xp C + chi (.inl p) - chi (.inl v) = xp ((insert p C).erase v) := by
                funext n
                rcases n with t | t
                · by_cases htp : t = p
                  · subst t; simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, hpC, hpv]
                  · by_cases htv : t = v
                    · subst t; simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, hvC, hpv.symm]
                    · simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi, htp, htv]
                · simp [N, Sum.inl.injEq, Sum.inr.injEq, xp, chi]
              refine ⟨.inl v, ?_, ?_, ?_, ?_⟩
              · simp [xp, hvC, hvB]
              · exact ⟨ωp _, _, hB', ep, rfl⟩
              · exact ⟨ωp _, _, hC', ec, rfl⟩
              · simpa only [ep, ec, dec_xp] using hw
            · simp [xp] at hu
        obtain ⟨f, hf, hex⟩ := NET (N := N) (A := A) chi (fun _ _ => rfl)
          (fun a => .inl (src a)) (fun a => .inr (dst a)) (fun _ => 0) (fun _ => 1) w
          (fun _ => by omega) R0 hR0
        let flow : (A → ℤ) → N → ℤ := fun φ => ∑ a : A, φ a • (chi (.inl (src a)) - chi (.inr (dst a)))
        let phi : Finset A → A → ℤ := fun M a => if a ∈ M then 1 else 0
        have flow_p : ∀ φ p, flow φ (.inl p) = ∑ a : A, if src a = p then φ a else 0 := by
          intro φ p
          simp [N, Sum.inl.injEq, Sum.inr.injEq, flow, chi, Finset.sum_apply, eq_comm]
        have flow_q : ∀ φ q, flow φ (.inr q) = -(∑ a : A, if dst a = q then φ a else 0) := by
          intro φ q
          simp [N, Sum.inl.injEq, Sum.inr.injEq, flow, chi, Finset.sum_apply, eq_comm, Finset.sum_neg_distrib]
        have isum : ∀ (g : A → N) (M : Finset A),
            Set.InjOn g (M : Set A) → ∀ t, (∑ a : A, if g a = t then phi M a else 0) =
            if t ∈ M.image g then 1 else 0 := by
          intro g M hi t
          by_cases ht : t ∈ M.image g
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
            rw [if_pos ht]
            rw [Finset.sum_eq_single a]
            · simp [phi, ha]
            · intro b _ hba
              by_cases hb : b ∈ M
              · have hne : g b ≠ g a := fun h => hba (hi hb ha h)
                simp [hne]
              · simp [phi, hb]
            · simp
          · rw [if_neg ht]
            apply Finset.sum_eq_zero
            intro a _
            by_cases ha : a ∈ M
            · have hne : g a ≠ t := fun h => ht (h ▸ Finset.mem_image_of_mem g ha)
              simp [hne]
            · simp [phi, ha]
        have flow_M : ∀ M, IsMatching src dst M → flow (phi M) = xp (plusBd src M) - xq (minusBd dst M) := by
          intro M hm
          funext n
          rcases n with p | q
          · rw [flow_p]
            have hh := isum (fun a => .inl (src a)) M
              (fun a ha b hb h => hm.1 ha hb (Sum.inl.inj h)) (.inl p)
            simpa [N, Sum.inl.injEq, xp, xq, plusBd, Finset.mem_image] using hh
          · rw [flow_q]
            have hh := isum (fun a => .inr (dst a)) M
              (fun a ha b hb h => hm.2 ha hb (Sum.inr.inj h)) (.inr q)
            simpa [N, Sum.inr.injEq, xp, xq, minusBd, Finset.mem_image] using congrArg Neg.neg hh
        have weight_M : ∀ M, (∑ a : A, (phi M a : ℝ) * w a) = matchingWeight w M := by
          intro M
          simp [phi, matchingWeight]
        let R : (N → ℤ) → ℝ → Prop := fun z r => ∃ φ : A → ℤ,
          (∀ a : A, 0 ≤ φ a ∧ φ a ≤ 1) ∧ R0 (z + flow φ) (r - ∑ a : A, (φ a : ℝ) * w a)
        have hf' : ∀ z r, R z r → r ≤ f z ∧ R z (f z) := by
          intro z r hr
          simpa only [R, flow, Finset.mem_univ, forall_true_left] using
            hf z r (by simpa only [R, flow, Finset.mem_univ, forall_true_left] using hr)
        have hex' : ∀ x ∈ {z | ∃ r, R z r}, ∀ y ∈ {z | ∃ r, R z r}, ∀ u : N, y u < x u →
            ∃ v : N, x v < y v ∧ x - chi u + chi v ∈ {z | ∃ r, R z r} ∧
              y + chi u - chi v ∈ {z | ∃ r, R z r} ∧
              f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) := by
          simpa [R, flow] using hex
        set adm := admissibleMatchings src dst ℬp with hadm
        have memAdm : ∀ M, M ∈ adm ↔ IsMatching src dst M ∧ plusBd src M ∈ ℬp := by
          intro M
          simp [hadm, admissibleMatchings]
        let val : Finset A → ℝ := fun M => matchingWeight w M + ωp (plusBd src M)
        have convertR : ∀ X r, R (xq X) r ↔ ∃ M ∈ adm, minusBd dst M = X ∧ r = val M := by
          intro X r
          constructor
          · rintro ⟨φ, hφ, B, hB, he, hw⟩
            let M : Finset A := Finset.univ.filter (fun a => φ a = 1)
            have hφM : φ = phi M := by
              funext a
              have := hφ a
              simp only [phi, M, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> omega
            have boundp : ∀ p, (∑ a : A, if src a = p then φ a else 0) ≤ 1 := by
              intro p
              have he' := congrFun he (.inl p)
              simp only [Pi.add_apply, xq, xp, Sum.elim_inl, zero_add] at he'
              rw [flow_p] at he'
              split_ifs at he' <;> omega
            have boundq : ∀ q, (∑ a : A, if dst a = q then φ a else 0) ≤ 1 := by
              intro q
              have he' := congrFun he (.inr q)
              simp only [Pi.add_apply, xq, xp, Sum.elim_inr] at he'
              rw [flow_q] at he'
              split_ifs at he' <;> omega
            have inj : ∀ (g : A → N),
                (∀ t, (∑ a : A, if g a = t then φ a else 0) ≤ 1) → Set.InjOn g (M : Set A) := by
              intro g hbound a ha b hb hab
              by_contra hne
              have ha' : φ a = 1 := (Finset.mem_filter.1 ha).2
              have hb' : φ b = 1 := (Finset.mem_filter.1 hb).2
              have hle : (∑ c ∈ ({a, b} : Finset A), if g c = g a then φ c else 0) ≤
                  ∑ c : A, if g c = g a then φ c else 0 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                intro c _ _
                split_ifs
                · exact (hφ c).1
                · omega
              simp [hne, ha', hb', hab] at hle
              have hh := hbound (g b)
              omega
            have injp := inj (fun a => .inl (src a)) (by
              intro n; rcases n with p | q
              · simpa only [N, Sum.inl.injEq] using boundp p
              · simp)
            have injq := inj (fun a => .inr (dst a)) (by
              intro n; rcases n with p | q
              · simp
              · simpa only [N, Sum.inr.injEq] using boundq q)
            have hm : IsMatching src dst M :=
              ⟨fun a ha b hb h => injp ha hb (congrArg Sum.inl h),
                fun a ha b hb h => injq ha hb (congrArg Sum.inr h)⟩
            rw [hφM, flow_M M hm] at he
            have hplus : plusBd src M = B := by
              ext p
              have he' := congrFun he (.inl p)
              simp only [Pi.add_apply, Pi.sub_apply, xq, xp, Sum.elim_inl, zero_add, sub_zero] at he'
              by_cases hpM : p ∈ plusBd src M <;> by_cases hpB : p ∈ B <;>
                simp [hpM, hpB] at he' ⊢
            have hminus : minusBd dst M = X := by
              ext q
              have he' := congrFun he (.inr q)
              simp only [Pi.add_apply, Pi.sub_apply, xq, xp, Sum.elim_inr, zero_sub] at he'
              by_cases hqM : q ∈ minusBd dst M <;> by_cases hqX : q ∈ X <;>
                simp [hqM, hqX] at he' ⊢
            refine ⟨M, (memAdm M).2 ⟨hm, hplus ▸ hB⟩, hminus, ?_⟩
            rw [hφM, weight_M] at hw
            simp only [val, hplus]
            linarith
          · rintro ⟨M, hM, hMX, rfl⟩
            obtain ⟨hm, hB⟩ := (memAdm M).1 hM
            refine ⟨phi M, ?_, plusBd src M, hB, ?_, ?_⟩
            · intro a; simp only [phi]; split_ifs <;> omega
            · rw [flow_M M hm, hMX]
              module
            · rw [weight_M]
              simp [val]
        have domains : ∀ X, X ∈ matchingBase src dst ℬp ↔ ∃ r, R (xq X) r := by
          intro X
          constructor
          · intro hX
            obtain ⟨M, hM, hMX⟩ := Finset.mem_image.1 hX
            exact ⟨val M, (convertR X _).2 ⟨M, hM, hMX, rfl⟩⟩
          · rintro ⟨r, hr⟩
            obtain ⟨M, hM, rfl, _⟩ := (convertR X r).1 hr
            exact Finset.mem_image_of_mem _ hM
        have upper : ∀ M ∈ adm, val M ≤ matchingValue src dst w ℬp ωp (minusBd dst M) := by
          intro M hM
          unfold matchingValue
          exact le_ciSup (f := fun N : {N : Finset A // N ∈ admissibleMatchings src dst ℬp ∧
              minusBd dst N = minusBd dst M} => matchingWeight w N.1 + ωp (plusBd src N.1))
            (Set.finite_range _).bddAbove ⟨M, hM, rfl⟩
        have f_eq : ∀ X ∈ matchingBase src dst ℬp, f (xq X) = matchingValue src dst w ℬp ωp X := by
          intro X hX
          obtain ⟨r, hr⟩ := (domains X).1 hX
          have hrmax := (hf' _ _ hr).2
          obtain ⟨M, hM, hMX, heq⟩ := (convertR X _).1 hrmax
          refine le_antisymm ?_ ?_
          · rw [heq, ← hMX]
            exact upper M hM
          · have : Nonempty {M : Finset A // M ∈ admissibleMatchings src dst ℬp ∧ minusBd dst M = X} :=
              ⟨⟨M, hM, hMX⟩⟩
            unfold matchingValue
            apply ciSup_le
            intro N
            exact (hf' _ _ ((convertR X _).2 ⟨N.1, N.2.1, N.2.2, rfl⟩)).1
        have hval' : IsValuation (matchingBase src dst ℬp) (matchingValue src dst w ℬp ωp) := by
          intro X hX Y hY u hu
          have huX := (Finset.mem_sdiff.1 hu).1
          have huY := (Finset.mem_sdiff.1 hu).2
          obtain ⟨v, hv, h1, h2, hw⟩ := hex' (xq X) ((domains X).1 hX) (xq Y) ((domains Y).1 hY)
            (.inr u) (by simp [xq, huX, huY])
          rcases v with p | v
          · simp [xq] at hv
          · have hv' : v ∈ Y \ X := by
              by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [xq, hx, hy] at hv ⊢
            have hvY := (Finset.mem_sdiff.1 hv').1
            have hvX := (Finset.mem_sdiff.1 hv').2
            have huv : u ≠ v := by rintro rfl; exact hvX huX
            have e1 : xq X - chi (.inr u) + chi (.inr v) = xq (insert v (X.erase u)) := by
              funext n
              rcases n with p | q
              · simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi]
              · by_cases hqu : q = u
                · subst q; simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, huX, huv]
                · by_cases hqv : q = v
                  · subst q; simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, hvX, huv.symm]
                  · simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, hqu, hqv]
            have e2 : xq Y + chi (.inr u) - chi (.inr v) = xq ((insert u Y).erase v) := by
              funext n
              rcases n with p | q
              · simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi]
              · by_cases hqu : q = u
                · subst q; simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, huY, huv]
                · by_cases hqv : q = v
                  · subst q; simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, hvY, huv.symm]
                  · simp [N, Sum.inl.injEq, Sum.inr.injEq, xq, chi, hqu, hqv]
            rw [e1] at h1
            rw [e2] at h2
            have hB1 := (domains _).2 h1
            have hB2 := (domains _).2 h2
            refine ⟨v, hv', hB1, hB2, ?_⟩
            simpa only [e1, e2, f_eq _ hX, f_eq _ hY, f_eq _ hB1, f_eq _ hB2] using hw
        refine ⟨⟨hne, ?_⟩, hval'⟩
        intro X hX Y hY u hu
        obtain ⟨v, hv, h1, -, -⟩ := hval' X hX Y hY u hu
        exact ⟨v, hv, h1⟩
