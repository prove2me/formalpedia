-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.union_valuation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:53:40.099805+00:00
-- url     : https://prove2.me/submissions/f896becb-5a88-4c5e-9d60-402668b54637

import Mathlib
import Definitions.hex_a7.hex_fc.Def_SteinitzExchange_Duality_Supplement_ValuatedMatroid
import Definitions.hex_65.hex_37.Def_SteinitzExchange_Duality_Supplement_MatroidUnion

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement
set_option maxHeartbeats 0

/-- Murota 1996, p. 306, Theorem 7.4. Let `M₁ = (E, ℬ₁)` and `M₂ = (E, ℬ₂)` be matroids with
valuations `ω₁, ω₂`. Then `ω₁ ∨ ω₂`,
`(ω₁ ∨ ω₂)(X) = max{ω₁(X₁) + ω₂(X₂) | X₁ ∪ X₂ = X, X₁ ∈ ℬ₁, X₂ ∈ ℬ₂}`, is a valuation of the
union `M₁ ∨ M₂ = (E, ℬ₁ ∨ ℬ₂)`, where `ℬ₁ ∨ ℬ₂` is the family of maximal sets `X₁ ∪ X₂`. -/
theorem solution {E : Type*} [Fintype E] [DecidableEq E]
    (ℬ₁ ℬ₂ : Finset (Finset E)) (ω₁ ω₂ : Finset E → ℝ)
    (h₁ : IsValuatedMatroid ℬ₁ ω₁) (h₂ : IsValuatedMatroid ℬ₂ ω₂) :
    IsValuatedMatroid (unionBases ℬ₁ ℬ₂) (unionValue ℬ₁ ω₁ ℬ₂ ω₂) := by
      classical
      have NET : ∀ {N A : Type u_1} [Fintype N] [DecidableEq N] [Fintype A] (chi : N → N → ℤ),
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
        -- the core exchange lemma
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
            -- now v = a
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
            -- general case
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
            -- X + c ∈ S
            have hXc : X + (chi v - chi b) ∈ S := by
              convert hx2 using 1; module
            -- the final exchange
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
      obtain ⟨⟨hne₁, hex₁⟩, hv₁⟩ := h₁
      obtain ⟨⟨hne₂, hex₂⟩, hv₂⟩ := h₂
      have hmemU : ∀ X, X ∈ unionBases ℬ₁ ℬ₂ ↔ X ∈ unionCandidates ℬ₁ ℬ₂ ∧
          ∀ Y ∈ unionCandidates ℬ₁ ℬ₂, X ⊆ Y → Y = X := by
        intro X; unfold unionBases; simp only [Finset.mem_filter]
      have hmemC : ∀ X, X ∈ unionCandidates ℬ₁ ℬ₂ ↔ ∃ X₁ ∈ ℬ₁, ∃ X₂ ∈ ℬ₂, X₁ ∪ X₂ = X := by
        intro X; unfold unionCandidates; simp only [Finset.mem_image, Finset.mem_product, Prod.exists]; constructor
        · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
        · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩
      have hCne : (unionCandidates ℬ₁ ℬ₂).Nonempty := by
        obtain ⟨A, hA⟩ := hne₁; obtain ⟨B, hB⟩ := hne₂
        exact ⟨A ∪ B, (hmemC _).2 ⟨A, hA, B, hB, rfl⟩⟩
      have hUne : (unionBases ℬ₁ ℬ₂).Nonempty := by
        obtain ⟨X, hX, hmax⟩ := (unionCandidates ℬ₁ ℬ₂).exists_max_image Finset.card hCne
        refine ⟨X, (hmemU X).2 ⟨hX, fun Y hY hXY => ?_⟩⟩
        exact (Finset.eq_of_subset_of_card_le hXY (hmax Y hY)).symm
      have hle : ∀ X, ∀ X₁ ∈ ℬ₁, ∀ X₂ ∈ ℬ₂, X₁ ∪ X₂ = X →
          ω₁ X₁ + ω₂ X₂ ≤ unionValue ℬ₁ ω₁ ℬ₂ ω₂ X := by
        intro X X₁ h1 X₂ h2 hX
        unfold unionValue
        exact le_ciSup (f := fun q : {q : Finset E × Finset E // q.1 ∈ ℬ₁ ∧ q.2 ∈ ℬ₂ ∧ q.1 ∪ q.2 = X} =>
          ω₁ q.1.1 + ω₂ q.1.2) (Set.finite_range _).bddAbove ⟨(X₁, X₂), h1, h2, hX⟩
      have hatt : ∀ X ∈ unionCandidates ℬ₁ ℬ₂, ∃ X₁ ∈ ℬ₁, ∃ X₂ ∈ ℬ₂, X₁ ∪ X₂ = X ∧
          unionValue ℬ₁ ω₁ ℬ₂ ω₂ X = ω₁ X₁ + ω₂ X₂ := by
        intro X hX
        obtain ⟨X₁, h1, X₂, h2, hX⟩ := (hmemC X).1 hX
        have : Nonempty {q : Finset E × Finset E // q.1 ∈ ℬ₁ ∧ q.2 ∈ ℬ₂ ∧ q.1 ∪ q.2 = X} :=
          ⟨⟨(X₁, X₂), h1, h2, hX⟩⟩
        obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q : {q : Finset E × Finset E //
          q.1 ∈ ℬ₁ ∧ q.2 ∈ ℬ₂ ∧ q.1 ∪ q.2 = X} => ω₁ q.1.1 + ω₂ q.1.2)
        exact ⟨q.1.1, q.2.1, q.1.2, q.2.2.1, q.2.2.2, by unfold unionValue; exact hq.symm⟩
      have maxl : ∀ W ∈ unionCandidates ℬ₁ ℬ₂, ∃ W' ∈ unionBases ℬ₁ ℬ₂, W ⊆ W' := by
        intro W hW
        have hne : ((unionCandidates ℬ₁ ℬ₂).filter (fun Z => W ⊆ Z)).Nonempty :=
          ⟨W, Finset.mem_filter.2 ⟨hW, subset_rfl⟩⟩
        obtain ⟨Z, hZ, hmax⟩ := ((unionCandidates ℬ₁ ℬ₂).filter (fun Z => W ⊆ Z)).exists_max_image
          Finset.card hne
        rw [Finset.mem_filter] at hZ
        refine ⟨Z, (hmemU Z).2 ⟨hZ.1, fun Y hY hZY => ?_⟩, hZ.2⟩
        exact (Finset.eq_of_subset_of_card_le hZY
          (hmax Y (Finset.mem_filter.2 ⟨hY, hZ.2.trans hZY⟩))).symm
      -- the network encoding
      obtain ⟨chi, hchi⟩ : ∃ chi : Option (E ⊕ E ⊕ E) → Option (E ⊕ E ⊕ E) → ℤ,
          ∀ u v, chi u v = if v = u then 1 else 0 :=
        ⟨fun u v => if v = u then 1 else 0, fun _ _ => rfl⟩
      obtain ⟨tl, htl0, htl1, htl2⟩ : ∃ tl : E ⊕ E ⊕ E → Option (E ⊕ E ⊕ E),
          (∀ e, tl (Sum.inl e) = some (Sum.inr (Sum.inl e))) ∧
          (∀ e, tl (Sum.inr (Sum.inl e)) = some (Sum.inl e)) ∧
          (∀ e, tl (Sum.inr (Sum.inr e)) = some (Sum.inl e)) :=
        ⟨fun a => Sum.elim (fun e => some (Sum.inr (Sum.inl e)))
          (fun b => some (Sum.inl (Sum.elim id id b))) a, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      obtain ⟨hd, hhd0, hhd1, hhd2⟩ : ∃ hd : E ⊕ E ⊕ E → Option (E ⊕ E ⊕ E),
          (∀ e, hd (Sum.inl e) = some (Sum.inl e)) ∧
          (∀ e, hd (Sum.inr (Sum.inl e)) = some (Sum.inr (Sum.inr e))) ∧
          (∀ e, hd (Sum.inr (Sum.inr e)) = none) :=
        ⟨fun a => Sum.elim (fun e => some (Sum.inl e))
          (fun b => Sum.elim (fun e => some (Sum.inr (Sum.inr e))) (fun _ => none) b) a,
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      obtain ⟨vec, hvN, hv0, hv1, hv2⟩ : ∃ vec : Finset E → Finset E → Option (E ⊕ E ⊕ E) → ℤ,
          (∀ X1 X2, vec X1 X2 none = 0) ∧
          (∀ X1 X2 e, vec X1 X2 (some (Sum.inl e)) = if e ∈ X1 then 1 else 0) ∧
          (∀ X1 X2 e, vec X1 X2 (some (Sum.inr (Sum.inl e))) = if e ∈ X2 then 1 else 0) ∧
          (∀ X1 X2 e, vec X1 X2 (some (Sum.inr (Sum.inr e))) = 0) :=
        ⟨fun X1 X2 n => Option.elim n 0 (fun p => Sum.elim (fun e => if e ∈ X1 then 1 else 0)
          (fun b => Sum.elim (fun e => if e ∈ X2 then 1 else 0) (fun _ => 0) b) p),
          fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      obtain ⟨pt, hpN, hp0, hp1, hp2⟩ : ∃ pt : Finset E → ℤ → Option (E ⊕ E ⊕ E) → ℤ,
          (∀ C k, pt C k none = k) ∧
          (∀ C k e, pt C k (some (Sum.inl e)) = 0) ∧
          (∀ C k e, pt C k (some (Sum.inr (Sum.inl e))) = 0) ∧
          (∀ C k e, pt C k (some (Sum.inr (Sum.inr e))) = if e ∈ C then 1 else 0) :=
        ⟨fun C k n => Option.elim n k (fun p => Sum.elim (fun _ => 0)
          (fun b => Sum.elim (fun _ => 0) (fun e => if e ∈ C then 1 else 0) b) p),
          fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      have EVN : ∀ φ : E ⊕ E ⊕ E → ℤ, (∑ a ∈ Finset.univ, φ a • (chi (tl a) - chi (hd a))) none =
          - ∑ e, φ (Sum.inr (Sum.inr e)) := by
        intro φ
        rw [Finset.sum_apply]
        simp [Fintype.sum_sum_type, hchi, htl0, htl1, htl2, hhd0, hhd1, hhd2]
      have EV0 : ∀ (φ : E ⊕ E ⊕ E → ℤ) e,
          (∑ a ∈ Finset.univ, φ a • (chi (tl a) - chi (hd a))) (some (Sum.inl e)) =
          - φ (Sum.inl e) + φ (Sum.inr (Sum.inl e)) + φ (Sum.inr (Sum.inr e)) := by
        intro φ e
        rw [Finset.sum_apply]
        simp [Fintype.sum_sum_type, hchi, htl0, htl1, htl2, hhd0, hhd1, hhd2]
        ring
      have EV1 : ∀ (φ : E ⊕ E ⊕ E → ℤ) e,
          (∑ a ∈ Finset.univ, φ a • (chi (tl a) - chi (hd a))) (some (Sum.inr (Sum.inl e))) =
          φ (Sum.inl e) := by
        intro φ e
        rw [Finset.sum_apply]
        simp [Fintype.sum_sum_type, hchi, htl0, htl1, htl2, hhd0, hhd1, hhd2]
      have EV2 : ∀ (φ : E ⊕ E ⊕ E → ℤ) e,
          (∑ a ∈ Finset.univ, φ a • (chi (tl a) - chi (hd a))) (some (Sum.inr (Sum.inr e))) =
          - φ (Sum.inr (Sum.inl e)) := by
        intro φ e
        rw [Finset.sum_apply]
        simp [Fintype.sum_sum_type, hchi, htl0, htl1, htl2, hhd0, hhd1, hhd2]
      have VSa : ∀ X1 X2 e v, e ∈ X1 → v ∉ X1 →
          vec X1 X2 - chi (some (Sum.inl e)) + chi (some (Sum.inl v)) =
            vec (insert v (X1.erase e)) X2 := by
        intro X1 X2 e v he hv
        have hev : e ≠ v := by rintro rfl; exact hv he
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hvN]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hv0, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inl.injEq]
          by_cases h1 : t = e
          · subst h1; simp [he, hev]
          · by_cases h2 : t = v
            · subst h2; simp [hv, h1]
            · simp [h1, h2]
        · simp [hchi, hv1]
        · simp [hchi, hv2]
      have VSa' : ∀ Y1 Y2 e v, e ∉ Y1 → v ∈ Y1 →
          vec Y1 Y2 + chi (some (Sum.inl e)) - chi (some (Sum.inl v)) =
            vec ((insert e Y1).erase v) Y2 := by
        intro Y1 Y2 e v he hv
        have hev : e ≠ v := by rintro rfl; exact he hv
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hvN]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hv0, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inl.injEq]
          by_cases h1 : t = e
          · subst h1; simp [he, hev]
          · by_cases h2 : t = v
            · subst h2; simp [hv, h1]
            · simp [h1, h2]
        · simp [hchi, hv1]
        · simp [hchi, hv2]
      have VSb : ∀ X1 X2 e v, e ∈ X2 → v ∉ X2 →
          vec X1 X2 - chi (some (Sum.inr (Sum.inl e))) + chi (some (Sum.inr (Sum.inl v))) =
            vec X1 (insert v (X2.erase e)) := by
        intro X1 X2 e v he hv
        have hev : e ≠ v := by rintro rfl; exact hv he
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hvN]
        · simp [hchi, hv0]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hv1, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
          by_cases h1 : t = e
          · subst h1; simp [he, hev]
          · by_cases h2 : t = v
            · subst h2; simp [hv, h1]
            · simp [h1, h2]
        · simp [hchi, hv2]
      have VSb' : ∀ Y1 Y2 e v, e ∉ Y2 → v ∈ Y2 →
          vec Y1 Y2 + chi (some (Sum.inr (Sum.inl e))) - chi (some (Sum.inr (Sum.inl v))) =
            vec Y1 ((insert e Y2).erase v) := by
        intro Y1 Y2 e v he hv
        have hev : e ≠ v := by rintro rfl; exact he hv
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hvN]
        · simp [hchi, hv0]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hv1, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
          by_cases h1 : t = e
          · subst h1; simp [he, hev]
          · by_cases h2 : t = v
            · subst h2; simp [hv, h1]
            · simp [h1, h2]
        · simp [hchi, hv2]
      have hdec : ∀ X1 X2, Finset.univ.filter (fun e => vec X1 X2 (some (Sum.inl e)) = 1) = X1 ∧
          Finset.univ.filter (fun e => vec X1 X2 (some (Sum.inr (Sum.inl e))) = 1) = X2 := by
        intro X1 X2
        constructor <;> ext e <;> simp [hv0, hv1]
      obtain ⟨R0, hR0⟩ : ∃ R0 : (Option (E ⊕ E ⊕ E) → ℤ) → ℝ → Prop, ∀ z r, R0 z r ↔
          ∃ X1 ∈ ℬ₁, ∃ X2 ∈ ℬ₂, z = vec X1 X2 ∧ r = ω₁ X1 + ω₂ X2 :=
        ⟨fun z r => _, fun _ _ => Iff.rfl⟩
      have hM0 : ∃ f : (Option (E ⊕ E ⊕ E) → ℤ) → ℝ, (∀ z r, R0 z r → r ≤ f z ∧ R0 z (f z)) ∧
          ∀ x ∈ {z | ∃ r, R0 z r}, ∀ y ∈ {z | ∃ r, R0 z r}, ∀ u, y u < x u →
            ∃ v, x v < y v ∧ x - chi u + chi v ∈ {z | ∃ r, R0 z r} ∧
              y + chi u - chi v ∈ {z | ∃ r, R0 z r} ∧
              f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) := by
        refine ⟨fun z => ω₁ (Finset.univ.filter (fun e => z (some (Sum.inl e)) = 1)) +
          ω₂ (Finset.univ.filter (fun e => z (some (Sum.inr (Sum.inl e))) = 1)), ?_, ?_⟩
        · intro z r h
          obtain ⟨X1, h1, X2, h2, rfl, rfl⟩ := (hR0 _ _).1 h
          beta_reduce
          rw [(hdec X1 X2).1, (hdec X1 X2).2]
          exact ⟨le_rfl, h⟩
        · rintro x ⟨rx, hx⟩ y ⟨ry, hy⟩ u hu
          obtain ⟨X1, h1, X2, h2, rfl, -⟩ := (hR0 _ _).1 hx
          obtain ⟨Y1, k1, Y2, k2, rfl, -⟩ := (hR0 _ _).1 hy
          rcases u with _ | e | e | e
          · simp [hvN] at hu
          · rw [hv0, hv0] at hu
            have he1 : e ∈ X1 := by by_contra h; rw [if_neg h] at hu; split_ifs at hu <;> omega
            have he2 : e ∉ Y1 := by intro h; rw [if_pos h] at hu; split_ifs at hu <;> omega
            obtain ⟨v, hv, hb1, hb2, hineq⟩ := hv₁ X1 h1 Y1 k1 e (Finset.mem_sdiff.2 ⟨he1, he2⟩)
            rw [Finset.mem_sdiff] at hv
            refine ⟨some (Sum.inl v), by simp [hv0, hv.1, hv.2], ⟨_, (hR0 _ _).2
              ⟨_, hb1, X2, h2, VSa X1 X2 e v he1 hv.2, rfl⟩⟩, ⟨_, (hR0 _ _).2
              ⟨_, hb2, Y2, k2, VSa' Y1 Y2 e v he2 hv.1, rfl⟩⟩, ?_⟩
            rw [VSa X1 X2 e v he1 hv.2, VSa' Y1 Y2 e v he2 hv.1]
            simp only [hdec]
            linarith
          · rw [hv1, hv1] at hu
            have he1 : e ∈ X2 := by by_contra h; rw [if_neg h] at hu; split_ifs at hu <;> omega
            have he2 : e ∉ Y2 := by intro h; rw [if_pos h] at hu; split_ifs at hu <;> omega
            obtain ⟨v, hv, hb1, hb2, hineq⟩ := hv₂ X2 h2 Y2 k2 e (Finset.mem_sdiff.2 ⟨he1, he2⟩)
            rw [Finset.mem_sdiff] at hv
            refine ⟨some (Sum.inr (Sum.inl v)), by simp [hv1, hv.1, hv.2], ⟨_, (hR0 _ _).2
              ⟨X1, h1, _, hb1, VSb X1 X2 e v he1 hv.2, rfl⟩⟩, ⟨_, (hR0 _ _).2
              ⟨Y1, k1, _, hb2, VSb' Y1 Y2 e v he2 hv.1, rfl⟩⟩, ?_⟩
            rw [VSb X1 X2 e v he1 hv.2, VSb' Y1 Y2 e v he2 hv.1]
            simp only [hdec]
            linarith
          · simp [hv2] at hu
      obtain ⟨f, hf1, hf2⟩ := NET chi hchi tl hd (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun _ => zero_le_one) R0 hM0
      clear NET
      obtain ⟨Rf, hRf⟩ : ∃ Rf : (Option (E ⊕ E ⊕ E) → ℤ) → ℝ → Prop, ∀ z r, Rf z r ↔
          ∃ φ : E ⊕ E ⊕ E → ℤ, (∀ a ∈ Finset.univ, (fun _ => (0:ℤ)) a ≤ φ a ∧
            φ a ≤ (fun _ => (1:ℤ)) a) ∧
          R0 (z + ∑ a ∈ Finset.univ, φ a • (chi (tl a) - chi (hd a)))
            (r - ∑ a ∈ Finset.univ, (φ a : ℝ) * (fun _ => (0:ℝ)) a) :=
        ⟨fun z r => _, fun _ _ => Iff.rfl⟩
      have hf1' : ∀ z r, Rf z r → r ≤ f z ∧ Rf z (f z) := by
        intro z r h
        rw [hRf] at h ⊢
        exact hf1 z r h
      have hf2' : ∀ x, (∃ r, Rf x r) → ∀ y, (∃ r, Rf y r) → ∀ u, y u < x u →
          ∃ v, x v < y v ∧ (∃ r, Rf (x - chi u + chi v) r) ∧ (∃ r, Rf (y + chi u - chi v) r) ∧
            f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) := by
        rintro x ⟨rx, hx⟩ y ⟨ry, hy⟩ u hu
        obtain ⟨v, h1, ⟨r1, h2⟩, ⟨r2, h3⟩, h4⟩ :=
          hf2 x ⟨rx, (hRf _ _).1 hx⟩ y ⟨ry, (hRf _ _).1 hy⟩ u hu
        exact ⟨v, h1, ⟨r1, (hRf _ _).2 h2⟩, ⟨r2, (hRf _ _).2 h3⟩, h4⟩
      have ENC : ∀ X1 ∈ ℬ₁, ∀ X2 ∈ ℬ₂, ∃ k, Rf (pt (X1 ∪ X2) k) (ω₁ X1 + ω₂ X2) := by
        intro X1 h1 X2 h2
        obtain ⟨φ, hφ0, hφ1, hφ2⟩ : ∃ φ : E ⊕ E ⊕ E → ℤ,
            (∀ e, φ (Sum.inl e) = if e ∈ X2 then 1 else 0) ∧
            (∀ e, φ (Sum.inr (Sum.inl e)) = if e ∈ X1 ∪ X2 then 1 else 0) ∧
            (∀ e, φ (Sum.inr (Sum.inr e)) = (if e ∈ X1 then 1 else 0) + (if e ∈ X2 then 1 else 0) -
              (if e ∈ X1 ∪ X2 then 1 else 0)) :=
          ⟨Sum.elim (fun e => if e ∈ X2 then 1 else 0) (Sum.elim
            (fun e => if e ∈ X1 ∪ X2 then 1 else 0) (fun e => (if e ∈ X1 then 1 else 0) +
              (if e ∈ X2 then 1 else 0) - (if e ∈ X1 ∪ X2 then 1 else 0))),
            fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        refine ⟨∑ e, φ (Sum.inr (Sum.inr e)), (hRf _ _).2 ⟨φ, ?_, (hR0 _ _).2
          ⟨X1, h1, X2, h2, ?_, by simp⟩⟩⟩
        · rintro (e | e | e) -
          · rw [hφ0]; constructor <;> split_ifs <;> norm_num
          · rw [hφ1]; constructor <;> split_ifs <;> norm_num
          · rw [hφ2]
            by_cases a1 : e ∈ X1 <;> by_cases a2 : e ∈ X2 <;> simp [a1, a2]
        · funext n
          rcases n with _ | e | e | e
          · rw [Pi.add_apply, EVN, hpN, hvN]; ring
          · rw [Pi.add_apply, EV0, hp0, hv0, hφ0, hφ1, hφ2]
            by_cases a1 : e ∈ X1 <;> by_cases a2 : e ∈ X2 <;> simp [a1, a2]
          · rw [Pi.add_apply, EV1, hp1, hv1, hφ0]; ring
          · rw [Pi.add_apply, EV2, hp2, hv2, hφ1]; ring
      have DEC : ∀ C k r, Rf (pt C k) r →
          ∃ X1 ∈ ℬ₁, ∃ X2 ∈ ℬ₂, C ⊆ X1 ∪ X2 ∧ r = ω₁ X1 + ω₂ X2 := by
        intro C k r h
        obtain ⟨φ, hφ, h0⟩ := (hRf _ _).1 h
        obtain ⟨X1, h1, X2, h2, hz, hr⟩ := (hR0 _ _).1 h0
        refine ⟨X1, h1, X2, h2, ?_, by simpa using hr⟩
        intro e he
        have a := congrFun hz (some (Sum.inr (Sum.inr e)))
        have b := congrFun hz (some (Sum.inl e))
        have c := congrFun hz (some (Sum.inr (Sum.inl e)))
        rw [Pi.add_apply, EV2, hp2, hv2, if_pos he] at a
        rw [Pi.add_apply, EV0, hp0, hv0] at b
        rw [Pi.add_apply, EV1, hp1, hv1] at c
        have d := hφ (Sum.inr (Sum.inr e)) (Finset.mem_univ _)
        simp only at d
        rw [Finset.mem_union]
        by_contra hn
        push_neg at hn
        rw [if_neg hn.1] at b
        rw [if_neg hn.2] at c
        omega
      have P1 : ∀ X k u e, u ∈ X → e ∉ X →
          pt X k - chi (some (Sum.inr (Sum.inr u))) + chi (some (Sum.inr (Sum.inr e))) =
            pt (insert e (X.erase u)) k := by
        intro X k u e hu he
        have hue : u ≠ e := by rintro rfl; exact he hu
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hpN]
        · simp [hchi, hp0]
        · simp [hchi, hp1]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hp2, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inr.injEq]
          by_cases h1 : t = u
          · subst h1; simp [hu, hue]
          · by_cases h2 : t = e
            · subst h2; simp [he, h1]
            · simp [h1, h2]
      have P2 : ∀ Y k u e, u ∉ Y → e ∈ Y →
          pt Y k + chi (some (Sum.inr (Sum.inr u))) - chi (some (Sum.inr (Sum.inr e))) =
            pt ((insert u Y).erase e) k := by
        intro Y k u e hu he
        have hue : u ≠ e := by rintro rfl; exact hu he
        funext n
        rcases n with _ | t | t | t
        · simp [hchi, hpN]
        · simp [hchi, hp0]
        · simp [hchi, hp1]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hp2, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, Sum.inr.injEq]
          by_cases h1 : t = u
          · subst h1; simp [hu, hue]
          · by_cases h2 : t = e
            · subst h2; simp [he, h1]
            · simp [h1, h2]
      have P3 : ∀ X k t, t ∉ X →
          pt X k - chi none + chi (some (Sum.inr (Sum.inr t))) = pt (insert t X) (k - 1) := by
        intro X k t ht
        funext n
        rcases n with _ | s | s | s
        · simp [hchi, hpN]
        · simp [hchi, hp0]
        · simp [hchi, hp1]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hp2, Finset.mem_insert,
            Option.some.injEq, Sum.inr.injEq, reduceCtorEq, if_false, sub_zero]
          by_cases h1 : s = t
          · subst h1; simp [ht]
          · simp [h1]
      have P4 : ∀ Y k u, u ∉ Y →
          pt Y k + chi (some (Sum.inr (Sum.inr u))) - chi none = pt (insert u Y) (k - 1) := by
        intro Y k u hu
        funext n
        rcases n with _ | s | s | s
        · simp [hchi, hpN]
        · simp [hchi, hp0]
        · simp [hchi, hp1]
        · simp only [Pi.add_apply, Pi.sub_apply, hchi, hp2, Finset.mem_insert,
            Option.some.injEq, Sum.inr.injEq, reduceCtorEq, if_false, sub_zero]
          by_cases h1 : s = u
          · subst h1; simp [hu]
          · simp [h1]
      have SH : ∀ X Y kx ky v, pt X kx v < pt Y ky v →
          (v = none ∧ kx < ky) ∨ ∃ e, v = some (Sum.inr (Sum.inr e)) ∧ e ∉ X ∧ e ∈ Y := by
        intro X Y kx ky v h
        rcases v with _ | e | e | e
        · rw [hpN, hpN] at h; exact Or.inl ⟨rfl, h⟩
        · rw [hp0, hp0] at h; exact absurd h (lt_irrefl _)
        · rw [hp1, hp1] at h; exact absurd h (lt_irrefl _)
        · rw [hp2, hp2] at h
          refine Or.inr ⟨e, rfl, ?_, ?_⟩
          · intro hx; rw [if_pos hx] at h; split_ifs at h <;> omega
          · by_contra hy; rw [if_neg hy] at h; split_ifs at h <;> omega
      have L1 : ∀ X ∈ unionBases ℬ₁ ℬ₂, ∀ k, (∃ r, Rf (pt X k) r) →
          ∀ C k', (∃ r, Rf (pt C k') r) → k ≤ k' := by
        intro X hX k hx C k' hc
        by_contra hlt
        push_neg at hlt
        obtain ⟨v, hv, hx', -, -⟩ := hf2' (pt X k) hx (pt C k') hc none (by rw [hpN, hpN]; exact hlt)
        rcases SH _ _ _ _ _ hv with ⟨-, hk⟩ | ⟨t, rfl, htX, htC⟩
        · omega
        · rw [P3 X k t htX] at hx'
          obtain ⟨r, hr⟩ := hx'
          obtain ⟨X1, h1, X2, h2, hsub, -⟩ := DEC _ _ _ hr
          have := ((hmemU X).1 hX).2 (X1 ∪ X2) ((hmemC _).2 ⟨X1, h1, X2, h2, rfl⟩)
            ((Finset.subset_insert t X).trans hsub)
          exact htX (this ▸ hsub (Finset.mem_insert_self t X))
      have L2 : ∀ C k, (∃ r, Rf (pt C k) r) → (∀ D k', (∃ r, Rf (pt D k') r) → k ≤ k') →
          C ∈ unionBases ℬ₁ ℬ₂ := by
        intro C k hc hmin
        obtain ⟨r, hr⟩ := hc
        obtain ⟨X1, h1, X2, h2, hsub, -⟩ := DEC _ _ _ hr
        have key : ∀ W ∈ unionCandidates ℬ₁ ℬ₂, C ⊆ W → W ⊆ C := by
          intro W hW hCW
          obtain ⟨W', hW', hWW'⟩ := maxl W hW
          obtain ⟨W1, g1, W2, g2, hWeq, -⟩ := hatt W' ((hmemU W').1 hW').1
          obtain ⟨kw, hkw⟩ := ENC W1 g1 W2 g2
          rw [hWeq] at hkw
          intro t ht
          by_contra htC
          obtain ⟨v, hv, -, -, -⟩ := hf2' (pt W' kw) ⟨_, hkw⟩ (pt C k) ⟨r, hr⟩
            (some (Sum.inr (Sum.inr t))) (by rw [hp2, hp2, if_pos (hWW' ht), if_neg htC]; norm_num)
          rcases SH _ _ _ _ _ hv with ⟨-, hk⟩ | ⟨t', -, ht'W, ht'C⟩
          · have := hmin W' kw ⟨_, hkw⟩; omega
          · exact ht'W (hWW' (hCW ht'C))
        have hCeq : X1 ∪ X2 = C :=
          Finset.Subset.antisymm (key _ ((hmemC _).2 ⟨X1, h1, X2, h2, rfl⟩) hsub) hsub
        refine (hmemU C).2 ⟨(hmemC _).2 ⟨X1, h1, X2, h2, hCeq⟩, fun Y hY hCY =>
          Finset.Subset.antisymm (key Y hY hCY) hCY⟩
      have VAL : ∀ C ∈ unionBases ℬ₁ ℬ₂, ∀ k r, Rf (pt C k) r → r ≤ unionValue ℬ₁ ω₁ ℬ₂ ω₂ C := by
        intro C hC k r hr
        obtain ⟨X1, h1, X2, h2, hsub, rfl⟩ := DEC _ _ _ hr
        have := ((hmemU C).1 hC).2 (X1 ∪ X2) ((hmemC _).2 ⟨X1, h1, X2, h2, rfl⟩) hsub
        exact hle C X1 h1 X2 h2 this
      have hval : IsValuation (unionBases ℬ₁ ℬ₂) (unionValue ℬ₁ ω₁ ℬ₂ ω₂) := by
        intro X hX Y hY u hu
        rw [Finset.mem_sdiff] at hu
        obtain ⟨X1, h1, X2, h2, hXeq, hvX⟩ := hatt X ((hmemU X).1 hX).1
        obtain ⟨Y1, k1, Y2, k2, hYeq, hvY⟩ := hatt Y ((hmemU Y).1 hY).1
        obtain ⟨kx, hkx⟩ := ENC X1 h1 X2 h2
        obtain ⟨ky, hky⟩ := ENC Y1 k1 Y2 k2
        rw [hXeq] at hkx
        rw [hYeq] at hky
        obtain ⟨v, hv, hx', hy', hineq⟩ := hf2' (pt X kx) ⟨_, hkx⟩ (pt Y ky) ⟨_, hky⟩
          (some (Sum.inr (Sum.inr u))) (by rw [hp2, hp2, if_pos hu.1, if_neg hu.2]; norm_num)
        rcases SH _ _ _ _ _ hv with ⟨rfl, hk⟩ | ⟨e, rfl, heX, heY⟩
        · rw [P4 Y ky u hu.2] at hy'
          obtain ⟨r, hr⟩ := hy'
          obtain ⟨Z1, g1, Z2, g2, hsub, -⟩ := DEC _ _ _ hr
          have := ((hmemU Y).1 hY).2 (Z1 ∪ Z2) ((hmemC _).2 ⟨Z1, g1, Z2, g2, rfl⟩)
            ((Finset.subset_insert u Y).trans hsub)
          exact absurd (this ▸ hsub (Finset.mem_insert_self u Y)) hu.2
        · rw [P1 X kx u e hu.1 heX] at hx' hineq
          rw [P2 Y ky u e hu.2 heY] at hy' hineq
          have hX' := L2 _ kx hx' (L1 X hX kx ⟨_, hkx⟩)
          have hY' := L2 _ ky hy' (L1 Y hY ky ⟨_, hky⟩)
          refine ⟨e, Finset.mem_sdiff.2 ⟨heY, heX⟩, hX', hY', ?_⟩
          obtain ⟨rx', hrx'⟩ := hx'
          obtain ⟨ry', hry'⟩ := hy'
          have a1 := (hf1' _ _ hkx).1
          have a2 := (hf1' _ _ hky).1
          have a3 := VAL _ hX' kx _ (hf1' _ _ hrx').2
          have a4 := VAL _ hY' ky _ (hf1' _ _ hry').2
          rw [hvX, hvY]
          linarith
      refine ⟨⟨hUne, fun X hX Y hY u hu => ?_⟩, hval⟩
      obtain ⟨v, hv, h1, -, -⟩ := hval X hX Y hY u hu
      exact ⟨v, hv, h1⟩
