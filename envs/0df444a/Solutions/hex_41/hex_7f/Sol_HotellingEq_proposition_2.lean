-- Prove2me | solution 1 for HotellingEq.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:41.375207+00:00
-- url     : https://prove2.me/submissions/09b766e7-3a16-4c6e-9371-997df196b0fa

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

open HotellingEq MeasureTheory

private lemma unique3 {a b c x y z : ℝ} (hab : a < b) (hbc : b < c) (hxy : x < y)
    (hyz : y < z) (e : ({a,b,c} : Finset ℝ) = {x,y,z}) : a = x ∧ b = y ∧ c = z := by
  have h : ∀ t, t = a ∨ t = b ∨ t = c ↔ t = x ∨ t = y ∨ t = z := by
    intro t
    simpa using (show t ∈ ({a,b,c} : Finset ℝ) ↔ t ∈ ({x,y,z} : Finset ℝ) by rw [e])
  have ea : a = x := by
    apply le_antisymm
    · rcases (h x).mpr (Or.inl rfl) with e | e | e <;> linarith
    · rcases (h a).mp (Or.inl rfl) with e | e | e <;> linarith
  have ec : c = z := by
    apply le_antisymm
    · rcases (h c).mp (Or.inr (Or.inr rfl)) with e | e | e <;> linarith
    · rcases (h z).mpr (Or.inr (Or.inr rfl)) with e | e | e <;> linarith
  refine ⟨ea, ?_, ec⟩
  rcases (h b).mp (Or.inr (Or.inl rfl)) with e | e | e <;> linarith

theorem solution {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) :
    (Vset V.μ (↑(PcR Pc) : Set ℝ)).Finite ∧ (Vset V.μ (↑(PcR Pc) : Set ℝ)).ncard ≤ Nat.choose (Pc.card + 2) 3 ∧
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.choose (n + 2) 3 ≤ C * n ^ 3 := by
  classical
  let P := PcR Pc
  let B := (∑ x ∈ P, x) + 1
  have nn : ∀ x ∈ P, 0 ≤ x := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    positivity
  have box : ∀ x ∈ P, -1 < x ∧ x < B := by
    intro x hx
    exact ⟨by linarith [nn x hx], lt_add_of_le_of_pos (Finset.single_le_sum nn hx) zero_lt_one⟩
  let A := insert (-1 : ℝ) (insert B P)
  let L := fun a : ℝ => if a = -1 then (⊥ : WithBot ℝ) else ↑a
  let U := fun b : ℝ => if b = B then (⊤ : WithTop ℝ) else ↑b
  let W := Vset V.μ (↑P : Set ℝ)
  have data : ∀ v : W, ∃ a b c : ℝ, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < b ∧ b < c ∧
      v.val = utilTriple V.μ (L a) b (U c) := by
    rintro ⟨v, S, sub, b, hb, rfl⟩
    have ht : ∀ y ∈ S, y ∈ A := fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (sub hy))
    obtain ⟨a, ha, hab, ea⟩ : ∃ a ∈ A, a < b ∧ L a = leftNbr S b := by
      cases e : leftNbr S b using WithBot.recBotCoe with
      | bot => exact ⟨-1, by simp [A], (box b (sub hb)).1, by simp [L]⟩
      | coe a =>
        obtain ⟨h, h'⟩ := Finset.mem_filter.mp (Finset.mem_of_max e)
        exact ⟨a, ht a h, h', by simp [L, (box a (sub h)).1.ne']⟩
    obtain ⟨c, hc, hbc, ec⟩ : ∃ c ∈ A, b < c ∧ U c = rightNbr S b := by
      cases e : rightNbr S b using WithTop.recTopCoe with
      | top => exact ⟨B, by simp [A], (box b (sub hb)).2, by simp [U]⟩
      | coe c =>
        obtain ⟨h, h'⟩ := Finset.mem_filter.mp (Finset.mem_of_min e)
        exact ⟨c, ht c h, h', by simp [U, (box c (sub h)).2.ne]⟩
    exact ⟨a,b,c,ha,ht b hb,hc,hab,hbc,by rw [ea, ec]; rfl⟩
  choose a b c ha hb hc hab hbc hv using data
  let T := A.powersetCard 3
  let g : W → ↥T := fun v => ⟨{a v,b v,c v}, by
    rw [Finset.mem_powersetCard]
    exact ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact ha v; exact hb v; exact hc v, by simp [(hab v).ne, (hbc v).ne, ((hab v).trans (hbc v)).ne]⟩⟩
  have inj : Function.Injective g := by
    intro v w e
    obtain ⟨e1,e2,e3⟩ := unique3 (hab v) (hbc v) (hab w) (hbc w) (congrArg Subtype.val e)
    apply Subtype.ext
    rw [hv v, hv w, e1,e2,e3]
  haveI : Finite W := Finite.of_injective g inj
  refine ⟨Set.toFinite W, ?_, 27, ?_⟩
  · have h := Nat.card_le_card_of_injective g inj
    rw [Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe, Finset.card_powersetCard] at h
    apply h.trans
    apply Nat.choose_le_choose
    have h1 := Finset.card_insert_le (-1 : ℝ) (insert B P)
    have h2 := Finset.card_insert_le B P
    have h3 : P.card ≤ Pc.card := Finset.card_image_le
    unfold A; omega
  · intro n hn
    calc
      _ ≤ (n+2)^3 := Nat.choose_le_pow _ _
      _ ≤ (3*n)^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
