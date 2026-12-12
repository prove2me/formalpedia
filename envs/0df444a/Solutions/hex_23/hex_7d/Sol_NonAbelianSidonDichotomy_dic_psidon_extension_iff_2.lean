-- Prove2me | solution 2 for NonAbelianSidonDichotomy.dic_psidon_extension_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:00:20.916431+00:00
-- url     : https://prove2.me/submissions/d7c8aeef-c9c5-48aa-b447-a9cb6ff655fa

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {H : Type} [DecidableEq H] (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (U : H → Prop) (v : H) :
    IsPSidon (dicGenOps Hops z hz2) (fun p => (p.2 = false ∧ U p.1) ∨ p = (v, true)) ↔
      (IsPSidon Hops.toGroupOps U ∧
       (∀ u1 u2 : H, U u1 → U u2 → Hops.mul u1 u2 ≠ z) ∧
       (∀ u1 u2 : H, U u1 → U u2 → u1 ≠ u2 → Hops.mul u1 u2 ≠ Hops.one)) := by
  constructor
  · intro hP
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ha hb hc hd heq
      have h1 : (dicGenOps Hops z hz2).mul (a, false) (b, false) =
                (dicGenOps Hops z hz2).mul (c, false) (d, false) := by
        simp only [dicGenOps, Bool.not_false, ↓reduceIte]; exact congrArg (·, false) heq
      rcases hP _ _ _ _ (Or.inl ⟨rfl, ha⟩) (Or.inl ⟨rfl, hb⟩) (Or.inl ⟨rfl, hc⟩) (Or.inl ⟨rfl, hd⟩) h1
        with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact Or.inl ⟨congrArg Prod.fst r1, congrArg Prod.fst r2⟩
      · exact Or.inr ⟨congrArg Prod.fst r1, congrArg Prod.fst r2⟩
    · intro u1 u2 hu1 hu2 hsum
      have h1 : (dicGenOps Hops z hz2).mul (u1, false) (u2, false) =
                (dicGenOps Hops z hz2).mul (v, true) (v, true) := by
        simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Hops.mul_inv, Hops.one_mul, hsum]
      rcases hP _ _ _ _ (Or.inl ⟨rfl, hu1⟩) (Or.inl ⟨rfl, hu2⟩) (Or.inr rfl) (Or.inr rfl) h1
        with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    · intro u1 u2 hu1 hu2 hne hsum
      have hu1_eq : u1 = Hops.inv u2 := by
        have h := inv_unique Hops.toGroupOps (by rw [Hops.mul_comm]; exact hsum); exact h
      have h1 : (dicGenOps Hops z hz2).mul (u1, false) (v, true) =
                (dicGenOps Hops z hz2).mul (v, true) (u2, false) := by
        simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hu1_eq, Hops.mul_comm (Hops.inv u2) v]
      rcases hP _ _ _ _ (Or.inl ⟨rfl, hu1⟩) (Or.inr rfl) (Or.inr rfl) (Or.inl ⟨rfl, hu2⟩) h1
        with ⟨hc, _⟩ | ⟨r1, _⟩
      · cases hc
      · exact hne (congrArg Prod.fst r1)
  · rintro ⟨hU, hno_z, hno_1⟩ ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩ ⟨d, bd⟩ ha hb hc hd heq
    rcases ha with ⟨rfl, ha⟩ | hta <;> rcases hb with ⟨rfl, hb⟩ | htb <;>
    rcases hc with ⟨rfl, hc⟩ | htc <;> rcases hd with ⟨rfl, hd⟩ | htd
    · simp only [dicGenOps, Bool.not_false, ↓reduceIte] at heq
      rcases hU a b c d ha hb hc hd (congrArg Prod.fst heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · cases htd; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases htc; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases htc; cases htd
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Hops.mul_inv, Hops.one_mul] at heq
      exact False.elim (hno_z a b ha hb (congrArg Prod.fst heq))
    · cases htb; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases htb; cases htd
      simp only [dicGenOps, Bool.not_false, ↓reduceIte] at heq
      have hac := mul_right_cancel Hops.toGroupOps (congrArg Prod.fst heq)
      subst hac; exact Or.inl ⟨rfl, rfl⟩
    · cases htb; cases htc
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      have h1 : Hops.mul v a = Hops.mul v (Hops.inv d) := by
        rw [Hops.mul_comm v a]; exact congrArg Prod.fst heq
      have h2 : a = Hops.inv d := mul_left_cancel Hops.toGroupOps h1
      have hprod1 : Hops.mul a d = Hops.one := by rw [h2, Hops.inv_mul]
      by_cases had : a = d
      · subst had; exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hno_1 a d ha hd had hprod1)
    · cases htb; cases htc; cases htd; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases hta; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases hta; cases htd
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      have h1 : Hops.mul v c = Hops.mul v (Hops.inv b) := by
        rw [Hops.mul_comm v c]; exact (congrArg Prod.fst heq).symm
      have h2 : c = Hops.inv b := mul_left_cancel Hops.toGroupOps h1
      have hprod1 : Hops.mul c b = Hops.one := by rw [h2, Hops.inv_mul]
      by_cases hcb : c = b
      · subst hcb; exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hno_1 c b hc hb hcb hprod1)
    · cases hta; cases htc
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      have h1 := mul_left_cancel Hops.toGroupOps (congrArg Prod.fst heq)
      have h2 := congrArg Hops.inv h1
      rw [inv_inv_eq, inv_inv_eq] at h2
      subst h2; exact Or.inl ⟨rfl, rfl⟩
    · cases hta; cases htc; cases htd; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases hta; cases htb
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Hops.mul_inv, Hops.one_mul] at heq
      exact False.elim (hno_z c d hc hd (congrArg Prod.fst heq).symm)
    · cases hta; cases htb; cases htd; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases hta; cases htb; cases htc; have hs := congrArg Prod.snd heq; simp [dicGenOps] at hs
    · cases hta; cases htb; cases htc; cases htd; exact Or.inl ⟨rfl, rfl⟩
