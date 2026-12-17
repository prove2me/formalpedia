-- Prove2me | solution 1 for IdentifyControl.budgetInst_enc_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:10:07.470244+00:00
-- url     : https://prove2.me/submissions/90166e27-0dec-42c5-b2b0-545b78db8621

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

open IdentifyControl

namespace ICEnc

lemma split_two : ∀ {L1 L2 x y : List Sym}, (2 : Sym) ∉ L1 → (2 : Sym) ∉ L2 →
    L1 ++ (2 : Sym) :: x = L2 ++ (2 : Sym) :: y → L1 = L2 ∧ x = y
  | [], [], x, y, _, _, h => by simpa using h
  | [], b :: L2, x, y, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h2
  | a :: L1, [], x, y, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h1
  | a :: L1, b :: L2, x, y, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := split_two (fun hm => h1 (List.mem_cons_of_mem _ hm))
        (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [this.1], this.2⟩

lemma two_not_mem_bits (n : ℕ) : (2 : Sym) ∉ (Nat.bits n).map bitSym := by
  simp only [List.mem_map, not_exists, not_and]
  intro b _ h
  cases b <;> simp [bitSym] at h

lemma bitSym_injective : Function.Injective bitSym := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSym]

lemma bits_injective : Function.Injective Nat.bits := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

lemma encNat_prefix {a b : ℕ} {x y : List Sym} (h : encNat a ++ x = encNat b ++ y) :
    a = b ∧ x = y := by
  simp only [encNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := split_two (two_not_mem_bits a) (two_not_mem_bits b) h
  exact ⟨bits_injective ((List.map_injective_iff.2 bitSym_injective) h1), h2⟩

lemma flatMap_prefix {α : Type} (g : α → List Sym)
    (hg : ∀ p q (x y : List Sym), g p ++ x = g q ++ y → p = q ∧ x = y) :
    ∀ {l1 l2 : List α} {x y : List Sym}, l1.length = l2.length →
      l1.flatMap g ++ x = l2.flatMap g ++ y → l1 = l2 ∧ x = y
  | [], [], x, y, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | p :: l1, q :: l2, x, y, hl, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h⟩ := hg _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := flatMap_prefix g hg (by simpa using hl) (List.append_cancel_left h)
      exact ⟨rfl, rfl⟩

theorem budgetInst_enc_injective : Function.Injective BudgetInst.enc := by
  rintro ⟨⟨n, arcs⟩, s, t, k⟩ ⟨⟨n', arcs'⟩, s', t', k'⟩ h
  simp only [BudgetInst.enc, DigraphInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := encNat_prefix h
  obtain ⟨hm, h⟩ := encNat_prefix h
  have hg : ∀ (p q : Fin n × Fin n) (x y : List Sym),
      (encNat p.1.val ++ encNat p.2.val) ++ x = (encNat q.1.val ++ encNat q.2.val) ++ y →
        p = q ∧ x = y := by
    intro p q x y hpq
    simp only [List.append_assoc] at hpq
    obtain ⟨e1, hpq⟩ := encNat_prefix hpq
    obtain ⟨e2, hpq⟩ := encNat_prefix hpq
    exact ⟨Prod.ext (Fin.ext e1) (Fin.ext e2), hpq⟩
  rw [← List.append_assoc, ← List.append_assoc] at h
  have h' : arcs.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++
      (encNat s.val ++ encNat t.val ++ encNat k) =
      arcs'.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++
      (encNat s'.val ++ encNat t'.val ++ encNat k') := by
    simpa only [List.append_assoc] using h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ hg hm h'
  simp only [List.append_assoc] at h
  obtain ⟨es, h⟩ := encNat_prefix h
  obtain ⟨et, h⟩ := encNat_prefix h
  obtain ⟨ek, -⟩ := encNat_prefix (x := []) (y := []) (by simpa using h)
  have es' : s = s' := Fin.ext es
  have et' : t = t' := Fin.ext et
  subst es' et' ek
  rfl

end ICEnc

open IdentifyControl in
theorem solution : Function.Injective BudgetInst.enc := ICEnc.budgetInst_enc_injective
