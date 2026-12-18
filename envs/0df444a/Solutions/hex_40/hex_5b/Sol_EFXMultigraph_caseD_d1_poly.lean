-- Prove2me | solution 1 for EFXMultigraph.caseD_d1_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:19:13.038934+00:00
-- url     : https://prove2.me/submissions/12bd2c91-0131-4b6d-ba7a-f6a6dfdd475c

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_ba.hex_d0.Thm_EFXMultigraph_observation_E_3
import Theorems.hex_89.hex_fa.Thm_EFXMultigraph_lemma_7_6
import Theorems.hex_7e.hex_8a.Thm_EFXMultigraph_caseD_ge2_poly

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKGEB

open EFXMultigraph

/-- Update D before `Choose`, computed from the raw table `a`. -/
noncomputable def updDR {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (p qk : Fin n) : Alloc n m :=
  Function.update (Function.update X p (a p qk)) qk ∅

/-- Update D (with `Choose` computed by `choose_poly`) followed by a parametrised
polynomial-time construction. -/
lemma updD4 {P₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (h2 : PolyTimeEFXFrom4 P₂) :
    PolyTimeEFXFrom4 (fun n m I U X p qk h k =>
      ∀ Xhat, UpdateDResult U X p qk Xhat → P₂ n m I U Xhat h k p qk) := by
  obtain ⟨C, pc, hC⟩ := choose_poly
  obtain ⟨A2, p2, hA2⟩ := h2
  refine ⟨fun n m Γ a b X p qk h k => OracleProg.bind (C n m Γ a b (updDR a X p qk) qk)
      (fun B => A2 n m Γ a b (Function.update (updDR a X p qk) qk B) h k p qk),
    pc + p2, fun n m I U X p qk h k hI hP => ?_⟩
  obtain ⟨hch, hcq⟩ := hC n m I U (updDR U.a X p qk) qk
  have hP2 := hP (Function.update (updDR U.a X p qk) qk _) ⟨_, hch, rfl⟩
  obtain ⟨he, hq⟩ := hA2 n m I U _ h k p qk hI hP2
  refine ⟨by simpa using he, ?_⟩
  simp only [OracleProg.queries_bind, Polynomial.eval_add]
  omega

end EFXMultigraph.PKGEB

open EFXMultigraph EFXMultigraph.PKGEB in
theorem solution : PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 1 ∧ 2 ≤ l ∧ CaseDE5Prop U X p d q l r := by
  refine PolyTimeEFXFrom.mono
    (updD4 (PolyTimeEFXFrom.toFour (PolyTimeEFXFrom.or lemma_7_6 caseD_ge2_poly))).exists ?_
  rintro n m I U X hI ⟨hD, p, d, q, l, r, hset, rfl, hl, hE5⟩
  refine ⟨p, q (Fin.last 1), p, p, fun Xhat hXhat => ?_⟩
  obtain ⟨hS, hno, hW, hqnr⟩ := observation_E_3 I hI U X hD.1 p 1 q l r hset Xhat hXhat
  obtain ⟨hr, hp⟩ := hE5.2 Xhat hXhat
  obtain ⟨hqinj, hrinj, hqp, hrp, hqr, hall, hres, -, hrmono⟩ := hset
  set qk := q (Fin.last 1) with hqk
  have hsrc : ∀ x y, Resents U Xhat x y → x = qk := by
    intro x y h; by_contra hx; exact hno x hx y h
  have hnA : ¬ CondA U Xhat := by
    rintro ⟨i, j, k, l', hnd, hk, hl', -, -⟩
    have e : k = l' := (hsrc _ _ hk).trans (hsrc _ _ hl').symm
    subst e; simp at hnd
  have hnC : ¬ CondC U Xhat := by
    rintro ⟨i, j, k, l', hnd, hk, hl', -⟩
    have e : k = l' := (hsrc _ _ hk).trans (hsrc _ _ hl').symm
    subst e; simp at hnd
  have hCD : CondD U Xhat := by
    rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
    exact (hsrc _ _ hy).trans (hsrc _ _ hy').symm
  have h01 : (0 : Fin 2) ≠ Fin.last 1 := by decide
  have hq0 : q 0 ≠ qk := fun e => h01 (hqinj e)
  by_cases hB : CondB U Xhat
  · exact Or.inl ⟨hS, hnA, hB⟩
  right
  let qh : Fin (l + 1) → Fin n := Fin.snoc (α := fun _ => Fin n) r p
  have qh_c : ∀ j, qh (Fin.castSucc j) = r j := fun j => Fin.snoc_castSucc (α := fun _ => Fin n) _ _ _
  have qh_l : qh (Fin.last l) = p := Fin.snoc_last (α := fun _ => Fin n) _ _
  have hcases : ∀ i : Fin (l + 1), (∃ j, i = Fin.castSucc j) ∨ i = Fin.last l :=
    fun i => Fin.eq_castSucc_or_eq_last i
  refine ⟨⟨hS, hnA, hB, hnC, hCD⟩, qk, l, qh, 1, fun _ => q 0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hl⟩
  · intro i i' h
    rcases hcases i with ⟨j, rfl⟩ | rfl <;> rcases hcases i' with ⟨j', rfl⟩ | rfl
    · rw [qh_c, qh_c] at h; rw [hrinj h]
    · rw [qh_c, qh_l] at h; exact absurd h (hrp j)
    · rw [qh_c, qh_l] at h; exact absurd h.symm (hrp j')
    · rfl
  · intro a b _; exact Subsingleton.elim a b
  · intro i
    rcases hcases i with ⟨j, rfl⟩ | rfl
    · rw [qh_c]; exact (hqr _ j).symm
    · rw [qh_l]; exact (hqp _).symm
  · intro _; exact hq0
  · intro i _
    rcases hcases i with ⟨j, rfl⟩ | rfl
    · rw [qh_c]; exact (hqr 0 j).symm
    · rw [qh_l]; exact (hqp 0).symm
  · intro x
    rcases hall x with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨Fin.last l, qh_l.symm⟩)
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have : (Fin.castSucc j : Fin 2) = 0 := Fin.ext (by have := j.isLt; simp)
        rw [this]; exact Or.inr (Or.inr ⟨0, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨Fin.castSucc j, (qh_c j).symm⟩)
  · intro x y
    constructor
    · intro h
      refine ⟨hsrc x y h, ?_⟩
      have hx := hsrc x y h
      subst hx
      rcases hall y with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Fin.last l, qh_l.symm⟩
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact absurd ⟨_, h⟩ (hqnr (Fin.castSucc j))
        · exact absurd rfl h.1
      · exact ⟨Fin.castSucc j, (qh_c j).symm⟩
    · rintro ⟨rfl, i, rfl⟩
      rcases hcases i with ⟨j, rfl⟩ | rfl
      · rw [qh_c]; exact hr j
      · rw [qh_l]; exact hp
  · intro i i' hii
    rcases hcases i with ⟨j, rfl⟩ | rfl <;> rcases hcases i' with ⟨j', rfl⟩ | rfl
    · show I.v qk (U.a qk (qh _)) ≤ I.v qk (U.a qk (qh _))
      rw [qh_c, qh_c]; exact hrmono (Fin.castSucc_le_castSucc_iff.1 hii)
    · show I.v qk (U.a qk (qh _)) ≤ I.v qk (U.a qk (qh _))
      rw [qh_c, qh_l]; exact hW.2.2.2 (r j)
    · exact absurd hii (not_le.2 (Fin.castSucc_lt_last j'))
    · exact le_refl _
  · intro a b _
    exact le_refl _
