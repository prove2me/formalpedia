-- Prove2me | solution 1 for PNPMission.psi_distinct
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:25.734639+00:00
-- url     : https://prove2.me/submissions/f49cd70f-e481-40dd-a0b6-5a5874959387

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem lift_ne {V : Type*} {m : ℕ} (l l' : V × Bool) (hne : l.1 ≠ l'.1) :
    (liftLit (m := m) l).1 ≠ (liftLit (m := m) l').1 := by
  intro h
  have h1 : (Sum.inl l.1 : Target V m) = Sum.inl l'.1 := h
  exact hne (Sum.inl.inj h1)

private theorem fresh_ne {V : Type*} {m : ℕ} (i : Fin m) {j k : Fin 3} (hjk : j ≠ k) (s t : Bool) :
    (freshLit (V := V) m i j s).1 ≠ (freshLit (V := V) m i k t).1 := by
  intro h
  have h1 : (Sum.inr (i, j) : Target V m) = Sum.inr (i, k) := h
  exact hjk (congrArg Prod.snd (Sum.inr.inj h1))

private theorem fresh_ne_lift' {V : Type*} {m : ℕ} (i : Fin m) (j : Fin 3) (s : Bool) (l : V × Bool) :
    (freshLit (V := V) m i j s).1 ≠ (liftLit (m := m) l).1 := by
  intro h
  have h1 : (Sum.inr (i, j) : Target V m) = Sum.inl l.1 := h
  cases h1

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ psiBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  obtain ⟨hxy, -, hyz⟩ := hΦ i
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hab := fresh_ne (V := V) i h01 (sg i 0) (sg i 1)
  have hax := fresh_ne_lift' i 0 (sg i 0) (Φ i).1
  have hay := fresh_ne_lift' i 0 (sg i 0) (Φ i).2.1
  have hby := fresh_ne_lift' i 1 (sg i 1) (Φ i).2.1
  have hbz := fresh_ne_lift' i 1 (sg i 1) (Φ i).2.2
  have hxy' := lift_ne (m := m) (Φ i).1 (Φ i).2.1 hxy
  have hyz' := lift_ne (m := m) (Φ i).2.1 (Φ i).2.2 hyz
  simp only [psiBlock, satGadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨hxy', hax.symm, hay.symm⟩
  · exact ⟨hay.symm, hby.symm, hab⟩
  · exact ⟨hyz'.symm, hbz.symm, hby.symm⟩
