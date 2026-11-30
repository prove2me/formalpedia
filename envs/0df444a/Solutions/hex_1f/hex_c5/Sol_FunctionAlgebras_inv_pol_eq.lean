-- Prove2me | solution 1 for FunctionAlgebras.inv_pol_eq
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:23:21.485138+00:00
-- url     : https://prove2.me/submissions/08693679-6d69-44fc-8bf3-a56d4fc8705a

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Informal proof (Lau, Thm 2.9.2).
* `Q h ⊆ Inv (Pol Q) h`: every `f ∈ Pol Q n` preserves every `R ∈ Q h`.
* `Inv (Pol Q) h ⊆ Q h`: let `R ∈ Inv (Pol Q) h`. `R` is finite; list it as `r 0, …, r (m-1)`.
  Index the finite set `Fin m → A` by `e : Fin N ≃ (Fin m → A)` and let the columns be
  `col j = (i ↦ e i j)`. There are finitely many `N`-ary relations; let `φ` be the pp-formula
  `∃ y : Fin N → A, ⋀ {S y : S ∈ Q N, all col j ∈ S} ∧ ⋀_i x i = y (e⁻¹ (j ↦ r j i))`.
  Then `φ.toRel ∈ Q h`, and `φ.toRel = R`:
  - `r j₀ ∈ φ.toRel` with witness `y = col j₀`.
  - If `(x, y)` satisfies `φ`, then `f z = y (e⁻¹ z)` is in `Pol Q m`: for `S ∈ Q h'` and rows in
    `S`, the pullback `{w | (i ↦ w (e⁻¹ (j ↦ rows j i))) ∈ S}` is a one-atom pp-formula, so it is
    in `Q N`; it contains every column, hence `y`, which says `f` maps the rows into `S`. As `f`
    preserves `R`, `x = (i ↦ f (j ↦ r j i)) ∈ R`.
-/

section

universe u

open FunctionAlgebras

theorem solution {A : Type u} [Finite A] (Q : ∀ h : ℕ, Set (Set (Fin h → A)))
    (hQ : IsRelClone Q) : Inv (Pol Q) = Q := by
  funext h
  ext R
  constructor
  · intro hR
    classical
    let m := Nat.card R
    let eR : R ≃ Fin m := Finite.equivFin R
    let r : Fin m → Fin h → A := fun j => (eR.symm j).1
    let N := Nat.card (Fin m → A)
    let e : Fin N ≃ (Fin m → A) := (Finite.equivFin (Fin m → A)).symm
    let col : Fin m → Fin N → A := fun j i => e i j
    let T := {S : Set (Fin N → A) // S ∈ Q N ∧ ∀ j, col j ∈ S}
    let eT : T ≃ Fin (Nat.card T) := Finite.equivFin T
    let φ : PPFormula Q h :=
      { k := N, t := Nat.card T, ar := fun _ => N, rel := fun j => (eT.symm j).1,
        rel_mem := fun j => (eT.symm j).2.1, scope := fun _ i => Sum.inr i,
        e := h, eqL := fun i => Sum.inl i, eqR := fun i => Sum.inr (e.symm (fun j => r j i)) }
    have hφ : φ.toRel = R := by
      ext x
      constructor
      · rintro ⟨y, hy1, hy2⟩
        let f : (Fin m → A) → A := fun z => y (e.symm z)
        have hf : f ∈ Pol Q m := by
          intro h' S hS rows hrows
          let ψ : PPFormula Q N :=
            { k := 0, t := 1, ar := fun _ => h', rel := fun _ => S, rel_mem := fun _ => hS,
              scope := fun _ i => Sum.inl (e.symm (fun j => rows j i)), e := 0,
              eqL := Fin.elim0, eqR := Fin.elim0 }
          have hcol : ∀ j, col j ∈ ψ.toRel := by
            intro j
            refine ⟨Fin.elim0, fun _ => ?_, fun l => l.elim0⟩
            simpa [ψ, col] using hrows j
          have hyψ : y ∈ ψ.toRel := by
            have := hy1 (eT ⟨ψ.toRel, hQ N ψ, hcol⟩)
            simpa [φ] using this
          obtain ⟨_, h1, _⟩ := hyψ
          simpa [ψ, f] using h1 0
        have := hR m f hf r (fun j => (eR.symm j).2)
        convert this using 1
        funext i
        simpa [φ] using hy2 i
      · intro hx
        refine ⟨col (eR ⟨x, hx⟩), fun j => ?_, fun i => ?_⟩
        · simpa [φ] using (eT.symm j).2.2 (eR ⟨x, hx⟩)
        · simp [φ, col, r]
    rw [← hφ]
    exact hQ h φ
  · intro hR n f hf
    exact hf h R hR

end
