-- Prove2me | solution 1 for FuchsThesis.Fidelity.eq_3_28
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:26:56.278646+00:00
-- url     : https://prove2.me/submissions/d7024881-aace-4f19-b121-e325eca2716d

import Theorems.hex_0e.hex_5a.Thm_FuchsThesis_Fidelity_eq_3_65
import Theorems.hex_58.hex_04.Thm_FuchsThesis_Fidelity_attaining_basis

open Matrix
open scoped MatrixOrder ComplexOrder
open WildeQIT FuchsVdGraaf

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : IsDensityOperator ρ0) (h1 : IsDensityOperator ρ1) :
    qBhattacharyya ρ0 ρ1 = (Matrix.trace (CFC.sqrt (CFC.sqrt ρ1 * ρ0 * CFC.sqrt ρ1))).re ∧
    ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ), IsPOVM E ∧
      bhattacharyya (outcomeDist ρ0 E) (outcomeDist ρ1 E) =
        (Matrix.trace (CFC.sqrt (CFC.sqrt ρ1 * ρ0 * CFC.sqrt ρ1))).re := by
  obtain ⟨U, _, _, htrace, hbound⟩ := FuchsThesis.Fidelity.eq_3_65 ρ0 ρ1 h0 h1
  obtain ⟨e, _, _, hE, heq⟩ := FuchsThesis.Fidelity.attaining_basis ρ0 ρ1 h0 h1
  let E := fun b => vecMulVec (e b) (star (e b))
  refine ⟨?_, Fintype.card n, E, hE, heq⟩
  unfold qBhattacharyya
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨Fintype.card n, E, hE, heq.symm⟩
  · rintro x ⟨m, M, hM, rfl⟩
    exact htrace.ge.trans (hbound m M hM)
