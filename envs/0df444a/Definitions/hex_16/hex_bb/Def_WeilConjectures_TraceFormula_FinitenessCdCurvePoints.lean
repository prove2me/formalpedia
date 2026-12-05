-- Prove2me | Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurvePoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.388165+00:00
-- url     : https://prove2.me/theorems/16bb0ad3-f666-5b6b-b6e3-bbf30ef8b931
-- title:
--   Points of a curve over a field
-- statement:
--   For $X$ integral and smooth of relative dimension 1 over $k$: every point is closed or the generic point (`isClosed_or_eq_genericPoint`), and residue fields at closed points are separably closed when $k$ is algebraically closed (`isSepClosed_residueField`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points of a curve over a field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

include c in

theorem isClosed_or_eq_genericPoint (x : X) : IsClosed ({x} : Set X) ∨ x = genericPoint X := by
  by_cases hx : x = genericPoint X
  · exact Or.inr hx
  left
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hxU : x ∈ U := hxy.mem_open U.isOpen hyU
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have := isDedekindDomain_affine c hU
  have hfx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf _
  have hfy : hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) = y := hU.fromSpec_primeIdealOf _
  have hind : IsInducing hU.fromSpec := hU.fromSpec.isOpenEmbedding.isInducing
  have hsp : hU.primeIdealOf ⟨x, hxU⟩ ⤳ hU.primeIdealOf ⟨y, hyU⟩ := by
    refine hind.specializes_iff.mp ?_
    rw [hfx, hfy]
    exact hxy
  have hle : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ≤ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr hsp
  have hne : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ≠ ⊥ := by
    intro hbot
    apply hx
    have hU' : (U : Set X) ⊆ closure {x} := by
      intro z hz
      have hfz : hU.fromSpec (hU.primeIdealOf ⟨z, hz⟩) = z := hU.fromSpec_primeIdealOf _
      have h1 : hU.primeIdealOf ⟨x, hxU⟩ ⤳ hU.primeIdealOf ⟨z, hz⟩ :=
        (PrimeSpectrum.le_iff_specializes _ _).mp (by
          change (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ≤ _
          rw [hbot]
          exact bot_le)
      have h2 := h1.map hU.fromSpec.continuous
      rw [hfx, hfz] at h2
      exact specializes_iff_mem_closure.mp h2
    have hgen : IsGenericPoint x (⊤ : Set X) := by
      change closure {x} = ⊤
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (U.isOpen.dense ⟨y, hyU⟩).closure_eq]
      exact closure_minimal hU' isClosed_closure
    exact hgen.eq (genericPoint_spec X)
  have hmax : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance hne
  have heq : hU.primeIdealOf ⟨x, hxU⟩ = hU.primeIdealOf ⟨y, hyU⟩ :=
    PrimeSpectrum.ext (hmax.eq_of_le (hU.primeIdealOf ⟨y, hyU⟩).isPrime.ne_top hle)
  rw [← hfy, ← heq, hfx]
  rfl

include c in

theorem isSepClosed_residueField [IsAlgClosed k] (x : X) (hx : IsClosed ({x} : Set X)) :
    IsSepClosed (X.residueField x) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsAlgClosed (X.residueField x) :=
    IsAlgClosed.of_ringEquiv k _ (residueFieldIsoBase c x hx).commRingCatIsoToRingEquiv.symm
  infer_instance

end WeilConjectures.TraceFormula.Finiteness


