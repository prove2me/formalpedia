-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.compactH_two_preserves_torsion_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:03.594465+00:00
-- url     : https://prove2.me/submissions/7e08d212-e9d4-4191-8695-49ba56ee8b0b

import Mathlib
import Theorems.hex_72.hex_b1.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_two_surjective_of_torsion_epi

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.compactH_two_preserves_torsion_cokernel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim U ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)

namespace WeilConjectures.CurveTrace.Nonreduced

include p hDim hn in

/-- $H^2_c$ preserves cokernels of maps between $n$-torsion sheaves on a curve -/
theorem _root_.solution
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G)
    (hNF : n • 𝟙 F = 0) (hNG : n • 𝟙 G = 0) :
    PreservesColimit (parallelPair u 0) (compactH j 2) := by
  let H := compactH j 2
  let π := cokernel.π u
  let k := kernel.lift π u (cokernel.condition u)
  have hS : (ShortComplex.mk u π (cokernel.condition u)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)
  have : Epi k := hS.epi_kernelLift
  have hsK := compactH_two_surjective_of_torsion_epi j p hDim n hn k hNF
  have hsC := compactH_two_surjective_of_torsion_epi j p hDim n hn π hNG
  have hseq : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  have := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hseq.map_of_exact (shriek j)
  have hzero : H.map u ≫ H.map π = 0 := by
    rw [← H.map_comp, cokernel.condition, H.map_zero]
  let S := ShortComplex.mk (H.map u) (H.map π) hzero
  have hExact : S.Exact := (ShortComplex.ab_exact_iff S).2 (by
    intro x hx
    have hx' : x ∈ (Sheaf.H.map ((shriek j).map π) 2).ker := hx
    have hRange := map_f_range hs' 2
    change (Sheaf.H.map ((shriek j).map (kernel.ι π)) 2).range =
      (Sheaf.H.map ((shriek j).map π) 2).ker at hRange
    rw [← hRange] at hx'
    obtain ⟨y, hy⟩ := hx'
    obtain ⟨z, rfl⟩ := hsK y
    refine ⟨z, ?_⟩
    change H.map u z = x
    have hk : k ≫ kernel.ι π = u := kernel.lift_ι _ _ _
    rw [← hk, H.map_comp, ConcreteCategory.comp_apply]
    exact hy)
  have : Epi S.g := (AddCommGrpCat.epi_iff_surjective _).2 hsC
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel u)
  exact (isColimitMapCoconeCoforkEquiv' H (cokernel.condition u)).symm hExact.gIsCokernel

end WeilConjectures.CurveTrace.Nonreduced
end

end
