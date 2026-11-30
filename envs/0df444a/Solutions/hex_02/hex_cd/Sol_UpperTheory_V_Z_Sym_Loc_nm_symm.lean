-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.nm_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:02.371135+00:00
-- url     : https://prove2.me/submissions/3958df0f-0ed8-4029-b66c-0f588d3824c2

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {x y : K} (hx : x ≠ 0) (h2 : (2 : K) ≠ 0) (h : ∃ a b : K, a ^ 2 - x * b ^ 2 = y) (hy : y ≠ 0) : ∃ a b : K, a ^ 2 - y * b ^ 2 = x := by
  obtain ⟨a, b, hab⟩ := h
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      rintro rfl
      apply hy
      rw [← hab]
      ring
    refine ⟨(x + 1) / 2, (x - 1) / (2 * a), ?_⟩
    rw [← hab]
    field_simp
    ring
  · refine ⟨a / b, 1 / b, ?_⟩
    rw [← hab]
    field_simp
    ring
end UpperTheory.V.Z.Sym.Loc
