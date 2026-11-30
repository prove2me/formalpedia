-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.IsLoc.not_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:24:59.975872+00:00
-- url     : https://prove2.me/submissions/c2a13c96-5f7f-43f5-bb2c-da217133557a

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
namespace UpperTheory.V.Z.Sym.Loc
namespace IsLoc
theorem _root_.solution (L : IsLoc O Δ) {p : O} (hp : Irreducible p) : ¬ EvenVal O (algebraMap O K p) := by
  haveI := L.frac
  rintro ⟨u, s, hs, he⟩
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := O) s
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyK : algebraMap O K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hs
  have key : p * y ^ 2 = (u : O) * x ^ 2 := by
    apply IsFractionRing.injective O K
    simp only [map_mul, map_pow]
    rw [he]
    field_simp
  obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hp
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hp
  have e2 : ((w ^ 2 : Oˣ) : O) * p ^ (2 * n + 1) = ((u * v ^ 2 : Oˣ) : O) * p ^ (2 * m) := by
    push_cast
    linear_combination key
  have := IsDiscreteValuationRing.unit_mul_pow_congr_pow hp hp _ _ _ _ e2
  omega
end IsLoc
end UpperTheory.V.Z.Sym.Loc
