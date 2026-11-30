-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isIntegral_star_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:45.816963+00:00
-- url     : https://prove2.me/submissions/df90c6cb-4fa0-4a60-bc92-115bc7d0ebef

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {a b : K}
    {x : QuadraticAlgebra K a b} (hx : IsIntegral O x) : IsIntegral O (star x) := by
  let f : QuadraticAlgebra K a b →ₐ[O] QuadraticAlgebra K a b :=
    { starRingEnd (QuadraticAlgebra K a b) with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply O K (QuadraticAlgebra K a b)]
        ext <;> simp [starRingEnd_apply] }
  exact hx.map f
end UpperTheory.V.Z.Sym.Loc
