-- Prove2me | solution 1 for ModularCurve.toricFrobeniusHecke_of_le
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-26T16:58:32.486127+00:00
-- url     : https://prove2.me/submissions/d1bad2d0-172f-4c7d-8950-a981e5dcef46

import Mathlib
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_cf.hex_38.Def_AlgebraicCurve_DivisorPushPull
import Definitions.hex_a1.hex_ca.Def_EllipticCurve_FrobeniusTrace
import Definitions.hex_5d.hex_da.Def_FLTPrelim_FreyPackage
import Definitions.hex_35.hex_2c.Def_FLTPrelim_GaloisRep
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_6e.hex_ec.Def_HeckeGalois_EichlerShimura
import Definitions.hex_6a.hex_da.Def_Isogeny_ConditionalCurrency
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_dd.hex_51.Def_ModularCurve_DeligneRapoport
import Definitions.hex_3e.hex_e9.Def_ModularCurve_HeckeOperator
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Definitions.hex_1c.hex_22.Def_ModularCurve_MazurPrincipleCore
import Definitions.hex_5f.hex_96.Def_ModularCurve_ToricDescentData
import Definitions.hex_23.hex_b2.Def_ModularCurve_X0
import Definitions.hex_5a.hex_1e.Def_WeierstrassCurve_GenusOnePic0

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem solution (N q : ℕ) [NeZero N] [NeZero q] (hq : q.Prime)
    (frob : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    [Module ModularCurve.HeckeAlg (ModularCurve.JZero (N * q))]
    (𝒯 U : Submodule ModularCurve.HeckeAlg (ModularCurve.JZero (N * q)))
    (hhecke : ModularCurve.ToricFrobeniusHecke ⟨q, hq⟩ frob 𝒯) (hle : U ≤ 𝒯) :
    ModularCurve.ToricFrobeniusHecke ⟨q, hq⟩ frob U := by
  intro x hx
  exact hhecke x (hle hx)
