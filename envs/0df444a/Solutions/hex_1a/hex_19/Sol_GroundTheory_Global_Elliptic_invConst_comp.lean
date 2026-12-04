-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.invConst_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:07:38.084024+00:00
-- url     : https://prove2.me/submissions/6a3a72a1-a901-4e37-a3e8-57d3b423a34b

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
  {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    invConst (ψ.comp φ) = invConst ψ * invConst φ := by
  rw [← homConst_toHom, ← Isogeny.homComp_toHom, homConst_homComp, homConst_toHom, homConst_toHom]
end GroundTheory.Global.Elliptic
