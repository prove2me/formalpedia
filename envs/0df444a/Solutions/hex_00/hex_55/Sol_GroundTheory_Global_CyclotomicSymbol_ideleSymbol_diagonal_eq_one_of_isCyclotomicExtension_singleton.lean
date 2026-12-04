-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.ideleSymbol_diagonal_eq_one_of_isCyclotomicExtension_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:01:26.56948+00:00
-- url     : https://prove2.me/submissions/e0be6c45-46c5-4d2b-bd4d-269e16719ecf

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Theorems.hex_d7.hex_e6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one
import Theorems.hex_11.hex_2d.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_eq_one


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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (m : ℕ)
    [IsCyclotomicExtension {m} K L] (a : Kˣ) : ideleSymbol K L (diagonal K a) = 1 :=
  ideleSymbol_diagonal_eq_one {m} a
end GroundTheory.Global.CyclotomicSymbol
