-- Prove2me | Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:49:12.740402+00:00
-- url     : https://prove2.me/theorems/0d3bdc53-69b3-5818-8a34-74a60a9ca5ef
-- title:
--   Exists Appell Humbert Factor
-- statement:
--   Definitions and structural lemmas for Exists Appell Humbert Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertFactor.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_64.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertExistsLineBundlePosDefHermitianStatement
import Definitions.hex_df.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitianStatement
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorImFormIntegralOnLatticeStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AHBundle
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
theorem mem_of_ex_eq {L L' : LB A.left} (u : HolUnif A L g) (u' : HolUnif A L' g) (hex : u'.ex = u.ex)
    {z : Fin g → ℂ} (hz : z ∈ u.Λ) : z ∈ u'.Λ := by
  rw [← u'.ker, hex, u.ker]; exact hz
end GlobalTheory.AHBundle


