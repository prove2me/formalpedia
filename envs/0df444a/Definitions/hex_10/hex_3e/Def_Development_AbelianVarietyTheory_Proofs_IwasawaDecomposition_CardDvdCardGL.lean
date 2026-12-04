-- Prove2me | Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:19:04.66016+00:00
-- url     : https://prove2.me/theorems/103e716a-fde4-5580-81b8-c38aa319eef7
-- title:
--   Card Dvd Card GL
-- statement:
--   Definitions and structural lemmas for Card Dvd Card GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardDvdCardGL.lean

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.MainNotions Formalism.L2.Col
open scoped TensorProduct
namespace GlobalTheory.Mem.DuInt
section Lat
variable {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
def resHom (N : Submodule (𝓞 E) V) : autLat (E := E) N →* Module.End (𝓞 E) N where
  toFun γ := ((γ.1 : V →ₗ[E] V).restrictScalars (𝓞 E)).restrict fun _ hx => autLat_apply γ.2 hx
  map_one' := by ext x; rfl
  map_mul' a b := by ext x; rfl
end Lat
end GlobalTheory.Mem.DuInt


