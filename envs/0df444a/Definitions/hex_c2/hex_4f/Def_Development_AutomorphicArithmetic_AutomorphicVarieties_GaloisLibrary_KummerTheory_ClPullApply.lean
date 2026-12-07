-- Prove2me | Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:49.965162+00:00
-- url     : https://prove2.me/theorems/c24f12e0-c77e-58ab-916f-7acfca3f180d
-- title:
--   Cl Pull Apply
-- statement:
--   Definitions and structural lemmas for Cl Pull Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/ClPullApply.lean

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base
namespace UpperTheory.V.Kum
def artCl (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] : G K Ω →* ClassGroup (𝓞 K) :=
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  (GroundTheory.Global.hilbertClassFieldArtinEquiv K Ω).symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom _)
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {U : Subgroup (G F Ω)}
def artU (hU : U ≤ galOf F K Ω) : U →* ClassGroup (𝓞 K) := (artCl K Ω).comp (toGal K hU)
def clPull (hU : U ≤ galOf F K Ω) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    (ClassGroup (𝓞 K) → M) →ₗ[R] (U → M) :=
  LinearMap.funLeft R M (artU K hU)
end UpperTheory.V.Kum
end


