-- Prove2me | Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:34.590818+00:00
-- url     : https://prove2.me/theorems/e3471dff-640c-4a88-a658-c71d71eb2d58
-- title:
--   Is Local Hom
-- statement:
--   Definitions and structural lemmas for Is Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/IsLocalHom.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
namespace UpperTheory.V.CA
structure IsCL (O R : Type) [CommRing O] [CommRing R] [Algebra O R] [IsLocalRing R] : Prop where
  noeth : IsNoetherianRing R
  complete : IsAdicComplete (maximalIdeal R) R
  isLocalHom : IsLocalHom (algebraMap O R)
  res_fin : Module.Finite O (ResidueField R)
section Cpl
variable {C : Type} [CommRing C] (x : Ideal C) [x.IsPrime]
abbrev Cpl : Type := AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)
def toCpl : C →+* Cpl x :=
  (algebraMap (Localization.AtPrime x) (Cpl x)).comp (algebraMap C (Localization.AtPrime x))
def dimAt (I : Ideal C) : WithBot ℕ∞ :=
  ringKrullDim (Localization.AtPrime x ⧸ I.map (algebraMap C (Localization.AtPrime x)))
end Cpl
structure IsCplAt {C : Type} [CommRing C] (x : Ideal C) (R : Type) [CommRing R] [Algebra C R] [IsLocalRing R] :
    Prop where
  noeth : IsNoetherianRing R
  complete : IsAdicComplete (maximalIdeal R) R
  comap_pow : ∀ n : ℕ, (maximalIdeal R ^ n).comap (algebraMap C R) = x ^ n
  dense : ∀ (n : ℕ) (r : R), ∃ c : C, r - algebraMap C R c ∈ maximalIdeal R ^ n
end UpperTheory.V.CA


