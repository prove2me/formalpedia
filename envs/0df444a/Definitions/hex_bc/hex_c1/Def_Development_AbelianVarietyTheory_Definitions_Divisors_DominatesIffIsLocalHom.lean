-- Prove2me | Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:44:08.489632+00:00
-- url     : https://prove2.me/theorems/bcc1e30f-fd50-5a48-a491-4899a4a0cd8e
-- title:
--   Dominates Iff Is Local Hom
-- statement:
--   Definitions and structural lemmas for Dominates Iff Is Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
namespace GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace PolyTower
variable (R : Subring K) [IsLocalRing R] (r : ℕ)
def origin : Ideal (MvPolynomial (Fin r) R) :=
  (IsLocalRing.maximalIdeal R).comap MvPolynomial.constantCoeff
instance : (origin R r).IsPrime := Ideal.comap_isPrime _ _
def topRing : Subring (FractionRing (MvPolynomial (Fin r) R)) :=
  (Localization.subalgebra.ofField (FractionRing (MvPolynomial (Fin r) R))
    (origin R r).primeCompl (origin R r).primeCompl_le_nonZeroDivisors).toSubring
instance : Algebra (MvPolynomial (Fin r) R) (topRing R r) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin r) R)
    (Localization.subalgebra.ofField (FractionRing (MvPolynomial (Fin r) R))
      (origin R r).primeCompl (origin R r).primeCompl_le_nonZeroDivisors))
instance : IsLocalization.AtPrime (topRing R r) (origin R r) :=
  Localization.subalgebra.isLocalization_ofField (FractionRing (MvPolynomial (Fin r) R))
    (origin R r).primeCompl (origin R r).primeCompl_le_nonZeroDivisors
def incl : R →+* topRing R r := (algebraMap (MvPolynomial (Fin r) R) (topRing R r)).comp MvPolynomial.C
def coord (i : Fin r) : topRing R r := algebraMap (MvPolynomial (Fin r) R) (topRing R r) (MvPolynomial.X i)
theorem unit_const (y : (origin R r).primeCompl) :
    IsUnit (MvPolynomial.constantCoeff (y : MvPolynomial (Fin r) R)) := by
  by_contra h
  exact y.2 h
def sect : topRing R r →+* R := IsLocalization.lift (S := topRing R r) (unit_const R r)
end PolyTower
example (R : Subring K) : RatRes (RingHom.id K) R :=
  fun r _ => ⟨r, by rw [RingHom.id_apply, sub_self]; exact ⟨R.zero_mem, Or.inl rfl⟩⟩
end GlobalTheory.FieldPair


