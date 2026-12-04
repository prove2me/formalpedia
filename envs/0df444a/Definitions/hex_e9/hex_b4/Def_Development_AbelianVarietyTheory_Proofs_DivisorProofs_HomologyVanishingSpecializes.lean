-- Prove2me | Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomologyVanishingSpecializes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomologyVanishingSpecializes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:59:52.977615+00:00
-- url     : https://prove2.me/theorems/e9b4d7ec-000e-5c9f-86a7-a6f3a5a2f338
-- title:
--   Homology Vanishing Specializes
-- statement:
--   Definitions and structural lemmas for Homology Vanishing Specializes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomologyVanishingSpecializes.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
set_option autoImplicit false
attribute [local instance] RingHom.ker_isPrime PrimeSpectrum.isPrime
noncomputable section
namespace GlobalTheory.FibreVanishGen
theorem primeCompl_ker_le {R : Type} [CommRing R] {κ : Type} [Field κ] (g : R →+* κ) :
    (RingHom.ker g).primeCompl ≤ Submonoid.comap g (IsUnit.submonoid κ) := by
  intro r hr
  rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
  exact isUnit_iff_ne_zero.2 fun h => (Ideal.mem_primeCompl_iff.1 hr) (RingHom.mem_ker.2 h)
def liftRes {R : Type} [CommRing R] {κ : Type} [Field κ] (g : R →+* κ) :
    (RingHom.ker g).ResidueField →+* κ :=
  Ideal.ResidueField.lift (RingHom.ker g) g le_rfl (primeCompl_ker_le g)
end GlobalTheory.FibreVanishGen


