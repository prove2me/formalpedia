-- Prove2me | solution 1 for GroundTheory.Global.existsUnique_adeleQuotient_char_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:11.376596+00:00
-- url     : https://prove2.me/submissions/5325bbf5-9ecb-48ad-8dea-5adffb730d4b

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_00.hex_e3.Thm_GroundTheory_Global_existsUnique_eq_adelicChar_mul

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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (χ : AddChar (AdeleQuotient K) Circle)
    (hχ : Continuous χ) :
    ∃! ξ : K, ∀ x : 𝔸[K],
      χ (QuotientAddGroup.mk x) = adelicChar K (algebraMap K 𝔸[K] ξ * x) :=
  existsUnique_eq_adelicChar_mul (χ.compAddMonoidHom (QuotientAddGroup.mk' _))
    (hχ.comp continuous_quot_mk) fun k => by
      show χ (QuotientAddGroup.mk (algebraMap K 𝔸[K] k)) = 1
      have hk : algebraMap K 𝔸[K] k ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
        RingHom.mem_range_self _ k
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hk, AddChar.map_zero_eq_one]
end GroundTheory.Global
