-- Prove2me | solution 1 for GlobalTheory.HalfIntChars.exists_unitary_rational_infType_subgroup_and_infType_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:21.797703+00:00
-- url     : https://prove2.me/submissions/08580c1a-9f48-4c8b-b8ae-de2b4e9f8d7f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Theorems.hex_9e.hex_01.Thm_GlobalTheory_HalfIntChars_hasInf_unique
import Theorems.hex_e3.hex_21.Thm_GlobalTheory_HalfIntChars_embPsi_inj
import Theorems.hex_30.hex_61.Thm_GlobalTheory_HalfIntChars_embPsi_ne_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Filter Topology
open GlobalTheory GlobalTheory.HalfIntChars
open Classical
namespace GlobalTheory.HalfIntChars
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R), (∃ G : Subgroup (HChar H.E), ∀ χ, χ ∈ G ↔ χ.IsUnitary ∧ ∃ a : R.Psi → ℚ, χ.HasInfQ (embPsi H) a) ∧ ∀ (χ : HChar H.E) (a b : R.Psi → ℚ), χ.HasInfQ (embPsi H) a → χ.HasInfQ (embPsi H) b → a = b := by
  intro R H
  refine ⟨⟨halfInt H, fun _ => Iff.rfl⟩, ?_⟩
  rintro χ a b ⟨n, hn, h⟩ ⟨n', hn', h'⟩
  obtain rfl := hasInf_unique _ (embPsi_inj H) (embPsi_ne_conj H) h h'
  funext i
  have := (hn i).symm.trans (hn' i)
  linarith
end GlobalTheory.HalfIntChars
