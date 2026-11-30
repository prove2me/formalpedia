-- Prove2me | solution 1 for P2M_GlobalTheory_SS_MaxUnr_dvr_of_gen__06d775fae2ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:41:13.28642+00:00
-- url     : https://prove2.me/submissions/84ae8482-dd2c-48a6-854a-c4c7ae441f3a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_a6.hex_21.Thm_GlobalTheory_SS_MaxUnr_exists_stage
import Theorems.hex_17.hex_1b.Thm_GlobalTheory_SS_MaxUnr_irreducible_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type} [CommRing S] [IsDomain S] [Algebra V S] [FaithfulSMul V S]
    (hS : Algebra.adjoin V (Teich (Nat.card (ResidueField V)) S) = ⊤) :
    IsDiscreteValuationRing S := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, irreducible_of_gen hS hπ, fun {x} hx => ?_⟩
  obtain ⟨W, _, hs, -, -, -, hm, -⟩ := exists_stage hS {x}
  have hxW : x ∈ W := hs (by simp)
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hm
  have hi : Irreducible (algebraMap V W π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hm.symm
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨x, hxW⟩ : W))
    (fun h => hx (congrArg Subtype.val h)) hi
  exact ⟨n, by simpa using (hn.map W.val).symm⟩
end GlobalTheory.SS.MaxUnr
