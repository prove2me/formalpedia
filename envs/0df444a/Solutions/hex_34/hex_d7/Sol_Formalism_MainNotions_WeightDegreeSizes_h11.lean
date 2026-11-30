-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.h11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:09.345408+00:00
-- url     : https://prove2.me/submissions/58622c06-c0dc-400d-a273-820604e7206d

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_48.hex_18.Thm_Formalism_MainNotions_WeightDegreeSizes_mem_of_locSet
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
open NumberField IsDedekindDomain
variable {D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {L : SizeData₂ D} {Z : JumpSetsAlt.Prov D} {Y : LocF D} (T : TieIV Z Y) (hB : HeckeStableBlockSupport L T)
    {j : ℕ} (hj : j ∈ SizeData₂.lifts D) {w : D.what₂.places.Pl} (hw : D.what₂.muAt w ≠ D.what₂.mu0) {Jj : ℕ → ℕ}
    (hI : IndexOk L Z Y j Jj) (x : MtO D (D.what₂.muAt w) j)
    (hx : (x : D.what₂.MtL (D.what₂.muAt w) j) ∈ Idx.TjV D (D.what₂.muAt w) j) :
    T.phi j w ((((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ^ Jj (D.what₂.places.resChar w)) • x) ∈
      JumpSetsAlt.MDsub Z (D.what₂.places.resChar w) (T.lev j w) (Y.lam j) := by
  have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
  have hZ := (T.phi_Z j w x).1 hx
  have hN := T.phi_nabla j w x
  have key : (algebraMap (Z.O (D.what₂.places.resChar w)) (Z.Hk (D.what₂.places.resChar w) (T.lev j w))
      (((D.what₂.places.resChar w : ℕ) : Z.O (D.what₂.places.resChar w)) ^ Jj (D.what₂.places.resChar w))) • T.phi j w x ∈
        T.Z0 j w ⊓ JumpSetsAlt.MDsub Z (D.what₂.places.resChar w) (T.lev j w) (Y.lam j) := by
    apply mem_of_locSet
    intro mt _
    have h0 := (hI (D.what₂.places.resChar w) (T.lev j w) (T.Z0 j w) (T.saturated_base j w)
      (fun mt' _ h => hB j hj w hw mt' h) mt).1 (LocalizedModule.mk (T.phi j w x) 1) ⟨T.phi j w x, ⟨hZ, hN⟩, 1, rfl⟩
    rw [LocalizedModule.smul'_mk] at h0
    exact h0
  rw [T.phi_smul, map_pow, map_natCast]
  rw [algebraMap_smul] at key
  exact key.2
end Formalism.MainNotions.WeightDegreeSizes
