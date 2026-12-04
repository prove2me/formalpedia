-- Prove2me | solution 1 for GlobalTheory.LFun.SatCompare.exists_fun_of_isSubquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:39.611812+00:00
-- url     : https://prove2.me/submissions/87d527a7-2939-419f-941f-c69b14d3e287

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvaluesStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectorsStatement
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPointsStatement
import Definitions.hex_9b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentFiniteOfTriangularSignedIndicatorsStatement
import Definitions.hex_81.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomialStatement
import Definitions.hex_55.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCosetStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCosetStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitaryStatement
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEqStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_f0.hex_f0.Thm_GlobalTheory_LocGL_map_fixed_of_surjective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCompare
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp NumberField IsDedekindDomain
variable {G M V : Type} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T1Space M] [AddCommGroup V] [Module ℂ V] (P : LeviDatum G M) (χ : M →* ℂˣ) {K : Subgroup G}
namespace GlobalTheory.LFun.SatCompare
theorem _root_.solution (hK : IsCompact (K : Set G)) (hc : IsCommensurated K) {π : Representation ℂ G V}
    (h : IsSubquot π (P.nInd (charRep χ))) {x : V} (hx : x ∈ fixed π K) (h0 : x ≠ 0) :
    ∃ φ : G → ℂ, φ ≠ 0 ∧ (∀ (b : P.Q) g, ∀ k ∈ K, φ (b * g * k) = (P.deltaHalf b : ℂ) * χ (P.p b) * φ g) ∧
      ∀ f ∈ Hecke ℂ K, ∀ c : ℂ, heckeVec (rightReg ℂ G ℂ) K f φ = c • φ → heckeVec π K f x = c • x := by
  obtain ⟨S, p, hp⟩ := h
  have hS : IsSmooth S.toRepresentation := fun v => by
    refine (congrArg IsOpen ?_).mpr (P.nInd_isSmooth (charRep χ) v.1)
    ext g
    exact Subtype.ext_iff
  rw [← GlobalTheory.LocGL.map_fixed_of_surjective hS hK hp] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  let ι : S.toSubmodule →ₗ[ℂ] (G → ℂ) := (Submodule.subtype _).comp ((Submodule.subtype _).comp S.toSubmodule.subtype)
  have hι : Function.Injective ι := fun a b e => Subtype.ext (Subtype.ext (Subtype.ext e))
  refine ⟨ι y, fun e => h0 ?_, fun b g k hk => ?_, fun f hf c e => ?_⟩
  · rw [hι (e.trans (map_zero ι).symm), map_zero]
  · have h1 : ι y (b * g * k) = ι y (b * g) := congrFun (congrArg ι (mem_fixed.1 hy k hk)) (b * g)
    rw [h1]
    exact (LeviDatum.IndSpace.law P y.1 b g).trans (by rw [charRep_apply, smul_eq_mul, ← mul_assoc]; rfl)
  · rw [← map_heckeVec (ρ := S.toRepresentation) hc hf ι (fun _ _ => rfl), ← map_smul] at e
    rw [← map_heckeVec (ρ := S.toRepresentation) hc hf p.toLinearMap (fun g v => p.isIntertwining _ _ g v), hι e,
      map_smul]
end GlobalTheory.LFun.SatCompare
