-- Prove2me | Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:13:29.810962+00:00
-- url     : https://prove2.me/theorems/5ada061d-b5e0-465f-b52d-ffc501c80ba9
-- title:
--   Mem Riemann Roch Space Iff Regular At Everywhere
-- statement:
--   Definitions and structural lemmas for Mem Riemann Roch Space Iff Regular At Everywhere, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemRiemannRochSpaceIffRegularAtEverywhere.lean

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FrameCoefficientData
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_ac.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEqZpowMulUnit
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.NonGenericCompare
section Place
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [StarRing E]
variable (o : Type) [CommRing o] [Algebra o F] [Algebra o E]
structure SamePlace (L : LocE F E) : Prop where
  int_iff : ∀ x : F, x ∈ 𝒪[F] ↔ ∃ a : o, algebraMap o F a = x
  star_eq : ∀ x : E, star x = L.cj x
variable {o}
theorem SamePlace.mem_O [IsScalarTower o F E] {L : LocE F E} (h : SamePlace o L) (x : E) :
    x ∈ MaxOrd o E ↔ x ∈ L.O := by
  rw [L.O_def, mem_integralClosure_iff]
  letI : Algebra o 𝒪[F] :=
    ((algebraMap o F).codRestrict 𝒪[F] fun a => (h.int_iff _).2 ⟨a, rfl⟩).toAlgebra
  haveI : IsScalarTower o 𝒪[F] E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply o F E]; rfl
  haveI : Algebra.IsIntegral o 𝒪[F] := ⟨fun y => by
    obtain ⟨a, ha⟩ := (h.int_iff y).1 y.2
    have : y = algebraMap o 𝒪[F] a := Subtype.ext ha.symm
    rw [this]; exact isIntegral_algebraMap⟩
  exact ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans x hx⟩
end Place
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] [StarRing E]
variable {o : Type} [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [Algebra o F]
  [IsFractionRing o F] [Algebra o E] [IsScalarTower o F E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
structure Match (P : LocNG.FPair H r) (D : Data o F E V r) : Prop where
  place : SamePlace o M.L
  h_eq : ∀ x y, D.h x y = H.h x y
  ψ_eq : ∀ x, (D.ψ x : ℂ) = M.L.psi0 x
  θ_eq : D.θ = LocNG.theta M
  f_eq : D.A.f = P.A.f
  f'_eq : D.B.f = P.B.f
  y_eq : D.A.y = P.A.es
  y'_eq : D.B.y = P.B.es
  T_eq : D.A.T = P.A.T
  T'_eq : D.B.T = P.B.T
namespace Match
variable {P : LocNG.FPair H r} {D : Data o F E V r} {S : Frames M.L r k}
variable (m : Match P D) (c : Coord P S)
def lat (Λ : Submodule (MaxOrd o E) V) : Submodule M.L.O S.V where
  carrier := {y | c.e.symm y ∈ Λ}
  add_mem' := fun {a b} ha hb => by
    simpa only [Set.mem_setOf_eq, map_add] using Λ.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := fun s a ha => by
    have := Λ.smul_mem ⟨s, (m.place.mem_O _).2 s.2⟩ ha
    change c.e.symm ((s : E) • a) ∈ Λ
    rw [map_smul]; exact this
def unlat (Λ : Submodule M.L.O S.V) : Submodule (MaxOrd o E) V where
  carrier := {y | c.e y ∈ Λ}
  add_mem' := fun {a b} ha hb => by
    simpa only [Set.mem_setOf_eq, map_add] using Λ.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := fun s a ha => by
    have := Λ.smul_mem ⟨s, (m.place.mem_O _).1 s.2⟩ ha
    change c.e ((s : E) • a) ∈ Λ
    rw [map_smul]; exact this
def dat (d : D.InnerDatum) : S.Datum :=
  (m.lat c d.L, m.lat c d.L', {p | (c.e.symm p.1, c.e.symm p.2) ∈ d.Γ})
include m
end Match
end GlobalTheory.NonGenericCompare


