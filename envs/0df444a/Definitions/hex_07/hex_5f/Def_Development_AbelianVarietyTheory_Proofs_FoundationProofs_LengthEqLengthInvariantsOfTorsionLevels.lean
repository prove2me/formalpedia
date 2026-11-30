-- Prove2me | Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:50.152991+00:00
-- url     : https://prove2.me/theorems/075f7fd2-19fa-4ed4-8008-873967176aed
-- title:
--   Length Eq Length Invariants Of Torsion Levels
-- statement:
--   Definitions and structural lemmas for Length Eq Length Invariants Of Torsion Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LengthEqLengthInvariantsOfTorsionLevels.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecompositionGroupMulEquivLocalGaloisCyclotomicStatement
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowNStatement
import Definitions.hex_59.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntLengthEqOfCardQuotientEqCardSubmoduleStatement
import Definitions.hex_e6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTorsionFreeOfCardQuotientPowStatement
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoboundaryOfSubsingletonContCohomologyThreStatement
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquivStatement
import Definitions.hex_4a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundaryStatement
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleConditionStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisibleStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sha1TorsionLevelFiltrationStatement
import Definitions.hex_6b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCardCokerKerPadicModPowStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_1e.hex_45.Thm_GlobalTheory_PadicCocycleLift_continuous_toZModPow
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_Published_PoitouTate_continuous_toZModPow
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
namespace GlobalTheory.TateLimit
section Core
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
abbrev lpow (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] (r : ℕ) :
    Submodule ℤ_[l] X :=
  LinearMap.range (LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ r))
def reduceTwoCocyclesModPrimePow (ρ : Representation ℤ_[l] Γ ℤ_[l]) (r : ℕ)
    (ρr : Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ g x, PadicInt.toZModPow r (ρ g x) = ρr g (PadicInt.toZModPow r x)) :
    Z2 ρ →ₛₗ[(PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r))] Z2 ρr where
  toFun z := ⟨fun p => PadicInt.toZModPow r (z.1 p),
    GlobalTheory.Published.PoitouTate.continuous_toZModPow.comp z.2.1, fun g h' k => by
      simp only [← h, ← map_sub, ← map_add, z.2.2 g h' k, map_zero]⟩
  map_add' z z' := Subtype.ext (funext fun p => map_add _ _ _)
  map_smul' c z := Subtype.ext (funext fun p => map_mul _ _ _)
def reduceH2ModPrimePow (ρ : Representation ℤ_[l] Γ ℤ_[l]) (r : ℕ)
    (ρr : Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ g x, PadicInt.toZModPow r (ρ g x) = ρr g (PadicInt.toZModPow r x)) :
    H2 ρ →+ H2 ρr :=
  (Submodule.mapQ _ _ (reduceTwoCocyclesModPrimePow ρ r ρr h) fun z hz => by
    obtain ⟨c, hc, hcf⟩ := (separated_dvr_second_cohomology_mem ρ _).1 hz
    refine (separated_dvr_second_cohomology_mem _ _).2 ⟨fun g => PadicInt.toZModPow r (c g),
      GlobalTheory.Published.PoitouTate.continuous_toZModPow.comp hc, ?_⟩
    funext p
    have e := congrFun hcf p
    simp only [Submodule.coe_subtype] at e
    change _ = PadicInt.toZModPow r (z.1 p)
    rw [← e]
    simp [d1, h]).toAddMonoidHom
end Core
section Twist
variable {l : ℕ} [Fact l.Prime]
def redChar {Γ : Type} [Group Γ] (ψ : Γ →* ℤ_[l]ˣ) (r : ℕ) : Γ →* (ZMod (l ^ r))ˣ :=
  (Units.map (PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r)).toMonoidHom).comp ψ
local instance neZero_prime_pow (r : ℕ) : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
local instance finite_tdual (r : ℕ) : Finite (TDual (ZMod (l ^ r)) (ZMod (l ^ r))) := DFunLike.finite _
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
theorem continuous_chi (D : LData F Ω l) (n : ℤ) :
    Continuous fun g => (((D.chi ^ n) g : ℤ_[l]ˣ) : ℤ_[l]) := by
  have hc : Continuous D.chi := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    have : (D.chi ∘ QuotientGroup.mk : G F Ω → _) = cycZ F Ω l := by rw [← D.hchi]; rfl
    rw [this]; exact continuous_cycZ F Ω l
  exact Units.continuous_val.comp (hc.zpow n)
abbrev zr (D : LData F Ω l) (n : ℤ) (r : ℕ) :
    Representation (ZMod (l ^ r)) (GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))) (ZMod (l ^ r)) :=
  charRep (redChar (D.chi ^ n) r)
theorem contAction_zr (D : LData F Ω l) (n : ℤ) (r : ℕ) : ContAction (zr D n r) :=
  ((GlobalTheory.Published.PoitouTate.continuous_toZModPow.comp (continuous_chi D n)).comp continuous_fst).mul
    continuous_snd
omit [IsAlgClosure F Ω] in
theorem red_zlTw (D : LData F Ω l) (n : ℤ) (r : ℕ) (g) (x : ℤ_[l]) :
    PadicInt.toZModPow r (zlTw D n g x) = zr D n r g (PadicInt.toZModPow r x) := map_mul _ _ _
abbrev zd (D : LData F Ω l) (n : ℤ) (r : ℕ) := twDual (redChar D.chi r) (zr D n r)
abbrev redLoc (D : LData F Ω l) (n : ℤ) (v : D.S) (r : ℕ) :=
  reduceH2ModPrimePow ((zlTw D n).comp (locFam D.S D.A v)) r ((zr D n r).comp (locFam D.S D.A v))
    fun g x => red_zlTw D n r (locFam D.S D.A v g) x
end Twist
section Global
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
attribute [local instance] neZero_prime_pow finite_tdual
variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (D : LData F Ω l) (e : ℤ)
  (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  (hN : ∀ r, 0 < r → ∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r)
    (contAction_zr D (e + 1) r))
  (hS : ∀ r, 0 < r → ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r))
  (h3 : Subsingleton (Hn (zr D (e + 1) 1) 3))
abbrev redGl (r : ℕ) := reduceH2ModPrimePow (zlTw D (e + 1)) r (zr D (e + 1) r) (red_zlTw D (e + 1) r)
def redPi (r : ℕ) : (∀ v : D.S, H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v))) →+
    ∀ v : D.S, H2 ((zr D (e + 1) r).comp (locFam D.S D.A v)) :=
  AddMonoidHom.pi fun v => (redLoc D (e + 1) v r).comp (Pi.evalAddMonoidHom _ v)
end Global
end GlobalTheory.TateLimit


