-- Prove2me | Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:32:58.906877+00:00
-- url     : https://prove2.me/theorems/aac3ea6e-d3a9-5d30-bdaf-a04123be3c07
-- title:
--   Exists Tied Choice Of Reads
-- statement:
--   Definitions and structural lemmas for Exists Tied Choice Of Reads, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8b.hex_aa.Thm_Formalism_MainNotions_twistedAt_conj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_23.hex_8c.Thm_GlobalTheory_TwistChoice_ReadsAt_l_eq
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_32.hex_35.Thm_GlobalTheory_TwistChoice_baseChange_lattice
import Theorems.hex_ea.hex_c1.Thm_GlobalTheory_TwistChoice_exists_semilinear
import Theorems.hex_15.hex_a7.Thm_GlobalTheory_TwistChoice_form_gen
import Theorems.hex_c5.hex_01.Thm_GlobalTheory_TwistChoice_star_root
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
def TwistedPairSettingHyps (D : D7) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) i
def FullRank (D : D7) (E : IntegralHeckeForms.XD D) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.FullRk D.nexp E i j b (IntegralHeckeForms.SgJ D.nexp E i j b)
variable {D : D7}
abbrev TwPl (D : D7) : Type := {w : D.what₂.places.Pl // TwistedAt D w}
def TwPl.conj (w : TwPl D) : TwPl D := ⟨D.what₂.places.conj w.1, (twistedAt_conj D w.1).2 w.2⟩
def GoodPack (I : TwIn D) (p : TwPack D) : Prop :=
  I.Ok p.1 ∧ IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) I.E I.N0 p.1 (twEps D p.1) (I.S p.1) (AvRec D) p.2.1 p.2.2.1 p.2.2.2
def GoodData (I : TwIn D) (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool) : Prop :=
  ∀ w : TwPl D, ReadsAt (t w).1 (sd w.1) w.1 ∧ t w.conj = t w ∧
    (D.what₂.places.conj w.1 ≠ w.1 → sd (D.what₂.places.conj w.1) = !sd w.1) ∧ GoodPack I (t w)
def Apart (Q Q' : Finset (PlE D.host)) : Prop :=
  ∀ P ∈ Q, ∀ P' ∈ Q', ∀ p : ℕ, p.Prime → ¬ (P ∈ placesOver D.host.E p ∧ P' ∈ placesOver D.host.E p)
def ExistsData (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∃ S, ∀ A : D.ntw.Tw → Finset (PlE D.host), ∃ (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool),
    GoodData ⟨E, N0, S⟩ t sd ∧ (∀ w, Disjoint (t w).2.1 (A (t w).1)) ∧
    (∀ w w' : TwPl D, OverOnePair D w.1 w'.1 → t w' = t w) ∧
    ({w | TwistedAt D w}.Finite → ∀ w w' : TwPl D, ¬ OverOnePair D w.1 w'.1 → Apart (t w).2.1 (t w').2.1)
theorem Apart.symm {Q Q' : Finset (PlE D.host)} (h : Apart Q Q') : Apart Q' Q :=
  fun P hP P' hP' p hp hh => h P' hP' P hP p hp hh.symm
def Reading.Pulls {i : D.ntw.Tw} {k : ℕ} {b : Bool} {w : D.what₂.places.Pl} (ρ : Reading i k b w)
    {Q : Finset (PlE D.host)} (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ) (ψ₀ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ) : Prop :=
  ∀ g, ρ.emb ((ψ₀ g : (D.what₂.LL)ˣ) : D.what₂.LL) = algebraMap ρ.Oe (FractionRing ρ.Oe)
    (algebraMap (D.ntw.Ok i k) ρ.Oe ((ψ (D.ntw.art i Q g) : (D.ntw.Ok i k)ˣ) : D.ntw.Ok i k))
def HasReading (p : TwPack D) (b : Bool) (w : D.what₂.places.Pl) (ψ₀ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ) : Prop :=
  ∃ ρ : Reading p.1 p.2.2.1 b w, ρ.Pulls (BlochKatoReduction.Gen.psiAt b p.2.2.2) ψ₀
def ValuesIn (p : TwPack D) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (∃ z : D.what₂.LL, IsPrimitiveRoot z n) ∧ ∀ δ, p.2.2.2 δ ^ n = 1
def IsCharOf (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool)
    (ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)) : Prop :=
  (∀ w, ψ₀ (D.what₂.places.conj w) = ψ₀ w) ∧ (∀ w, ¬ TwistedAt D w → ψ₀ w = 1) ∧
    ∀ w : TwPl D, HasReading (t w) (sd w.1) w.1 (ψ₀ w.1)
theorem psiAt_not {Γ A : Type} [Group Γ] [CommGroup A] (b : Bool) (ψ : Γ →* A) (x : Γ) :
    BlochKatoReduction.Gen.psiAt (!b) ψ x = (BlochKatoReduction.Gen.psiAt b ψ x)⁻¹ := by
  cases b <;> simp [BlochKatoReduction.Gen.psiAt]
theorem pull_inv {L K A B Δ : Type} [Field L] [Field K] [CommRing A] [CommRing B] [Group Δ] [Fintype Δ] (e : L →+* K)
    (m : A →+* B) (m' : B →+* K) (χ : Δ →* Aˣ) (x : Lˣ) (δ : Δ) (h : e (x : L) = m' (m (χ δ : A))) :
    x ^ Fintype.card Δ = 1 ∧ e ((x⁻¹ : Lˣ) : L) = m' (m (((χ δ)⁻¹ : Aˣ) : A)) := by
  constructor
  · apply Units.ext
    apply e.injective
    rw [Units.val_pow_eq_pow_val, map_pow e, h, ← map_pow m', ← map_pow m, ← Units.val_pow_eq_pow_val, ← map_pow χ,
      pow_card_eq_one]
    simp
  · rw [Units.val_inv_eq_inv_val, map_inv₀, h]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
theorem Reading.Pulls.conj (hG : IsGalois ℚ ↥D.LL0) {i : D.ntw.Tw} {k : ℕ} {b : Bool} {w : D.what₂.places.Pl} {ρ : Reading i k b w}
    {Q : Finset (PlE D.host)} {ψ ψ' : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ} {ψ₀ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ}
    (hρ : ρ.Pulls ψ ψ₀) (h : ∀ x, ψ' x = (ψ x)⁻¹) : (ρ.conj hG).Pulls ψ' ψ₀ := by
  intro g
  have h0 := pull_inv ρ.emb (algebraMap (D.ntw.Ok i k) ρ.Oe) (algebraMap ρ.Oe (FractionRing ρ.Oe)) ψ (ψ₀ g) (D.ntw.art i Q g) (hρ g)
  have h2 := h0.2
  rw [← star_root Fintype.card_pos h0.1, ← h] at h2
  exact h2
theorem HasReading.conj (hG : IsGalois ℚ ↥D.LL0) {p : TwPack D} {b : Bool} {w : D.what₂.places.Pl}
    {ψ₀ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ} (h : HasReading p b w ψ₀) :
    HasReading p (!b) (D.what₂.places.conj w) ψ₀ :=
  let ⟨ρ, hρ⟩ := h
  ⟨ρ.conj hG, hρ.conj hG (psiAt_not b _)⟩
def RankEq (i : D.ntw.Tw) (b : Bool) (Q : Finset (PlE D.host)) (k : ℕ) (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ)
    (w : D.what₂.places.Pl) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → Module.finrank D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) =
    Module.finrank (FractionRing (D.ntw.Ok i k)) (D.nexp.MtV i j b k Q (ψ.comp (D.ntw.art i Q)))
def RankTie (p : TwPack D) (b : Bool) (w : D.what₂.places.Pl) : Prop :=
  RankEq p.1 b p.2.1 p.2.2.1 (BlochKatoReduction.Gen.psiAt b p.2.2.2) w
theorem exists_formsIso {Oe : Type} [CommRing Oe] [IsDomain Oe] [IsDiscreteValuationRing Oe] {A : Type} [CommRing A] [IsDomain A] [Algebra A Oe]
    (hinj : Function.Injective (algebraMap A Oe)) {V : Type} [AddCommGroup V] [Module (FractionRing A) V] [Module A V]
    [IsScalarTower A (FractionRing A) V] (Λ : Submodule A V) (hfg : Λ.FG)
    (hspan : Submodule.span (FractionRing A) (Λ : Set V) = ⊤) (e : D.what₂.LL →+* FractionRing Oe) (μ : D.what₂.Tup) (j : ℕ) (c : Prop)
    (h : c → Module.finrank D.what₂.LL (D.what₂.MtL μ j) = Module.finrank (FractionRing A) V) :
    ∃ f : D.what₂.MtL μ j →ₛₗ[e] FractionRing Oe ⊗[A] V, c →
      (∀ (b : Module.Basis (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL μ j)) D.what₂.LL (D.what₂.MtL μ j)),
        LinearIndependent (FractionRing Oe) (fun a => f (b a)) ∧
          Submodule.span (FractionRing Oe) (Set.range fun a => f (b a)) = ⊤) ∧
      Submodule.span Oe (f '' {x | D.what₂.jMt μ j x ∈ (D.what₂.MtLat μ j).gen}) =
        Submodule.span Oe ((TensorProduct.mk A (FractionRing Oe) V 1) '' (Λ : Set V)) := by
  by_cases hj : c
  · obtain ⟨h1, h2, h3⟩ := form_gen (D.what₂.jMt μ j) (Module.Free.chooseBasis _ _)
      (D.what₂.jMt_basis _ j _) _ (D.what₂.MtLat μ j).span_top (D.what₂.MtLat_sub _ j)
    obtain ⟨h4, h5⟩ := baseChange_lattice hinj Λ hfg hspan
    obtain ⟨f, hf⟩ := exists_semilinear e _ h2 h3
      (Submodule.span Oe ((TensorProduct.mk A (FractionRing Oe) V 1) '' (Λ : Set V))) ((h hj).trans h4.symm)
    exact ⟨f, fun _ => ⟨fun b => hf.1 _ b, hf.2⟩⟩
  · exact ⟨0, fun h1 => absurd h1 hj⟩
section ChoiceOf
variable (twI : D.what₂.places.Pl → D.ntw.Tw) (b : D.what₂.places.Pl → Bool) (Q : D.what₂.places.Pl → Finset (PlE D.host))
  (k : D.what₂.places.Pl → ℕ) (ψ : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k w))ˣ)
  (hr : ∀ w, ReadsAt (twI w) (b w) w) (ρ : ∀ w, Reading (twI w) (k w) (b w) w)
  (h : ∀ w, TwistedAt D w → RankEq (twI w) (b w) (Q w) (k w) (ψ w) w)
def choiceOf : NChoice D :=
  let H := fun w j => exists_formsIso (ρ w).inj _
    (D.nexp.MtLat_fg (twI w) j (b w) (k w) (Q w) ((ψ w).comp (D.ntw.art (twI w) (Q w))))
    (D.nexp.MtLat_span _ _ _ _ _ _) (ρ w).emb (D.what₂.muTw w) j (TwistedAt D w ∧ 1 ≤ j ∧ j ≤ D.R.m)
    fun c => h w c.1 j c.2.1 c.2.2
  { twI := twI
    twI_l := fun w => (hr w).l_eq
    sd := b
    Q := Q
    k' := k
    psi' := ψ
    Oe := fun w => (ρ w).Oe
    algOOe := fun w => ((algebraMap (D.ntw.Ok (twI w) (k w)) (ρ w).Oe).comp
      (algebraMap (D.ntw.O (twI w)) (D.ntw.Ok (twI w) (k w)))).toAlgebra
    towOe := fun w =>
      letI := ((algebraMap (D.ntw.Ok (twI w) (k w)) (ρ w).Oe).comp
        (algebraMap (D.ntw.O (twI w)) (D.ntw.Ok (twI w) (k w)))).toAlgebra
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    Oe_inj := fun w => (ρ w).inj
    Oe_fin := fun w => (ρ w).fin
    Oe_loc := fun w => (ρ w).loc
    embW := fun w => (ρ w).emb
    embW_w := fun w => (ρ w).emb_w
    eMt := fun w j => (H w j).choose
    eMt_basis := fun w j h0 h1 h2 => ((H w j).choose_spec ⟨h0, h1, h2⟩).1
    eMt_lat := fun w j h0 h1 h2 => ((H w j).choose_spec ⟨h0, h1, h2⟩).2 }
end ChoiceOf
def choiceOfPack (p : D.what₂.places.Pl → TwPack D) (b : D.what₂.places.Pl → Bool) (hr : ∀ w, ReadsAt (p w).1 (b w) w)
    (ρ : ∀ w, Reading (p w).1 (p w).2.2.1 (b w) w) (h : ∀ w, TwistedAt D w → RankTie (p w) (b w) w) : NChoice D :=
  choiceOf (fun w => (p w).1) b (fun w => (p w).2.1) (fun w => (p w).2.2.1) (fun w => BlochKatoReduction.Gen.psiAt (b w) (p w).2.2.2) hr ρ h
def Records (C : NChoice D) (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool) : Prop :=
  ∀ w : TwPl D, NChoicePack C w.1 = t w ∧ C.sd w.1 = sd w.1
def LocsCarry (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool)
    (ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)) : Prop :=
  ∀ a : D.nd.Loc, D.ntw.twOf a = (t ⟨D.nd.w a, D.nd.w_tw a⟩).1 ∧ D.ntw.twSide a = sd (D.nd.w a) ∧
    D.nd.Q a = (t ⟨D.nd.w a, D.nd.w_tw a⟩).2.1 ∧
    ∀ g, D.nd.embK a ((ψ₀ (D.nd.w a) g : (D.what₂.LL)ˣ) : D.what₂.LL) =
      algebraMap (D.nd.O a) (FractionRing (D.nd.O a)) ((D.ntw.psiL a g : (D.nd.O a)ˣ) : D.nd.O a)
def ReadElsewhere (D : D7) : Prop := ∀ w, ¬ TwistedAt D w → ∃ i b, ReadsAt (D := D) i b w
def BuildsChoice (D : D7) : Prop :=
  ∀ (I : TwIn D) (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool), GoodData I t sd →
    ((∀ w, ValuesIn (t w)) → ∃ ψ₀, IsCharOf t sd ψ₀) ∧
    (ReadElsewhere D → (∀ w, RankTie (t w) (sd w.1) w.1) →
      (∃ C : NChoice D, Records C t sd ∧ TwConjAt D C ∧ TwGoodAt D C I) ∧
      ∀ ψ₀, IsCharOf t sd ψ₀ → LocsCarry t sd ψ₀ →
        ∃ C : NChoice D, NChTie D C ∧ Records C t sd ∧ TwConjAt D C ∧ TwGoodAt D C I)
def MadeByExport (C : NChoice D) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  TwConjAt D C ∧ ∃ S : ∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool), Finset (D.nexp.Dat i j b),
    (∀ w, TwistedAt D w → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      (∃ S', IntegralHeckeForms.BasisOf D.nexp (C.twI w) j b (IntegralHeckeForms.SgJ D.nexp E (C.twI w) j b) S') →
      IntegralHeckeForms.BasisOf D.nexp (C.twI w) j b (IntegralHeckeForms.SgJ D.nexp E (C.twI w) j b) (S (C.twI w) j b)) ∧
    ∀ w, TwistedAt D w → (∃ Q k ψ, TwGoodOne D ⟨E, N0, S⟩ (C.twI w) (C.sd w) Q k ψ) →
      TwGoodOne D ⟨E, N0, S⟩ (C.twI w) (C.sd w) (C.Q w) (C.k' w) (C.psi' w)
def InputsAt (D : D7) (E : IntegralHeckeForms.XD D) : Prop :=
  (∀ N0, IntegralHeckeForms.adm8 D N0 → IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0) ∧ TwistedPairSettingHyps D ∧ FullRank D E ∧ IntegralHeckeForms.adm7 D E
def FamInputs {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), InputsAt (Fm.D x i) (twE Fm x hx i)
def FamExists {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    (∀ N0, IntegralHeckeForms.adm8 (Fm.D x i) N0 → ExistsData (Fm.D x i) (twE Fm x hx i) N0) ∧ BuildsChoice (Fm.D x i)
def FamMade {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    ∃ N0, IntegralHeckeForms.adm8 (Fm.D x i) N0 ∧ MadeByExport (Fm.ex x hx i).nch (twE Fm x hx i) N0
def PrimeTo (A : Finset ℕ) (Q : Finset (PlE D.host)) : Prop := ∀ P ∈ Q, ∀ p ∈ A, p.Prime → P ∉ placesOver D.host.E p
def SamePlace (i : D.ntw.Tw) (b : Bool) (i' : D.ntw.Tw) (b' : Bool) : Prop :=
  ∀ x : 𝓞 ↥D.LL0, (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = sideEmb i b (x : ↥D.LL0)) ↔
    ∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i'),
      algebraMap (D.ntw.O0 i') (FractionRing (D.ntw.O0 i')) y = sideEmb i' b' (x : ↥D.LL0)
def Shaped (A : Finset ℕ) (U : Finset (TwPack D)) : Prop :=
  (∀ p ∈ U, D.ntw.NonzeroIndexPlace p.1 ∧ BlochKatoReduction.Gen.PsiOk p.1 (AvRec D) p.2.1 p.2.2.1 p.2.2.2 ∧ PrimeTo A p.2.1) ∧
  (∀ w, TwistedAt D w → ∃ p ∈ U, ∃ b, ReadsAt p.1 b w) ∧
  (∀ p ∈ U, ∀ p' ∈ U, ∀ b b', SamePlace p.1 b p'.1 b' → p = p') ∧
  ∀ p ∈ U, ∀ p' ∈ U, p ≠ p' → Apart p.2.1 p'.2.1
abbrev Pass (D : D7) : Type := (∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool), Finset (D.nexp.Dat i j b)) × Finset (TwPack D)
def FirstPass (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (A : Finset ℕ) (x : Pass D) : Prop :=
  Shaped A x.2 ∧ ∀ p ∈ x.2, GoodPack ⟨E, N0, x.1⟩ p
def firstPass (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (A : Finset ℕ) : Pass D :=
  @Classical.epsilon _ ⟨(fun _ _ _ => ∅, ∅)⟩ (FirstPass D E N0 A)
def FirstInputs (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0 ∧ TwistedPairSettingHyps D ∧ FullRank D E ∧ IntegralHeckeForms.adm7 D E ∧ TwCoverPair D ∧ IsGalois ℚ ↥D.LL0 ∧
    {w | TwistedAt D w}.Finite
def Follows (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (D : D7) (E : IntegralHeckeForms.XD D) : Prop :=
  SameExport D₀ D ∧ HEq E₀.Dat0 E.Dat0 ∧
  (∃ φ : ↥D₀.LL0 ≃+* ↥D.LL0, ∀ (i₀ : D₀.ntw.Tw) (i : D.ntw.Tw), HEq i₀ i → ∀ b x, HEq (sideEmb i₀ b x) (sideEmb i b (φ x))) ∧
  ∀ (i₀ : D₀.ntw.Tw) (i : D.ntw.Tw), HEq i₀ i → (D₀.ntw.NonzeroIndexPlace i₀ ↔ D.ntw.NonzeroIndexPlace i)
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
def MadeFrom (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D) : Prop :=
  Follows D₀ E₀ D E ∧ ∀ w, TwistedAt D w → (∃ p ∈ (firstPass D₀ E₀ N₀ A).2, HEq p (NChoicePack C w)) ∧
    (D.what₂.places.conj w ≠ w → C.sd (D.what₂.places.conj w) = !C.sd w)
def SidesOk (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool) : Prop :=
  ∀ w : TwPl D, ReadsAt (t w).1 (sd w.1) w.1 ∧ t w.conj = t w ∧
    (D.what₂.places.conj w.1 ≠ w.1 → sd (D.what₂.places.conj w.1) = !sd w.1)
def Rebuild (𝒬 : ∀ D : D7, IntegralHeckeForms.XD D → Prop) (D₁ : D7) (E₁ : IntegralHeckeForms.XD D₁) (V : Set (TwPack D₁)) : Prop :=
  ∀ t₁ sd₁ ψ₁, (∀ w, t₁ w ∈ V) → SidesOk t₁ sd₁ → IsCharOf t₁ sd₁ ψ₁ →
    ∃ (D : D7) (E : IntegralHeckeForms.XD D) (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool)
      (ψ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)),
      𝒬 D E ∧ SameExport D₁ D ∧ SameField D₁ D ∧ HEq E₁.Dat0 E.Dat0 ∧
      (∀ (w₁ : TwPl D₁) (w : TwPl D), HEq w₁.1 w.1 → HEq (t₁ w₁) (t w) ∧ sd₁ w₁.1 = sd w.1) ∧ HEq ψ₁ ψ ∧
      (∀ w, RankTie (t w) (sd w.1) w.1) ∧ LocsCarry t sd ψ
def RebuildTied (𝒬 : ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop) (D₁ : D7) (E₁ : IntegralHeckeForms.XD D₁) (V : Set (TwPack D₁)) : Prop :=
  ∀ t₁ sd₁ ψ₁, (∀ w, t₁ w ∈ V) → SidesOk t₁ sd₁ → IsCharOf t₁ sd₁ ψ₁ →
    ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D C E ∧ SameExport D₁ D ∧ SameField D₁ D ∧ HEq E₁.Dat0 E.Dat0 ∧ NChTie D C ∧
      ∀ (w₁ : TwPl D₁) (w : D.what₂.places.Pl), HEq w₁.1 w → HEq (t₁ w₁) (NChoicePack C w) ∧ sd₁ w₁.1 = C.sd w
def TwoSteps (𝓡 : ∀ D₁ : D7, IntegralHeckeForms.XD D₁ → Set (TwPack D₁) → Prop) (A : Finset ℕ) (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) : Prop :=
  ∀ U : Finset (TwPack D₀), Shaped A U → ∃ (D₁ : D7) (E₁ : IntegralHeckeForms.XD D₁), Follows D₀ E₀ D₁ E₁ ∧ IsGalois ℚ ↥D₁.LL0 ∧
    TwCoverPair D₁ ∧ (∀ p ∈ U, ∃ z : D₁.what₂.LL, IsPrimitiveRoot z (D₀.ntw.l p.1 ^ p.2.2.1)) ∧
    𝓡 D₁ E₁ {p₁ | ∃ p ∈ U, HEq p p₁}
def FamBuilt {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ∃ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ),
    FirstInputs D₀ E₀ N₀ ∧ MadeFrom D₀ E₀ N₀ A (Fm.D x i) (Fm.ex x hx i).nch (twE Fm x hx i)
def Assembles (𝒞 : FamClass) (eps x0 : ℝ) (J : ℝ → Type) (𝒬 : ∀ x, J x → ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop) : Prop :=
  ∀ s : ∀ x, x0 ≤ x → J x → Σ D : D7, NChoice D × IntegralHeckeForms.XD D,
    (∀ x h j, 𝒬 x j (s x h j).1 (s x h j).2.1 (s x h j).2.2 ∧ NChTie (s x h j).1 (s x h j).2.1) →
    ∃ Fm : FamP eps, 𝒞 Fm ∧ ∃ x1 : ℝ, ∀ x ≥ x1, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ∃ h j,
      s x h j = ⟨Fm.D x i, (Fm.ex x hx i).nch, twE Fm x hx i⟩
end GlobalTheory.TwistChoice
end


