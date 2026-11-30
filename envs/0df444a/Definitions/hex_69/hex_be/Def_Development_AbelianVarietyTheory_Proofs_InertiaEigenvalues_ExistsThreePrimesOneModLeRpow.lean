-- Prove2me | Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:38:06.168063+00:00
-- url     : https://prove2.me/theorems/69be3d36-7520-4e66-852b-570f3f370649
-- title:
--   Exists Three Primes One Mod Le Rpow
-- statement:
--   Definitions and structural lemmas for Exists Three Primes One Mod Le Rpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsThreePrimesOneModLeRpow.lean

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
namespace GlobalTheory.TwistGoodCompare
variable {D : D7}
theorem val_int_nonneg (w : D.what₂.places.Pl) {x : D.what₂.LL} (hx : IsIntegral ℤ x) :
    0 ≤ D.what₂.places.val w x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rw [D.val_eq w x h0]
  have h1 : (D.plEq w).valuation D.what₂.LL x ≤ 1 := (D.plEq w).valuation_le_one (⟨x, hx⟩ : 𝓞 D.what₂.LL)
  have h2 : (D.plEq w).valuation D.what₂.LL x ≠ 0 := by simpa using h0
  have h3 : WithZero.log ((D.plEq w).valuation D.what₂.LL x) ≤ 0 := by
    rw [← WithZero.log_one, WithZero.log_le_log h2 one_ne_zero]; exact h1
  have : 0 ≤ vAdd (D.plEq w) x := by unfold vAdd; omega
  exact_mod_cast this
theorem isIntegral_coe (x : 𝓞 ↥D.LL0) : IsIntegral ℤ ((x : ↥D.LL0) : D.what₂.LL) :=
  (RingOfIntegers.isIntegral_coe x).map (D.LL0.val.toRingHom.toIntAlgHom)
def below (w : D.what₂.places.Pl) : HeightOneSpectrum (𝓞 ↥D.LL0) where
  asIdeal :=
    { carrier := {x | 0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        have := (D.what₂.places.val w).map_add ((a : ↥D.LL0) : D.what₂.LL) ((b : ↥D.LL0) : D.what₂.LL)
        exact lt_of_lt_of_le (lt_min ha hb) this
      smul_mem' := fun a b hb => by
        have := (D.what₂.places.val w).map_mul ((a : ↥D.LL0) : D.what₂.LL) ((b : ↥D.LL0) : D.what₂.LL)
        have h2 := lt_of_lt_of_le hb (le_add_of_nonneg_left (val_int_nonneg w (isIntegral_coe a)))
        rw [← this] at h2
        exact h2 }
  isPrime := by
    refine ⟨fun h => ?_, fun {a b} h => ?_⟩
    · rw [Ideal.eq_top_iff_one] at h
      have : 0 < D.what₂.places.val w (((1 : 𝓞 ↥D.LL0) : ↥D.LL0) : D.what₂.LL) := h
      simp at this
    · by_contra hn
      rw [not_or] at hn
      have ha : D.what₂.places.val w ((a : ↥D.LL0) : D.what₂.LL) = 0 :=
        le_antisymm (not_lt.1 hn.1) (val_int_nonneg w (isIntegral_coe a))
      have hb : D.what₂.places.val w ((b : ↥D.LL0) : D.what₂.LL) = 0 :=
        le_antisymm (not_lt.1 hn.2) (val_int_nonneg w (isIntegral_coe b))
      have h' : 0 < D.what₂.places.val w (((a * b : 𝓞 ↥D.LL0) : ↥D.LL0) : D.what₂.LL) := h
      have := (D.what₂.places.val w).map_mul ((a : ↥D.LL0) : D.what₂.LL) ((b : ↥D.LL0) : D.what₂.LL)
      rw [ha, hb] at this
      simp [this] at h'
  ne_bot := by
    intro h
    have h1 : ((D.what₂.places.resChar w : ℕ) : 𝓞 ↥D.LL0) ∈ (⊥ : Ideal (𝓞 ↥D.LL0)) := by
      rw [← h]
      show 0 < D.what₂.places.val w ((((D.what₂.places.resChar w : ℕ) : 𝓞 ↥D.LL0) : ↥D.LL0) : D.what₂.LL)
      have := D.what₂.places.val_resChar w
      simp only [map_natCast, RingOfIntegers.coe_eq_algebraMap, SubringClass.coe_natCast]
      rw [this]
      exact_mod_cast D.what₂.places.ramIdx_pos w
    rw [Ideal.mem_bot] at h1
    exact (D.what₂.places.resChar_prime w).ne_zero (by exact_mod_cast h1)
def exists_three_primes_one_mod_le_rpow (D : D7) : Set ℕ := {p | p.Prime ∧ (p = q0Av D ∨ p ∣ Ideal.absNorm D.host.ccK)}
def AvoidsFurtherPrimes (Q : Finset (PlE D.host)) : Prop := ∀ P ∈ Q, ∀ p ∈ exists_three_primes_one_mod_le_rpow D, P ∉ placesOver D.host.E p
def GoodPowers (I : TwIn D) (t : TwDatum D) : Prop :=
  I.Ok t.1 ∧ ∀ a : ℤ, IsCoprime a (D.ntw.l t.1 : ℤ) → TwGoodOne D I t.1 true t.2.1 t.2.2.1 (t.2.2.2 ^ a)
def ConstantTermsFinite (i : D.ntw.Tw) : Prop := ∀ lam : D.ntw.abelian₂ i, (∑ δ, D.ntw.th i ∅ lam δ) ≠ 0
def AtPlace (t : D.what₂.places.Pl → TwDatum D) : Prop :=
  ∀ w, Twisted D w → LiesUnder D (t w).1 w ∨ LiesUnder D (t w).1 (D.what₂.places.conj w)
def OnePerPair (t : D.what₂.places.Pl → TwDatum D) : Prop :=
  ∀ w w', Twisted D w → Twisted D w' → SamePair D w w' → t w = t w'
def DisjointPairs (t : D.what₂.places.Pl → TwDatum D) : Prop :=
  ∀ w w', Twisted D w → Twisted D w' → ¬ SamePair D w w' →
    ∀ P ∈ (t w).2.1, ∀ P' ∈ (t w').2.1, ∀ p : ℕ, p.Prime →
      ¬ (P ∈ placesOver D.host.E p ∧ P' ∈ placesOver D.host.E p)
def TwGoodAllAt (c : NChoice D) (I : TwIn D) : Prop :=
  ∀ w, TwistedAt D w → I.Ok (c.twI w) ∧ ∀ a : ℤ, IsCoprime a (D.ntw.l (c.twI w) : ℤ) →
    TwGoodOne D I (c.twI w) (c.sd w) (c.Q w) (c.k' w) (c.psi' w ^ a)
def AvoidsFurtherPrimesAt (c : NChoice D) : Prop := ∀ w, TwistedAt D w → AvoidsFurtherPrimes (c.Q w)
def Surplus (c : NChoice D) : Prop :=
  (∀ w, TwistedAt D w → ConstantTermsFinite (c.twI w)) ∧ AtPlace (recorded c) ∧ OnePerPair (recorded c) ∧
    DisjointPairs (recorded c)
def ExpRange (c : NChoice D) : Prop :=
  ∀ w, TwistedAt D w → ∀ lam : D.ntw.abelian₂ (c.twI w), ∃ s : ℤ, BlochKatoReduction.Gen.SOk D.ntw (c.twI w) lam s
def Eventually {eps : ℝ} (Fm : FamP eps) (P : ∀ x, Fm.x1 < x → Fm.Ix x → Prop) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), P x hx i
def TwGoodAll {eps : ℝ} (Fm : FamP eps) : Prop :=
  Eventually Fm fun x hx i => TwConjAt (Fm.D x i) (Fm.ex x hx i).nch ∧
    ∃ N0 S, TwGoodAllAt (Fm.ex x hx i).nch ⟨twE Fm x hx i, N0, S⟩
def FamilyAvoidsFurtherPrimes {eps : ℝ} (Fm : FamP eps) : Prop := Eventually Fm fun x hx i => AvoidsFurtherPrimesAt (Fm.ex x hx i).nch
def FamSurplus {eps : ℝ} (Fm : FamP eps) : Prop :=
  Eventually Fm fun x hx i => (∃ N0, BlochKatoReduction.adm9 (Fm.D x i) N0) ∧
    (∀ w, TwistedAt (Fm.D x i) w → ConstantTermsFinite ((Fm.ex x hx i).nch.twI w)) ∧
    OnePerPair (recorded (Fm.ex x hx i).nch) ∧ DisjointPairs (recorded (Fm.ex x hx i).nch)
end GlobalTheory.TwistGoodCompare
end


