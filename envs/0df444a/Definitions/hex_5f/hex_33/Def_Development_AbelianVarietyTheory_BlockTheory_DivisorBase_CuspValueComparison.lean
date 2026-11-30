-- Prove2me | Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:37:51.151451+00:00
-- url     : https://prove2.me/theorems/5f33446d-2427-41df-a4c8-dc1336468217
-- title:
--   Cusp Value Comparison
-- statement:
--   Definitions and structural lemmas for Cusp Value Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspValueComparison.lean

import Mathlib
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL
section OnePrime
variable {g : ℕ} [Fact g.Prime]
def rootC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
def labelChar (ω : Fbar g →*₀ ℂ) (d : ℕ) (x y : Fbar g) : ℂ :=
  ω x ^ sInf {a : ℕ | ω y = rootC (g ^ d - 1) ^ a}
open Classical in

def cuspVal (ω : Fbar g →*₀ ℂ) (x : Fbar g) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod g)) : ℂ :=
  if ∃ (p : (ZMod g)[X]) (k : ℕ), Irreducible p ∧ M.charpoly = p ^ k then
    (-1) ^ (Fintype.card ι - 1) *
      ∑ y ∈ (rootsBar M.charpoly).toFinset, labelChar ω (Fintype.card ι) x y *
        ∏ i ∈ Finset.Ico 1 (Module.finrank (Fbar g)
            (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g)))) y)),
          (1 - (g : ℂ) ^ ((rootsBar M.charpoly).toFinset.card * i))
  else 0
def IsTypeChar (ω : Fbar g →*₀ ℂ) {r : ℕ} (f : (ZMod g)[X]) (χ : GL (Fin r) (ZMod g) → ℂ) : Prop :=
  ∃ (b : Fin r → ℕ) (φ : ℕ → (ZMod g)[X]) (x : ℕ → Fbar g) (n : ℕ)
    (ρ : Representation ℂ (blockTri (κ := ZMod g) b) (Fin n → ℂ)),
    (∀ c ∈ Finset.univ.image b, (φ c).Monic ∧ Irreducible (φ c) ∧
      (φ c).natDegree = Fintype.card {a : Fin r // b a = c} ∧ x c ∈ rootsBar (φ c)) ∧
    f = ∏ c ∈ Finset.univ.image b, φ c ∧
    IsCuspDatum b ρ ∧
    (∀ p, ρ.character p = ∏ c ∈ Finset.univ.image b, cuspVal ω (x c) (blkMat b c p)) ∧
    ∀ y, χ y = (parInd b ρ).character y
def IsTameLabel (ω : Fbar g →*₀ ℂ) (η : (ZMod g)ˣ → ℂ) (c : (ZMod g)ˣ) : Prop :=
  ∀ z : (ZMod g)ˣ, η z =
    labelChar ω 1 (algebraMap (ZMod g) (Fbar g) (c : ZMod g)) (algebraMap (ZMod g) (Fbar g) (z : ZMod g))
example (ω : Fbar g →*₀ ℂ) : IsTameLabel ω (fun _ => 1) 1 := by
  intro z; simp [labelChar]
end OnePrime
section BothPrimes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {gp : Fin 2 → ℕ} {pb : Fin 2 → 𝓞 E}
theorem pb_ne_zero (hT : IsTypeDatum gp pb) (i : Fin 2) : pb i ≠ 0 := by
  intro h
  have h1 := hT.norm i
  rw [h] at h1
  have h2 : (gp i : E) = 0 := by rw [← h1]; simp
  exact (hT.prime i).ne_zero (by exact_mod_cast h2)
def toBoth (hT : IsTypeDatum gp pb) (i : Fin 2) (v : ↥(primesOf (pb i))) : ↥(primesOf (pb 0 * pb 1)) :=
  ⟨v.1, mem_primesOf.2 ⟨mul_ne_zero (pb_ne_zero hT 0) (pb_ne_zero hT 1), by
    have hv := (mem_primesOf.1 v.2).2
    fin_cases i
    · exact Ideal.mul_mem_right _ _ hv
    · exact Ideal.mul_mem_left _ _ hv⟩⟩
def resIso (hT : IsTypeDatum gp pb) (i : Fin 2) (v : ↥(primesOf (pb i))) : ZMod (gp i) ≃+* kP v.1 :=
  have hc : Nat.card (kP v.1) = gp i := hT.deg1 i v.1 (mem_primesOf.1 v.2).2
  have : Finite (kP v.1) := Nat.finite_of_card_ne_zero (by rw [hc]; exact (hT.prime i).ne_zero)
  letI : Fintype (kP v.1) := Fintype.ofFinite _
  ZMod.ringEquivOfPrime (kP v.1) (hT.prime i) (by rw [← Nat.card_eq_fintype_card, hc])
def compAt (hT : IsTypeDatum gp pb) {r : ℕ} (i : Fin 2) (v : ↥(primesOf (pb i)))
    (t : G0 (primesOf (pb 0 * pb 1)) r) : GL (Fin r) (ZMod (gp i)) :=
  Matrix.GeneralLinearGroup.map ((resIso hT i v).symm : kP v.1 →+* ZMod (gp i)) (t (toBoth hT i v))
variable [∀ i, Fact (gp i).Prime] {K : Type} [Field K]
def IsGoodTuple (hT : IsTypeDatum gp pb) (r m : ℕ) (σ : K →+* ℂ) (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ)
    (ω : ∀ i, Fbar (gp i) →*₀ ℂ) (f : ∀ i, ↥(primesOf (pb i)) → (ZMod (gp i))[X]) : Prop :=
  ∀ i, ∃ c : ↥(primesOf (pb i)) → Fin m → (ZMod (gp i))ˣ,
    (∀ v j, IsTameLabel (ω i)
      (fun z => σ (χ (j.val + 1) v.1 (Units.map ((resIso hT i v : ZMod (gp i) →+* kP v.1) : ZMod (gp i) →* kP v.1) z) : Kˣ))
      (c v j)) ∧
    IsGood r (gp i) (f i) fun v (js : Fin m × Bool) => if js.2 then c v js.1 else (c v js.1)⁻¹
def goodChars (hT : IsTypeDatum gp pb) (r m : ℕ) (σ : K →+* ℂ) (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ)
    (ω : ∀ i, Fbar (gp i) →*₀ ℂ) : Set (G0 (primesOf (pb 0 * pb 1)) r → ℂ) :=
  {Θ | ∃ (f : ∀ i, ↥(primesOf (pb i)) → (ZMod (gp i))[X])
      (τ : ∀ i, ↥(primesOf (pb i)) → GL (Fin r) (ZMod (gp i)) → ℂ),
    IsGoodTuple hT r m σ χ ω f ∧ (∀ i v, IsTypeChar (ω i) (f i v) (τ i v)) ∧
    ∀ t, Θ t = ∏ i, ∏ v, τ i v (compAt hT i v t)}
end BothPrimes
def GoodCharsRealised : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (gp : Fin 2 → ℕ) [∀ i, Fact (gp i).Prime] (pb : Fin 2 → 𝓞 E)
    (hT : IsTypeDatum gp pb) (r m : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
    (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ) (ω : ∀ i, Fbar (gp i) →*₀ ℂ),
    (∀ i, Function.Injective (ω i)) →
    (∃ ζ : K, IsPrimitiveRoot ζ (Nat.card (G0 (primesOf (pb 0 * pb 1)) r))) →
    (∀ Θ ∈ goodChars hT r m σ χ ω, ∃ ΘK : G0 (primesOf (pb 0 * pb 1)) r → K,
      (∀ t, σ (ΘK t) = Θ t) ∧ IsAbsIrrChar ΘK) ∧
    ∃ T : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K (G0 (primesOf (pb 0 * pb 1)) r),
      (Set.range fun (s : T.S) (t : G0 (primesOf (pb 0 * pb 1)) r) => σ (LinearMap.trace K (T.W s) (T.tau s t))) =
        goodChars hT r m σ χ ω
end GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison


