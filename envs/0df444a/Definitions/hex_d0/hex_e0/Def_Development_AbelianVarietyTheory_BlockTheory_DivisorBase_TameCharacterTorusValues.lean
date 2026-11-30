-- Prove2me | Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:29:02.895844+00:00
-- url     : https://prove2.me/theorems/d0e09331-a5af-5d12-a1df-0ca715965026
-- title:
--   Tame Character Torus Values
-- statement:
--   Definitions and structural lemmas for Tame Character Torus Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TameCharacterTorusValues.lean

import Mathlib
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL
def rootOfOne (q d n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((q : ℂ) ^ d - 1))
def torusValue (q d e : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ (d - d / e) * (∏ i ∈ Finset.Ico 1 (d / e), ((q : ℂ) ^ (e * i) - 1)) *
    ∑ i ∈ Finset.range e, z ^ (n * q ^ i)
example (q n : ℕ) (z : ℂ) : torusValue q 1 1 z n = z ^ n := by simp [torusValue]
example (q d : ℕ) (z : ℂ) : torusValue q d 1 z 0 = ∏ i ∈ Finset.Ico 1 d, ((q : ℂ) ^ i - 1) := by
  simp [torusValue]
example (q n : ℕ) (z : ℂ) : torusValue q 2 2 z n = -(z ^ n + z ^ (n * q)) := by
  simp [torusValue, Finset.sum_range_succ]
section Local
variable {g : ℕ} [Fact g.Prime] {r : ℕ}
def blkSize (b : Fin r → ℕ) (c : ℕ) : ℕ := (Finset.univ.filter fun a => b a = c).card
structure IsLabelledDatum (ι : (Fbar g)ˣ →* ℂˣ) (b : Fin r → ℕ) (fac : ℕ → (ZMod g)[X]) {n : ℕ}
    (σ : Representation ℂ (blockTri (κ := ZMod g) b) (Fin n → ℂ)) : Prop where
  cusp : IsCuspDatum b σ
  monic : ∀ c ∈ Finset.univ.image b, (fac c).Monic
  irred : ∀ c ∈ Finset.univ.image b, Irreducible (fac c)
  ne_X : ∀ c ∈ Finset.univ.image b, fac c ≠ X
  degree : ∀ c ∈ Finset.univ.image b, (fac c).natDegree = blkSize b c
  value : ∀ (x y : ℕ → (Fbar g)ˣ) (m : ℕ → ℕ) (p : blockTri (κ := ZMod g) b),
    (∀ c ∈ Finset.univ.image b, aeval ((x c : (Fbar g)ˣ) : Fbar g) (fac c) = 0) →
    (∀ c ∈ Finset.univ.image b,
      minpoly (ZMod g) (blkMat b c p) = minpoly (ZMod g) ((y c : (Fbar g)ˣ) : Fbar g)) →
    (∀ c ∈ Finset.univ.image b, ((ι (y c) : ℂˣ) : ℂ) = rootOfOne g (blkSize b c) (m c)) →
    σ.character p = ∏ c ∈ Finset.univ.image b,
      torusValue g (blkSize b c) (minpoly (ZMod g) ((y c : (Fbar g)ˣ) : Fbar g)).natDegree
        ((ι (x c) : ℂˣ) : ℂ) (m c)
def IsTypeChar (ι : (Fbar g)ˣ →* ℂˣ) (s : (ZMod g)[X]) (ch : GL (Fin r) (ZMod g) → ℂ) : Prop :=
  ∃ (b : Fin r → ℕ) (fac : ℕ → (ZMod g)[X]) (n : ℕ)
    (σ : Representation ℂ (blockTri (κ := ZMod g) b) (Fin n → ℂ)),
    IsLabelledDatum ι b fac σ ∧ s = ∏ c ∈ Finset.univ.image b, fac c ∧
      ∀ t, ch t = (parInd b σ).character t
def IsCharLabel (ι : (Fbar g)ˣ →* ℂˣ) (θ : (ZMod g)ˣ → ℂ) (a : (ZMod g)ˣ) : Prop :=
  ∀ (y : (ZMod g)ˣ) (m : ℕ),
    ((ι (Units.map (algebraMap (ZMod g) (Fbar g) : ZMod g →* Fbar g) y) : ℂˣ) : ℂ) = rootOfOne g 1 m →
    θ y = ((ι (Units.map (algebraMap (ZMod g) (Fbar g) : ZMod g →* Fbar g) a) : ℂˣ) : ℂ) ^ m
example (ι : (Fbar g)ˣ →* ℂˣ) : IsCharLabel ι (fun _ => 1) 1 := by
  intro y m _; simp
def lineRep (θ : (ZMod g)ˣ →* ℂˣ) :
    Representation ℂ (blockTri (κ := ZMod g) (fun _ : Fin 1 => 0)) (Fin 1 → ℂ) where
  toFun p := ((θ (blkDet (fun _ : Fin 1 => 0) 0 p) : ℂˣ) : ℂ) • LinearMap.id
  map_one' := by
    rw [map_one, map_one, Units.val_one, one_smul]; rfl
  map_mul' p q := by
    rw [map_mul, map_mul, Units.val_mul, mul_smul]
    ext1 v
    ext i
    simp [mul_left_comm]
end Local
section Global
variable {E : Type} [Field E] [NumberField E]
abbrev typePlaces (pb : Fin 2 → 𝓞 E) : Finset (Pl E) := primesOf (pb 0 * pb 1)
abbrev PlacesOver (pb : Fin 2 → 𝓞 E) (i : Fin 2) : Type :=
  {v : ↥(typePlaces pb) // pb i ∈ v.1.asIdeal}
variable {K : Type} [Field K]
def tameChar (emb : K →+* ℂ) (χ : ℕ → ∀ w : Pl E, (kP w)ˣ →* Kˣ) {m g : ℕ} (w : Pl E) (e : kP w ≃+* ZMod g)
    (j : Fin m × Bool) (y : (ZMod g)ˣ) : ℂ :=
  emb (((if j.2 then χ (j.1.val + 1) w else (χ (j.1.val + 1) w)⁻¹)
    (Units.map (e.symm : ZMod g →* kP w) y) : Kˣ) : K)
open Classical in

def goodChars (gp : Fin 2 → ℕ) [∀ i, Fact (gp i).Prime] (pb : Fin 2 → 𝓞 E) (r m : ℕ)
    (e : ∀ i, ∀ v : PlacesOver pb i, kP v.1.1 ≃+* ZMod (gp i))
    (ι : ∀ i, PlacesOver pb i → ((Fbar (gp i))ˣ →* ℂˣ))
    (emb : K →+* ℂ) (χ : ℕ → ∀ w : Pl E, (kP w)ˣ →* Kˣ) : Set (G0 (typePlaces pb) r → ℂ) :=
  {ch | ∃ (s : ∀ i, PlacesOver pb i → (ZMod (gp i))[X])
      (lab : ∀ i, PlacesOver pb i → Fin m × Bool → (ZMod (gp i))ˣ)
      (loc : ∀ i, PlacesOver pb i → GL (Fin r) (ZMod (gp i)) → ℂ),
      (∀ i v j, IsCharLabel (ι i v) (tameChar emb χ v.1.1 (e i v) j) (lab i v j)) ∧
      (∀ i, IsGood r (gp i) (s i) (lab i)) ∧
      (∀ i v, IsTypeChar (ι i v) (s i v) (loc i v)) ∧
      ∀ t, ch t = ∏ i, ∏ v : PlacesOver pb i,
        loc i v (Matrix.GeneralLinearGroup.map (e i v : kP v.1.1 →+* ZMod (gp i)) (t v.1))}
end Global
def GoodCharsGoodFamily : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (gp : Fin 2 → ℕ) [∀ i, Fact (gp i).Prime]
    (pb : Fin 2 → 𝓞 E), IsTypeDatum gp pb → ∀ (r m : ℕ)
    (e : ∀ i, ∀ v : PlacesOver pb i, kP v.1.1 ≃+* ZMod (gp i))
    (ι : ∀ i, PlacesOver pb i → ((Fbar (gp i))ˣ →* ℂˣ)), (∀ i v, Function.Injective (ι i v)) →
    ∀ (K : Type) [Field K] [NumberField K] (emb : K →+* ℂ),
    (∃ ζ : K, IsPrimitiveRoot ζ (Nat.card (G0 (typePlaces pb) r))) →
    ∀ χ : ℕ → ∀ w : Pl E, (kP w)ˣ →* Kˣ,
    ∃ Xg : Finset (G0 (typePlaces pb) r → K),
      (∀ ch, ch ∈ goodChars gp pb r m e ι emb χ ↔ ∃ c ∈ Xg, ∀ t, ch t = emb (c t)) ∧
      (∀ c ∈ Xg, IsAbsIrrChar c) ∧
      ∃ T : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K (G0 (typePlaces pb) r),
        ∀ c, c ∈ Xg ↔ ∃ s : T.S, ∀ t, c t = LinearMap.trace K (T.W s) (T.tau s t)
end GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues


