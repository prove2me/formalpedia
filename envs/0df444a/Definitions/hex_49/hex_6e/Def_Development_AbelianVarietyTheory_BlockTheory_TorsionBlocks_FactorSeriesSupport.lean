-- Prove2me | Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:17.067007+00:00
-- url     : https://prove2.me/theorems/496eb089-7032-5dee-bb7e-3cfdd5118a0d
-- title:
--   Factor Series Support
-- statement:
--   Definitions and structural lemmas for Factor Series Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/FactorSeriesSupport.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Polynomial
namespace GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport
open Formalism.BasicNotions
def IsLabel (N : ℕ) {g : ℕ} (f : (ZMod g)[X]) : Prop :=
  f.Monic ∧ f.natDegree = N ∧ f.coeff 0 ≠ 0
def rootExp (N g : ℕ) : ℕ := (Finset.Icc 1 N).lcm fun d => g ^ d - 1
def IsPowLabel {g : ℕ} [Fact g.Prime] (a : ℤ) (f f' : (ZMod g)[X]) : Prop :=
  Formalism.CyclotomicNorms.rootsBar f' = (Formalism.CyclotomicNorms.rootsBar f).map fun x => x ^ a
def atFactor {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (i : ι) :
    MonoidAlgebra ℂ (G i) →ₐ[ℂ] MonoidAlgebra ℂ (∀ i, G i) :=
  open Classical in MonoidAlgebra.mapDomainAlgHom ℂ ℂ (MonoidHom.mulSingle G i)
open Classical in
theorem atFactor_single {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (i : ι) (γ : G i) (c : ℂ) :
    atFactor i (MonoidAlgebra.single γ c) = MonoidAlgebra.single (Pi.mulSingle i γ) c := by
  simp [atFactor]
theorem atFactor_central {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (i : ι)
    (z : MonoidAlgebra ℂ (G i)) (hz : ∀ b, z * b = b * z) :
    atFactor i z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ i, G i)) := by
  classical
  rw [Subalgebra.mem_center_iff]
  have key : ∀ (δ : ∀ i, G i), δ i = 1 → ∀ y : MonoidAlgebra ℂ (G i),
      MonoidAlgebra.single δ (1 : ℂ) * atFactor i y = atFactor i y * MonoidAlgebra.single δ 1 := by
    intro δ hδ y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
    | single γ c =>
      rw [atFactor_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [hδ]
      · simp [Pi.mulSingle_eq_of_ne hj]
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | single γ c =>
    have h1 : MonoidAlgebra.single γ c =
        MonoidAlgebra.single (Function.update γ i 1) (1 : ℂ) *
          atFactor i (MonoidAlgebra.single (γ i) c) := by
      rw [atFactor_single, MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
    rw [h1, mul_assoc, ← map_mul, ← hz, map_mul, ← mul_assoc,
      key _ (Function.update_self _ _ _), mul_assoc]
variable (D : D7)
def serAt (k : Fin 2) (v : D.nd.PlG k) (f : (ZMod (D.host.g k))[X]) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) :=
  ⟨atFactor (G := fun kv : (Σ k : Fin 2, D.nd.PlG k) => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
      ⟨k, v⟩ (D.ntypes.eSer k f),
    atFactor_central _ _ (D.ntypes.eSer_central k f)⟩
def GaloisAction : Prop :=
  ∀ (k : Fin 2) (α : ℂ ≃+* ℂ) (a : ℤ),
    (∀ ζ : ℂ, ζ ^ rootExp D.R.r (D.host.g k) = 1 → α ζ = ζ ^ a) →
    ∀ f : (ZMod (D.host.g k))[X], IsLabel D.R.r f →
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      ∃ f' : (ZMod (D.host.g k))[X], IsLabel D.R.r f' ∧ IsPowLabel a f f' ∧
        ∀ γ : GL (Fin D.R.r) (ZMod (D.host.g k)),
          α ((D.ntypes.eSer k f).coeff γ) = (D.ntypes.eSer k f').coeff γ
def SupportOneBlock : Prop :=
  ∀ (μ : D.what₂.Tup) (j : ℕ), 1 ≤ j → j ≤ D.R.m →
    ∀ (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k) (f : (ZMod (D.host.g k))[X]),
      IsLabel D.R.r f → f ≠ D.ntypes.labPar k σ' v →
      ∀ x ∈ D.ntypes.MtPar μ j σ', D.ntypes.cenMt μ j (serAt D k v f) x = 0
def SupportAllBlocks : Prop :=
  ∀ (μ : D.what₂.Tup) (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k)
    (f : (ZMod (D.host.g k))[X]), IsLabel D.R.r f →
      (haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
       ¬ IsPowLabel (-1) (D.ntypes.labPar k σ' v) f) →
      ∀ x ∈ D.ntypes.AmbPar μ σ', D.ntypes.cenAmb μ (serAt D k v f) x = 0
def SeriesLocal : Prop := GaloisAction D ∧ SupportOneBlock D ∧ SupportAllBlocks D
example {g : ℕ} [Fact g.Prime] (f : (ZMod g)[X]) : IsPowLabel 1 f f := by
  simp [IsPowLabel]
end GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport
end


