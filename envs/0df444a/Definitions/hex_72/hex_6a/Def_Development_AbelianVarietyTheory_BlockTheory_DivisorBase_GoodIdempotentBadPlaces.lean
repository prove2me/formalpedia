-- Prove2me | Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:41:55.862766+00:00
-- url     : https://prove2.me/theorems/726aeb66-2c7e-5f71-b266-092574c643bd
-- title:
--   Good Idempotent Bad Places
-- statement:
--   Definitions and structural lemmas for Good Idempotent Bad Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodIdempotentBadPlaces.lean

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Lev Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 LevDat P0 IsGenericPsi)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters (SSParam GoodAt typeChar centralIdem chiTame IsGeneratorFamily)
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
abbrev typePl (pb : Fin 2 → 𝓞 D.host.E) : Finset (Pl D.host.E) := primesOf (pb 0 * pb 1)
abbrev PlOf (pb : Fin 2 → 𝓞 D.host.E) (i : Fin 2) : Type := {w : ↥(typePl pb) // pb i ∈ w.1.asIdeal}
abbrev PlAll (pb : Fin 2 → 𝓞 D.host.E) : Type := Σ i : Fin 2, PlOf pb i
instance finite_kP (w : Pl D.host.E) : Finite (kP w) :=
  Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
def resIso {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (v : PlAll pb) :
    ZMod (D.host.g v.1) ≃+* kP v.2.1.1 :=
  haveI := Fintype.ofFinite (kP v.2.1.1)
  ZMod.ringEquivOfPrime _ (h.prime v.1) (by rw [← Nat.card_eq_fintype_card]; exact h.deg1 v.1 _ v.2.2)
def compAt {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) {n : ℕ} (a : G0 (typePl pb) n) (v : PlAll pb) :
    GL (Fin n) (ZMod (D.host.g v.1)) :=
  Matrix.GeneralLinearGroup.map ((resIso h v).symm : kP v.2.1.1 →+* ZMod (D.host.g v.1)) (a v.2.1)
def tupleChar {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) {n : ℕ}
    (s : ∀ v : PlAll pb, SSParam (D.host.g v.1) ℂ n) (a : G0 (typePl pb) n) : ℂ :=
  haveI := Fintype.ofFinite (PlAll pb)
  ∏ v : PlAll pb, typeChar (s v) (compAt h a v)
def goodTypes {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb)
    (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) (n : ℕ) : Set (G0 (typePl pb) n → ℂ) :=
  tupleChar h '' {s | ∀ i : Fin 2, GoodAt (chiTame (H := D.host) om i) (fun w : PlOf pb i => s ⟨i, w⟩)}
theorem goodTypes_finite {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb)
    (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) (n : ℕ) : (goodTypes h om n).Finite :=
  (Set.toFinite _).image _
def goodIdem {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb)
    (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) (n : ℕ) : MonoidAlgebra ℂ (G0 (typePl pb) n) :=
  ∑ τ ∈ (goodTypes_finite h om n).toFinset, centralIdem τ
def eLin (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank) (e : G0 L.Pg L.r →₀ ℂ) :
    (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ) where
  toFun := eAct V β L e
  map_add' F F' := by
    funext x
    simp only [eAct, Finsupp.sum, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold actG0
    split_ifs
    · simp only [Pi.add_apply]; ring
    · simp
  map_smul' a F := by
    funext x
    simp only [eAct, Finsupp.sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold actG0
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
variable (D) in

def badPl : Finset (HeightOneSpectrum (𝓞 D.host.F)) := primesOf ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F)
def levelDatumAtBasePrime (V : HSp D) (pb : Fin 2 → 𝓞 D.host.E) (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ) : LevDat D.host.E ℂ V.rank :=
  datW V.rank (typePl pb) (P0 (typePl pb) V.rank ψ) Frm.A
abbrev Model (D : D7) (j : ℕ) : Type 1 := DSModel (D.sp.W j) (parW (D.sp.W j) (Formalism.L2.NTheta.wtOf D (D.sp.W j)))
abbrev EigSys (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ
section Spaces
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
  {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
  (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ)
  (j : ℕ) (β : GL (Fin (D.sp.W j).rank) (EAf D)) (M : Model D j)
def levP0 (pb : Fin 2 → 𝓞 D.host.E) (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ) (j : ℕ)
    (β : GL (Fin (D.sp.W j).rank) (EAf D)) : Set (GA D (D.sp.W j)) :=
  levG (D.sp.W j) β (levelDatumAtBasePrime (D.sp.W j) pb ψ)
def chiP0 (pb : Fin 2 → 𝓞 D.host.E) (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ) (j : ℕ)
    (β : GL (Fin (D.sp.W j).rank) (EAf D)) : GA D (D.sp.W j) → ℂ :=
  levChi (D.sp.W j) β (levelDatumAtBasePrime (D.sp.W j) pb ψ)
def eW : (GA D (D.sp.W j) → ℂ) →ₗ[ℂ] (GA D (D.sp.W j) → ℂ) :=
  eLin (D.sp.W j) β (levelDatumAtBasePrime (D.sp.W j) pb ψ) (goodIdem h om (D.sp.W j).rank).coeff
def goodForms : Submodule ℂ (MMap M) :=
  WgoodRec θ j M (levP0 pb ψ j β) (chiP0 pb ψ j β) (eW h om ψ j β)
def heckePart (c : EigSys D) : Submodule ℂ (MMap M) :=
  Wpart θ j M (levP0 pb ψ j β) (chiP0 pb ψ j β) (eW h om ψ j β) (badPl D) c
def occurring : Set (EigSys D) :=
  IxFull θ M (levP0 pb ψ j β) (chiP0 pb ψ j β) (badPl D) (eW h om ψ j β)
def IsOrthSum (I : Set (EigSys D)) : Prop :=
  I.Finite ∧
  goodForms θ h om ψ j β M = ⨆ c ∈ I, heckePart θ h om ψ j β M c ∧
  (iSupIndep fun c : I => heckePart θ h om ψ j β M c.1) ∧
  ∀ (μ : Measure (GA D (D.sp.W j))) (𝓕 : Set (GA D (D.sp.W j))), μ.IsHaarMeasure →
    IsFundamentalDomain (GQ (D.sp.W j)) 𝓕 μ → ∀ c ∈ I, ∀ c' ∈ I, c ≠ c' →
      ∀ T ∈ heckePart θ h om ψ j β M c, ∀ T' ∈ heckePart θ h om ψ j β M c', IsMultIP M μ 𝓕 T T' 0
end Spaces
def IsTypeFrame (V : HSp D) (β : GL (Fin V.rank) (EAf D)) : Prop :=
  ∃ (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (a : ℕ), IsBaseFrame V β Λ ((D.host.g 0 * D.host.g 1) ^ a)
def GoodFormsOrthSum (D : D7) : Prop :=
  ∀ (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
  ∀ (pb : Fin 2 → 𝓞 D.host.E) (h : IsTypeDatum D.host.g pb)
    (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ), IsGeneratorFamily (H := D.host) om →
  ∀ (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ), IsGenericPsi (typePl pb) ψ →
  ∀ (βm : GL (Fin (D.sp.W D.R.m).rank) (EAf D)), IsTypeFrame (D.sp.W D.R.m) βm → ∀ Mm : Model D D.R.m,
  ∀ j, 1 ≤ j → j ≤ D.R.m →
  ∀ (β : GL (Fin (D.sp.W j).rank) (EAf D)), IsTypeFrame (D.sp.W j) β → ∀ M : Model D j,
    IsOrthSum θ h om ψ j β M (occurring θ h om ψ D.R.m βm Mm)
example (D : D7) : (D.sp.W D.R.m).IsPosDef := by
  intro τ
  have h2 := D.R.two_le_m
  rw [D.sp.W_sigval _ (by omega) le_rfl, D.sp.W_rank _ (by omega) le_rfl]
  simp [Ranks.sigW, Ranks.r]
end GlobalTheory.IndefiniteRowSideFullHecke.GoodIdempotentBadPlaces


