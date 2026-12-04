-- Prove2me | Definitions.hex_30.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParameterTransferTypes
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParameterTransferTypes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T17:04:57.184791+00:00
-- url     : https://prove2.me/theorems/30f12533-6a55-5601-8fe0-83ea09b6e6ae
-- title:
--   Parameter Transfer Types
-- statement:
--   Definitions and structural lemmas for Parameter Transfer Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParameterTransferTypes.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.ParameterTransferTypes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Satake
abbrev Sys (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ
def SpanAt (V : HSp D) (e : AE D) (M : Matrix (Fin V.rank) (Fin V.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))
    (γ : GA D V) : Prop :=
  (∀ y ∈ Formalism.L2.NTheta.LamHat V, ∃ z, IntVec z ∧
    (fun a => finPart D e * (finMat D.sp.cm.sig V.gram γ).mulVec y a) = fun a => finPart D e * M.mulVec z a) ∧
  (∀ z, IntVec z → ∃ y ∈ Formalism.L2.NTheta.LamHat V,
    (fun a => finPart D e * (finMat D.sp.cm.sig V.gram γ).mulVec y a) = fun a => finPart D e * M.mulVec z a)
def IsFlagBasis (V : HSp D) (e : AE D) (B : Matrix (Fin V.rank) (Fin V.rank) (AE D)) : Prop :=
  SpanAt V e (B.map (finPart D)) 1 ∧
    (cA D e = e → ∀ i j : Fin V.rank, (i : ℕ) + j + 1 < V.rank →
      e * ∑ a, ∑ b, cA D (B a i) * incA D (V.gram a b) * B b j = 0)
def IwExp (V : HSp D) (e : AE D) (ϖ : D.host.E) (B : Matrix (Fin V.rank) (Fin V.rank) (AE D)) (γ : GA D V)
    (a : Fin V.rank → ℤ) : Prop :=
  ∃ N : Matrix (Fin V.rank) (Fin V.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E),
    (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
    SpanAt V e (B.map (finPart D) * N * Matrix.diagonal fun i => finPart D (incA D (ϖ ^ a i))) γ
open Classical in

def sphVal {n : ℕ} (inert : Prop) (q : ℕ) (α : Fin n → ℂ) (a : Fin n → ℤ) : ℂ :=
  ∏ i : Fin n, if inert → 2 * (i : ℕ) + 1 < n then
    (α i * (((q : ℝ) ^ (-(((n : ℝ) - 1 - 2 * (i : ℕ)) / 2)) : ℝ) : ℂ)) ^ a i else 1
def HasPar (V : HSp D) (J : Set (GA D V)) (χ : GA D V → ℂ) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (c : Sys D) (P : HeightOneSpectrum (𝓞 D.host.E)) (s : Multiset ℂ) : Prop :=
  ∃ (α : Fin V.rank → ℂ) (e f : AE D) (ϖ : 𝓞 D.host.E) (B : Matrix (Fin V.rank) (Fin V.rank) (AE D)),
    Finset.univ.val.map α = s ∧ (∀ i, α i ≠ 0) ∧
    IsPrimeIdem P e f ∧ ϖ ∈ P.asIdeal ∧ ϖ ∉ P.asIdeal ^ 2 ∧ IsFlagBasis V e B ∧
    (cA D e = e → (∀ i, α i * α i.rev = 1) ∧ ∀ i, i.rev = i → α i = 1) ∧
    ∀ (d : List ℤ) (Rp : Finset (GA D V)), Hecke₂ V J χ S P d Rp →
      ∃ a : GA D V → Fin V.rank → ℤ, (∀ γ ∈ Rp, IwExp V e (ϖ : D.host.E) B γ (a γ)) ∧
        c P d = ∑ γ ∈ Rp, sphVal (cA D e = e) (Ideal.absNorm P.asIdeal) α (a γ)
def str (x : ℂ) (q t : ℕ) : Multiset ℂ :=
  (Multiset.range t).map fun k => x * (((q : ℝ) ^ (((t : ℝ) - 1) / 2 - (k : ℝ)) : ℝ) : ℂ)
def typeSub (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank) : Submodule ℂ (GA D V → ℂ) where
  carrier := {F | HasType V β L F}
  add_mem' := by
    intro F F' hF hF' κ hκ h
    simp only [Pi.add_apply, hF κ hκ h, hF' κ hκ h, mul_add]
  zero_mem' := by intro κ _ h; simp
  smul_mem' := by
    intro a F hF κ hκ h
    simp only [Pi.smul_apply, smul_eq_mul, hF κ hκ h]
    ring
def eigSub (V : HSp D) (J : Set (GA D V)) (χ : GA D V → ℂ) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (c : Sys D) : Submodule ℂ (GA D V → ℂ) :=
  ⨅ (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) (Rp : Finset (GA D V)) (_ : Hecke₂ V J χ S P d Rp),
    LinearMap.ker (heckeLin V Rp - c P d • LinearMap.id)
example (α : Fin 2 → ℂ) : 4 * sphVal False 4 α ![1, 0] + sphVal False 4 α ![0, 1] = 2 * (α 0 + α 1) := by
  have h1 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e1 : -((((2 : ℕ) : ℝ) - 1 - 2 * (((0 : Fin 2) : ℕ) : ℝ)) / 2) = -((1 : ℝ) / 2) := by norm_num
  have e2 : -((((2 : ℕ) : ℝ) - 1 - 2 * (((1 : Fin 2) : ℕ) : ℝ)) / 2) = (1 : ℝ) / 2 := by norm_num
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  simp only [sphVal, Fin.prod_univ_two, false_imp_iff, if_true, e1, e2, h4, h1, h2]
  simp
  ring
example (x : ℂ) (q t : ℕ) : (str x q t).card = t := by simp [str]
end Satake
section Spaces
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
open Classical in

def badS (t : T) : Finset (HeightOneSpectrum (𝓞 D.host.F)) :=
  (R.Pg ∪ R.Q t).image fun PP => PP.under (𝓞 D.host.F)
def lvlP : Option Bool → LevelP R.Pg D.R.r ℂ
  | none => R.triv
  | some b => R.levL F b (sg0 D A)
variable (i : Fin D.R.m) (t : T) (P : LevelP R.Pg D.R.r ℂ)
def JW : Set (GA D (Wc D i)) := levS _ (R.βW i) (R.datWp i P)
def chW : GA D (Wc D i) → ℂ := levChi _ (R.βW i) (R.datWp i P)
def datV : LevDat D.host.E ℂ (Vc D i).rank := withP (R.datVt i t) P
def JV : Set (GA D (Vc D i)) := levS _ (R.βV i) (datV R i t P)
def chV : GA D (Vc D i) → ℂ := levChi _ (R.βV i) (datV R i t P)
def MW : Submodule ℂ (R.HW i (sg0 D A)).H := (R.Wat i (sg0 D A) P).comap (R.HW i (sg0 D A)).e
def MWc (c : Sys D) : Submodule ℂ (R.HW i (sg0 D A)).H :=
  (partFull R.θ (R.MW i (sg0 D A)) (JW R i P) (chW R i P) (badS R t) c ⊓ R.Wat i (sg0 D A) P).comap
    (R.HW i (sg0 D A)).e
def IxW : Set (Sys D) := IxFull R.θ (R.MW i (sg0 D A)) (JW R i P) (chW R i P) (badS R t) (R.eWf i (sg0 D A))
def cmpV (ℓ : (R.cV i).W →ₗ[ℂ] ℂ) : (R.HV i t).H →ₗ[ℂ] (GA D (Vc D i) → ℂ) :=
  ℓ.compLeft (GA D (Vc D i)) ∘ₗ R.extV i t
def eV : (GA D (Vc D i) → ℂ) →ₗ[ℂ] (GA D (Vc D i) → ℂ) :=
  gaL (Vc D i) (R.βV i) (R.datVt i t) R.eG (RealDat.eC (A := A) (sg0 D A))
def XV : Submodule ℂ (R.HV i t).H :=
  ⨅ ℓ : (R.cV i).W →ₗ[ℂ] ℂ, (typeSub _ (R.βV i) (datV R i t P)).comap (cmpV R i t ℓ)
def V0 : Submodule ℂ (R.HV i t).H :=
  XV R i t P ⊓ ⨅ ℓ : (R.cV i).W →ₗ[ℂ] ℂ, (LinearMap.ker (eV R i t - LinearMap.id)).comap (cmpV R i t ℓ)
def XVc (c' : Sys D) : Submodule ℂ (R.HV i t).H :=
  XV R i t P ⊓ ⨅ ℓ : (R.cV i).W →ₗ[ℂ] ℂ,
    (eigSub _ (JV R i t P) (chV R i t P) (badS R t) c').comap (cmpV R i t ℓ)
def projectedFormsSystemPart (c' : Sys D) : Submodule ℂ (R.HV i t).H := V0 R i t P ⊓ XVc R i t P c'
def Transfer (c c' : Sys D) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 D.host.E), OffS D (badS R t) w → ∃ s : Multiset ℂ,
    HasPar (Wc D i) (JW R i P) (chW R i P) (badS R t) c w s ∧
    HasPar (Vc D i) (JV R i t P) (chV R i t P) (badS R t) c' w
      ((s + str (((R.C.mu0 i * R.xiH t).val w : ℂˣ) : ℂ) (Ideal.absNorm w.asIdeal) D.R.t).map
        fun z => z * (((R.C.eta.val w)⁻¹ : ℂˣ) : ℂ))
def thStar : (R.HW i (sg0 D A)).H →ₗ[ℂ] (R.HV i t).H := LinearMap.adjoint (R.thG i t)
def Z0 : Submodule ℂ (R.HV i t).H := (MW R i P).map (thStar R i t)
def OntoPartAt : Prop :=
  ∀ c ∈ IxW R i t P, (∃ c', Transfer R i t P c c') ∧
    ∀ c', Transfer R i t P c c' → (MWc R i t P c).map (thStar R i t) = projectedFormsSystemPart R i t P c'
def InjPartAt : Prop :=
  ∀ c ∈ IxW R i t P, (∃ c', Transfer R i t P c c') ∧
    ∀ c', Transfer R i t P c c' → Disjoint (projectedFormsSystemPart R i t P c') (LinearMap.ker (R.thG i t))
def SumAt : Prop :=
  (Z0 R i t P = ⨆ (c : IxW R i t P) (c' : Sys D) (_ : Transfer R i t P c c'), projectedFormsSystemPart R i t P c') ∧
    iSupIndep fun c : IxW R i t P => ⨆ (c' : Sys D) (_ : Transfer R i t P c c'), projectedFormsSystemPart R i t P c'
def KerAt : Prop :=
  let I : Set (Sys D) := {c' | (∀ w d, (¬ ∃ Rp, Hecke₂ (Vc D i) (JV R i t P) (chV R i t P) (badS R t) w d Rp) →
    c' w d = 0) ∧ ¬ ∃ c ∈ IxW R i t P, Transfer R i t P c c'}
  (LinearMap.ker (R.thG i t) ⊓ V0 R i t P = ⨆ c' : I, projectedFormsSystemPart R i t P c') ∧ iSupIndep fun c' : I => projectedFormsSystemPart R i t P c'
def AllGoodAt : Prop :=
  ∀ c ∈ IxW R i t P, ∀ c', Transfer R i t P c c' → XVc R i t P c' ≤ V0 R i t P
def BijAt : Prop :=
  Disjoint (MW R i P) (LinearMap.ker (thStar R i t)) ∧
    Module.finrank ℂ (Z0 R i t P) = Module.finrank ℂ (MW R i P)
def ThetaOntoAt : Prop := (V0 R i t P).map (R.thG i t) = MW R i P
def GoodTypes : Prop :=
  ∀ k : Fin 2, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    ∃ L : GlobalTheory.GLq.LabelDatum (D.host.g k), L.teich = D.ntypes.teichC k ∧
      (∀ f, D.ntypes.eSer k f = GlobalTheory.GLq.eSerC L D.R.r f) ∧
      ∀ (v : D.nd.PlG k) (j : Fin D.R.m) (a : (ZMod (D.host.g k))ˣ),
        algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) (a : ZMod (D.host.g k)) = L.gen 1 →
        L.teich (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
            ((D.nd.chiT k v j : (ZMod (D.host.g k))ˣ) : ZMod (D.host.g k))) =
          ((R.C.W.om k a ^ (2 * ((j : ℕ) + 1)) : ℂˣ) : ℂ) ∨
        L.teich (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
            ((D.nd.chiT k v j : (ZMod (D.host.g k))ˣ) : ZMod (D.host.g k))) =
          (((R.C.W.om k a ^ (2 * ((j : ℕ) + 1)))⁻¹ : ℂˣ) : ℂ)
structure HidaSetting : Prop where
  lev : R.toLevCh.Is A.μ0
  grp : R.IsGrp F
  fam : R.IsFam
  models : R.IsModels
  chain : R.IsChain
  thP : R.IsThP
  scal : R.IsScal F
  params : ∃ L : SizeData₂ D, Nonempty (ParameterChoice' D L)
  good : GoodTypes R
def LiftOnto : Prop := HidaSetting R F → ∀ i t b, OntoPartAt R i t (lvlP R F b)
def LiftInj : Prop := HidaSetting R F → ∀ i t b, InjPartAt R i t (lvlP R F b)
def ThetaOnto : Prop := HidaSetting R F → ∀ i t b, ThetaOntoAt R i t (lvlP R F b)
def FullEigenspaces : Prop :=
  HidaSetting R F → ∀ i t b, SumAt R i t (lvlP R F b) ∧ KerAt R i t (lvlP R F b) ∧ AllGoodAt R i t (lvlP R F b) ∧
    BijAt R i t (lvlP R F b)
end Spaces
end GlobalTheory.IndefiniteRowSideFullHecke.ParameterTransferTypes
end


