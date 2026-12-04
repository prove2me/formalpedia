-- Prove2me | Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T12:49:12.088325+00:00
-- url     : https://prove2.me/theorems/ea3c9153-4f26-55e9-9a7e-8aa1bf0cdc10
-- title:
--   Theta Series Ties
-- statement:
--   Definitions and structural lemmas for Theta Series Ties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ThetaSeriesTies.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Geo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
def IsRightMul (γ : LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l) {n : ℕ} (x x' : Fin n → Dw.La) : Prop :=
  ∀ (b : Fin n) (a : Dw.La), (l.M : ℤ) ∣ Dw.EF (x' b) (cSep l • a) - Dw.EF (x b) (cSep l • liftLa γ a)
def IsOrbitFamily (Xo : Moduli Dw l) (c : Coeff l) (bad : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (d : DeltaDat Xo c n)
    {I : Type} (ℓ : I → (LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l)) (f : I → Rul Xo c) : Prop :=
  ∃ (Λ : GenLat E n) (N : ℕ) (x₀ : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F) (x : I → Fin n → Dw.La),
    Λ.Unimod ∧ Λ.TrivAt bad ∧ Λ.TrivAt d.l₂.M ∧ Λ.LevOK N d.l₂.M ∧ AdmX (l := l) true x₀ ∧ P ∈ harmL c Λ a ∧
      ∀ u, IsRightMul (ℓ u) x₀ (x u) ∧ AdmX (l := l) true (x u) ∧ IsShortRule Xo c d Λ N (x u) P (f u)
end Geo
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
def traceSpan (B : WeightFamilies.Prov D) {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K] [Algebra B.KO K]
    {n : ℕ} (z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j w) {P : Type} [Group P] (U : Subgroup P) (ψ : P → 𝓞 K)
    (s : Set (U → B.Cusp j w)) : Submodule (𝓞 K) (Fin n → K) :=
  Submodule.span (𝓞 K) ((fun f : U → B.Cusp j w => ∑ᶠ u : U, ψ (u : P) • z.symm (1 ⊗ₜ[B.KO] f u)) '' s)
section Adelic
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
abbrev WeilRep (D : D7) (i : Fin D.R.m) : Type :=
  GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (Datum.WO (Vc D i) (Wc D i) → ℂ)
def adForm (x : Fin (R.nW i) → D.what₂.LL) : Mult.MMap (R.MW i (sg0 D A)) :=
  (R.HW i (sg0 D A)).e ((R.FW i).j (sg0 D A) x)
def InCoefLat (h : GA D (Vc D i)) (w : (R.cV i).W) : Prop :=
  ∃ gramR c0R c0L, Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L ∧
    ∃ P ∈ nabAtr (labLL D) (lamV D i) (Bridge.hLat (Vc D i) (fin (Vc D i) h)), w = c0L i P
open Classical in

def levelTrace (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) : (GA D (Wc D i) → ℂ) →ₗ[ℂ] (GA D (Wc D i) → ℂ) :=
  gaL (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG fun g =>
    if hg : g ∈ U then D.what₂.embLL (((ψ ⟨g, hg⟩)⁻¹ : D.what₂.LLˣ) : D.what₂.LL) else 0
def singleSeries (ω : WeilRep D i) (φ : Datum.WO (Vc D i) (Wc D i) → ℂ) (h : GA D (Vc D i)) (w : (R.cV i).W)
    (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) : GA D (Wc D i) → ℂ := fun g =>
  Datum.thetaKO ω h g
    (Datum.pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.BV i) (onb (R.MW i (sg0 D A))) φ
      (R.ioP i (PiTensorProduct.tprod ℂ v) w))
def seriesSet (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ) (ω : WeilRep D i) (φ : Datum.WO (Vc D i) (Wc D i) → ℂ) :
    Set (Fin (R.nW i) → D.what₂.LL) :=
  {x | ∃ h ∈ GfC (Vc D i), ∃ w, InCoefLat R i h w ∧ ∀ v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ,
    adForm R i x (fun ρ => v ρ) = ph • levelTrace R i U ψ (singleSeries R i ω φ h w v)}
def IsKernel (ξ : Formalism.L2.Host.HChar D.host.E) (Q : Finset (Pl D.host.E)) (ω : WeilRep D i)
    (φ : Datum.WO (Vc D i) (Wc D i) → ℂ) : Prop :=
  ∃ (χ : (AE D)ˣ →* Circle) (ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ), ChrEq χ ξ ∧ (∀ PP ∈ Q, IsRes ξ PP (ξR PP)) ∧
    Datum.IsWeilDatumO R.ψ (Vc D i) (Wc D i) (Lift.chrTh (Lift.tup R.mu0 χ) R.eta ((i : ℕ) + 1)).1
      (Lift.chrTh (Lift.tup R.mu0 χ) R.eta ((i : ℕ) + 1)).2 ω ∧
    Datum.IsThPVecOf R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.ΛV i) (R.ΛW i) (R.βV i) (R.βW i)
      R.Pg Q ξR (R.vacP i) φ
open Classical in

def placesOver (t : T0) (p : ℕ) : Finset (Pl D.host.E) := (R.Q t).filter fun PP => (p : 𝓞 D.host.E) ∈ PP.asIdeal
def thetaBase (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (p : ℕ) :
    Submodule (𝓞 D.what₂.LL) (Fin (R.nW i) → D.what₂.LL) :=
  Submodule.span (𝓞 D.what₂.LL) {x | ∃ ω φ, IsKernel R i (R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)) (placesOver R (R.mu v) p) ω φ ∧
    x ∈ seriesSet R i U ψ ph ω φ}
def thetaTuple (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ) (t : T0) :
    Submodule (𝓞 D.what₂.LL) (Fin (R.nW i) → D.what₂.LL) :=
  Submodule.span (𝓞 D.what₂.LL) (seriesSet R i U ψ ph (R.ωP i t) (R.vP i t))
variable (A) in

abbrev srcDim (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) : ℕ := (A.MtCSD i t).lvlDim (A.leftGroupActionLift i t) U ψ
variable (A) in

def srcForm (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) :
    (Fin (srcDim A i t U ψ) → D.what₂.LL) →ₗ[D.what₂.LL] (A.MtCSD i t).Forms :=
  ((A.MtCSD i t).basis.equivFun.symm : (Fin (A.MtCSD i t).dim → D.what₂.LL) →ₗ[D.what₂.LL] (A.MtCSD i t).Forms) ∘ₗ
    ((A.MtCSD i t).lvlE (A.leftGroupActionLift i t) U ψ).mulVecLin
def IsClassSum (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ)
    (θ : (Fin (srcDim A i t U ψ) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL)) : Prop :=
  ∀ x, adForm R i (θ x) = ph • R.thF i t (jVx R i t (srcForm A i t U ψ x))
def ClassSumRational (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ) : Prop :=
  ∃ θ, IsClassSum R i t U ψ ph θ
end Adelic
def orthProj {K : Type} [Field K] [StarRing K] {n : ℕ} (Hm : Matrix (Fin n) (Fin n) K) (Z : Submodule K (Fin n → K)) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  (subE Z * orthPr Hm (subE Z)).mulVecLin
section Coord
variable {J : CoreJ D} [Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
def cutTo (fw : FWTie J R κ v₀) (i : Fin D.R.m) :
    cutR J.toCore.C ((i : ℕ) + 1) (κ i) →ₗ[J.Q.c.F] (Fin (R.nW i) → D.what₂.LL) :=
  (R.FW i).WK.subtype ∘ₗ (fw.e i).toLinearMap ∘ₗ Submodule.inclusion (cutR_le J.toCore.C ((i : ℕ) + 1) (κ i))
end Coord
theorem inR_succ (i : Fin D.R.m) : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
def thetaEig {T : Top D} (h : LawsP T) (j : ℕ) (w : WeightFamilies.Wt D j) {K : Type} [Field K] [NumberField K]
    [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
    (z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w) {P : Type} [Group P] (U : Subgroup P)
    (ψ : P → 𝓞 K) (ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)) : Submodule (𝓞 K) (Fin n → K) :=
  traceSpan (recB h.toLawsCore) z U ψ {f | IsOrbitFamily (T.Q.Xo j) T.Q.c (badN D) (wtA w) (T.dδ j w.n) (fun u : U => ℓ u)
    fun u => ((f u).1 : T.R j)}
section Comparison₂
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL]
instance algQ : Algebra T.Q.c.F D.what₂.LL := inst
variable {R : RealDat D A T.J.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
def cuspTo (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (i : Fin D.R.m) :
    (recB h.toLawsCore).Cusp ((i : ℕ) + 1) (κ i) →ₗ[(recB h.toLawsCore).KO] (Fin (R.nW i) → D.what₂.LL) :=
  cutTo fw i
def toForms (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (i : Fin D.R.m) {n : ℕ}
    (z : (Fin n → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((i : ℕ) + 1) (κ i)) :
    (Fin n → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL) :=
  (cuspTo h fw i).liftBaseChange D.what₂.LL ∘ₗ z.toLinearMap
structure OnTie (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ)
    (ι : Fin D.R.m) (wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)) (nT : ℕ)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (i : Bs.J)
    (z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι))
    (act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι))
    (inc : P →* G)
    (ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l))
    (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : ℂ)
    (y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)) : Prop
    extends FormTieK (recPJ h ((ι : ℕ) + 1) (inR_succ ι)) hinj EX p (κ ι) wL wF nT O v i z act where

  act_eq : IsLevAct T.toTop h ((ι : ℕ) + 1) (κ ι) (fun g => ℓ (inc g)) act

  U_eq : O.U = U.comap inc

  ψ_eq : ∀ (g : P) (hg : inc g ∈ U), ((O.ψ g : 𝓞 D.what₂.LL) : D.what₂.LL) = (ψ ⟨inc g, hg⟩ : D.what₂.LLˣ)

  e_eq : toForms h fw ι z ∘ₗ O.e i = (R.FW ι).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ toForms h fw ι z

  V₀_eq : O.V₀ i = LinearMap.range (O.e i)

  Th0_eq : O.Th0 v i = thetaEig h ((ι : ℕ) + 1) (κ ι) z O.U O.ψ fun g => ℓ (inc g)

  ThJ_eq : O.ThJ v i = (thetaBase R ι U ψ ph v p).comap ((toForms h fw ι z).restrictScalars (𝓞 D.what₂.LL))

  X₃_eq : O.X₃ v i = ((thetaTuple R ι U ψ ph (R.mu v)).comap ((toForms h fw ι z).restrictScalars (𝓞 D.what₂.LL))).map
    ((O.e i).restrictScalars (𝓞 D.what₂.LL))

  Mt_eq : O.Mt v i = ((A.MtCSD ι (R.mu v)).lvlNab (A.leftGroupActionLift ι (R.mu v)) U ψ).comap (y.toLinearMap.restrictScalars (𝓞 D.what₂.LL))

  θ'_eq : ClassSumRational R ι (R.mu v) U ψ ph →
    IsClassSum R ι (R.mu v) U ψ ph (toForms h fw ι z ∘ₗ O.θ' v i ∘ₗ y.symm.toLinearMap)

  eX_eq : y.toLinearMap ∘ₗ O.eX v i =
    ((A.MtCSD ι (R.mu v)).lvlOp (A.leftGroupActionLift ι (R.mu v)) U ψ (idemOf A.X)).mulVecLin ∘ₗ y.toLinearMap

  pr_eq : y.toLinearMap ∘ₗ O.pr v i =
    orthProj ((A.MtCSD ι (R.mu v)).lvlH (A.leftGroupActionLift ι (R.mu v)) U ψ)
      (perpOf ((A.MtCSD ι (R.mu v)).lvlH (A.leftGroupActionLift ι (R.mu v)) U ψ) ((LinearMap.ker (O.θ' v i)).map y.toLinearMap)) ∘ₗ
      y.toLinearMap
def LevelPin (R : RealDat D A T.J.Q.c.F) (ι : Fin D.R.m)
    (ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)) : Prop :=
  LevIs R ι (iotaW T.J ι) T.Q.l.M (Mfr T.Q.l) fun g => liftLa (ℓ g)
def ActionPin (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (ι : Fin D.R.m)
    (ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)) : Prop :=
  ∃ act : G → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι),
    IsLevAct T.toTop h ((ι : ℕ) + 1) (κ ι) ℓ act ∧ ∀ g F, cuspTo h fw ι (act g F) = (R.FW ι).ρ g (cuspTo h fw ι F)
def RunPin (R : RealDat D A T.J.Q.c.F) (ι : Fin D.R.m) (n : ℕ) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (p : ℕ) : Prop :=
  p = (if Formalism.EigenvalueLevelCeiling.plc v = D.host.pde then D.host.pde' else D.host.pde) ∧ (T.dδ ((ι : ℕ) + 1) n).pd = p ∧
    (∀ PP ∈ placesOver R (R.mu v) p, T.half₂ ≤ PP.asIdeal) ∧
    ∃ χ : (AE D)ˣ →* Circle, ChrEq χ (R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)) ∧
      ∀ (g : GA D (Wc D ι)) (x : (AE D)ˣ), IsDetRoot (Wc D ι) g x →
        ((T.xi (Matrix.GeneralLinearGroup.det (finHom (Wc D ι) g)) : ℂˣ) : ℂ) = ((χ x : Circle) : ℂ)
end Comparison₂
section Api
section Right
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
end Right
theorem orthProj_mem {K : Type} [Field K] [StarRing K] {n : ℕ} (Hm : Matrix (Fin n) (Fin n) K) (Z : Submodule K (Fin n → K))
    (x : Fin n → K) : orthProj Hm Z x ∈ Z := by
  have e : orthProj Hm Z x = (subE Z).mulVecLin ((orthPr Hm (subE Z)).mulVec x) := by
    simp [orthProj, Matrix.mulVec_mulVec]
  rw [e]
  exact (subspace_image_spec K n Z).2.le ⟨_, rfl⟩
example {K : Type} [Field K] [StarRing K] {n : ℕ} (Hm : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    orthProj Hm ⊥ x = 0 := orthProj_mem Hm ⊥ x
section
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
end
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
section Use
variable {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
    {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
    {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
    {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
    {inc : P →* G}
    {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
    {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
    {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
end Use
open Classical in

def charInt {K : Type} [Field K] [NumberField K] {P : Type} [Group P] (inc : P →* G) (U : Subgroup G) (ψ : U →* Kˣ) (g : P) :
    𝓞 K :=
  if hg : inc g ∈ U then
    ⟨(ψ ⟨inc g, hg⟩ : Kˣ), IsIntegral.of_pow (n := Nat.card U) Nat.card_pos (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]; exact isIntegral_one)⟩
  else 1
end Api
end GlobalTheory.OnTies


