-- Prove2me | Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:52:40.814686+00:00
-- url     : https://prove2.me/theorems/bdb7beb1-ef4a-5c0e-b5f4-6c9f82c7b809
-- title:
--   Emb Short Th Le Theta Plain
-- statement:
--   Definitions and structural lemmas for Emb Short Th Le Theta Plain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/EmbShortThLeThetaPlain.lean

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
def levFull {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H) (l : Level H)
    (γ : LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l) : (Dw.La →ₗ[𝓞 E] Dw.La) × (Dw.La →ₗ[𝓞 E] Dw.La) :=
  (liftLa γ, LinearMap.id)
variable {D : D7}
def thetaPlain {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) :
    Submodule (𝓞 B.KO) X.Forms :=
  X.emb wL (X.thAll wL) ^ T * X.emb wF (X.shortTh wF) ⊔
    X.emb wL (X.thAll wL) ^ (T - WeightFamilies.dimY D j) * X.emb (X.wF0 wL wF) (X.shortTh (X.wF0 wL wF)) ⊔
    X.emb ka (X.shortTh ka)
def sigRec (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) {j : ℕ} (ka wL wF : WeightFamilies.Wt D j)
    (T : ℕ) : 𝓞 B.KO :=
  nnW B hinj EX ka * (((D.host.g 0 * D.host.g 1) ^ (D.R.f * D.R.r * wF.n) *
    pPow D (T * c2 D wL + c2 D wF) (T * cHalf wL + cHalf wF) (T * cHalf wL + cHalf wF) : ℕ) : 𝓞 B.KO)
def spanK {F : Type} [Field F] {K : Type} [Field K] [NumberField K] [Algebra F K] {C : Type} [AddCommGroup C] [Module F C]
    {n : ℕ} (z : (Fin n → K) ≃ₗ[K] K ⊗[F] C) (s : Set C) : Submodule (𝓞 K) (Fin n → K) :=
  Submodule.span (𝓞 K) ((fun f : C => z.symm (1 ⊗ₜ[F] f)) '' s)
structure FormTie {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P6 j)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra B.KO K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (v : HeightOneSpectrum (𝓞 K)) (i : Bs.J)
    (z : (Fin (O.nZ i) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j ka) (act : P → B.Cusp j ka → B.Cusp j ka) : Prop where
  Ms_eq : O.Ms i = spanK z (B.Mlat j ka : Set _)
  rho_eq : ∀ (g : P) (F : B.Cusp j ka), O.ρ i g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)
  Th_eq : O.Th v i = spanK z {F | X.inc ka F ∈ X.Theta (scalOfP B hinj EX p ka wL wF T) ka wL wF T}
  σ_eq : O.σ v i = algebraMap B.KO K (sigRec B hinj EX ka wL wF T : 𝓞 B.KO)
  ThK_fg : (O.ThK v i).FG
  ThK_ge : spanK z {F | X.inc ka F ∈ thetaPlain X ka wL wF T} ≤ O.ThK v i
def IsLevAct (T : Top D) (h : LawsP T) (j : ℕ) (w : WeightFamilies.Wt D j) {P : Type}
    (ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l))
    (act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w) : Prop :=
  ∀ g F, ((act g F).1 : T.R j) = actLev (Xo := T.Q.Xo j) T.Q.c (levFull (T.Q.Dw j) T.Q.l) (ℓ g) F.1
structure FormTieK {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P6 j)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra B.KO K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (v : HeightOneSpectrum (𝓞 K)) (i : Bs.J)
    (z : (Fin (O.nZ i) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j ka) (act : P → B.Cusp j ka → B.Cusp j ka) : Prop where
  Ms_eq : O.Ms i = spanK z (B.Mlat j ka : Set _)
  rho_eq : ∀ (g : P) (F : B.Cusp j ka), O.ρ i g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)
  Th_eq : O.Th v i = spanK z {F | X.inc ka F ∈ X.Theta (scalOfP B hinj EX p ka wL wF T) ka wL wF T}
  σ_eq : O.σ v i = algebraMap B.KO K (sigRec B hinj EX ka wL wF T : 𝓞 B.KO)
  ThK_eq : O.ThK v i = spanK z (X.shortTh ka : Set _)
def ProductsShort {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) : Prop :=
  thetaPlain X ka wL wF T ≤ X.emb ka (X.shortTh ka)
def withCoeff {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n n' : ℕ} (d : DeltaDat Xo c n)
    (φ : (Fin n' → LevQ Dw d.l₂) → c.F) : DeltaDat Xo c n' :=
  ⟨d.pd, d.I, d.l₂, d.Xo₂, d.c₂, d.hF, d.r, d.m, d.nab₂, d.cδ, φ⟩
def OneCover (T : Top D) (j : ℕ) : Prop :=
  ∀ n, ∃ φ, T.dδ j n = withCoeff (T.dδ j 0) φ
section Span
variable {F : Type} [Field F] {K : Type} [Field K] [NumberField K] [Algebra F K] {C : Type} [AddCommGroup C] [Module F C]
  {n : ℕ} (z : (Fin n → K) ≃ₗ[K] K ⊗[F] C)
example : spanK z (∅ : Set C) = ⊥ := by simp [spanK]
example : spanK z ({0} : Set C) = ⊥ := by simp [spanK]
end Span
section Short
variable {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra B.KO K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
end Short
def repCoord {F : Type} [Field F] {K : Type} [Field K] [Algebra F K] {C : Type} [AddCommGroup C] [Module F C]
    {n : ℕ} (z : (Fin n → K) ≃ₗ[K] K ⊗[F] C) {P : Type} [Group P] (ρ : Representation F P C) :
    Representation K P (Fin n → K) where
  toFun g := z.symm.toLinearMap ∘ₗ (ρ g).baseChange K ∘ₗ z.toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [Module.End.one_eq_id]
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp]
def topOfCover (T : Top D) {m : ℕ → ℕ} (d : ∀ j, DeltaDat (T.Q.Xo j) T.Q.c (m j))
    (φ : ∀ j n, (Fin n → LevQ (T.Q.Dw j) (d j).l₂) → T.Q.c.F) : Top D :=
  { T with dδ := fun j n => withCoeff (d j) (φ j n) }
end GlobalTheory.FormTies


