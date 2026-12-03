-- Prove2me | Definitions.hex_a9.hex_e4.Def_Formalism_AdmissibleDesigns_TrCMemZ1D
-- name    : Formalism_AdmissibleDesigns_TrCMemZ1D
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:38:18.343813+00:00
-- url     : https://prove2.me/theorems/a9e4fcaa-d99f-5d75-b9f9-ef81aa4400e7
-- title:
--   Tr CMem Z1 D
-- statement:
--   Definitions and structural lemmas for Tr CMem Z1 D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrCMemZ1D.lean

import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
namespace Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
section Core
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A T' G : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G]
def TBClause (M : Type) [AddCommGroup M] [Module A M] [Module O M] [SMulCommClass A O M]
    (r : G →* A) (χ : G →* T'ˣ) (E : A) (Dw : Subgroup G) (ℓ cB cT deg : ℕ)
    (Hc F : Submodule O (H1z (resRep (uRep O (M := M) r χ) Dw))) : Prop :=
  F ≤ Hc ∧ cT ≤ cB ∧
    (∀ ψ : Ymod r χ E →ₗ[O] M, (∀ g ∈ Dw, ∀ y, ψ (uElt r χ g • y) = uElt r χ g • ψ y) →
      ∀ z : coZ1s (resRep (uRep O (M := M) r χ) Dw),
        (∀ g : Dw, (z : Dw → M) g = ψ (yY r χ E (g : G))) →
        ((ℓ : O) ^ cT) • (Submodule.mkQ _ z : H1z (resRep (uRep O (M := M) r χ) Dw)) ∈ F) ∧
    Module.length O (↥(Hc ⊓ divBy F ((ℓ : O) ^ cT)) ⧸
        F.comap (Hc ⊓ divBy F ((ℓ : O) ^ cT)).subtype) ≤
      Module.length O (O ⧸ Ideal.span {(ℓ : O)}) * (cT : ℕ∞) * ((deg : ℕ∞) + 1)
def YLoc (M : Type) [AddCommGroup M] [Module A M] [Module O M] [SMulCommClass A O M]
    (r : G →* A) (χ : G →* T'ˣ) (E : A) (Dw : Subgroup G) [TopologicalSpace Dw] : Prop :=
  ∀ ψ : Ymod r χ E →ₗ[O] M, (∀ g ∈ Dw, ∀ y, ψ (uElt r χ g • y) = uElt r χ g • ψ y) →
    IsLocallyConstant fun g : Dw => ψ (yY r χ E (g : G))
end Core
section Local
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    (O : Type) [CommRing O] [Algebra O LL]
structure TwLat (e : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mLL : Module LL V]
  [mQ : Module Qp V]
  [tQ : IsScalarTower Qp LL V]
  [mO : Module O V]
  [tO : IsScalarTower O LL V]
  [top : TopologicalSpace V]
  [cadd : ContinuousAdd V]
  [csm : ContinuousConstSMul LL V]
  [imt : IsModuleTopology LL V]
  [fd : FiniteDimensional LL V]
  ρ : Representation LL G V
  L : Lattice (O := O) ρ
  cont : ∀ x, Continuous fun g => ρ g x
  mat : IsMatLat (ρ := ρ) L.T (epsTw PD e)
attribute [instance] TwLat.acg TwLat.mLL TwLat.mQ TwLat.tQ TwLat.mO TwLat.tO TwLat.top TwLat.cadd TwLat.csm
  TwLat.imt TwLat.fd
structure YtLat where
  V : Type
  [acg : AddCommGroup V]
  [mLL : Module LL V]
  [mQ : Module Qp V]
  [tQ : IsScalarTower Qp LL V]
  [mO : Module O V]
  [tO : IsScalarTower O LL V]
  [top : TopologicalSpace V]
  [cadd : ContinuousAdd V]
  [csm : ContinuousConstSMul LL V]
  [imt : IsModuleTopology LL V]
  [fd : FiniteDimensional LL V]
  ρ : Representation LL G V
  L : Lattice (O := O) ρ
  cont : ∀ x, Continuous fun g => ρ g x
  p : V →ₗ[LL] LL
  p_inv : ∀ g v, p (ρ g v) = p v
  p_int : ∀ v ∈ L.T, p v ∈ Set.range (algebraMap O LL)
  e₀ : V
  e₀_mem : e₀ ∈ L.T
  p_e₀ : p e₀ = 1
attribute [instance] YtLat.acg YtLat.mLL YtLat.mQ YtLat.tQ YtLat.mO YtLat.tO YtLat.top YtLat.cadd YtLat.csm
  YtLat.imt YtLat.fd
variable {PD LL O}
def YtCrys (Y : YtLat (G := G) (Qp := Qp) LL O) (J : (K →ₐ[Qp] LL) → Set ℤ) : Prop :=
  IsCrys PD Y.ρ ∧ ∀ τ, JumpsInV PD Y.ρ τ (J τ)
end Local
section Transport
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {O' : Type} [CommRing O'] (σ : O' ≃+* O)
    {A T' GG : Type} [Ring A] [Algebra O' A] [CommRing T'] [Algebra T' A] [Group GG]
    {M : Type} [AddCommGroup M] [Module A M] [Module O' M] [SMulCommClass A O' M]
    (r : GG →* A) (χ : GG →* T'ˣ) (E : A) (Dw : Subgroup GG) (eG : Dw ≃* G)
variable (PD LL O M) in

structure CoefDict (e : ℕ) where
  Ce : TwLat PD LL O e
  u : M ≃+ (Ce.V ⧸ Ce.L.T)
  u_smul : ∀ (a : O') (m : M), u (a • m) = σ a • u m
  u_act : ∀ (g : Dw) (m : M), u (uElt r χ (g : GG) • m) = actD Ce.L (eG g) (u m)
def PsiExt {e : ℕ} (Y : YtLat (G := G) (Qp := Qp) LL O) (Cd : CoefDict PD LL O σ M r χ Dw eG e) : Prop :=
  ∀ ψ : Ymod r χ E →ₗ[O'] M, (∀ g ∈ Dw, ∀ y, ψ (uElt r χ g • y) = uElt r χ g • ψ y) →
    ∃ φ : Y.V →ₗ[O] (Cd.Ce.V ⧸ Cd.Ce.L.T),
      (∀ g, ∀ y ∈ Y.L.T, Y.p y = 0 → φ (Y.ρ g y) = actD Cd.Ce.L g (φ y)) ∧
      ∀ g : Dw, φ (Y.ρ (eG g) Y.e₀ - Y.e₀) = Cd.u (ψ (yY r χ E (g : GG)))
variable {σ r χ E Dw eG}
def trC {e : ℕ} (Cd : CoefDict PD LL O σ M r χ Dw eG e) (z : Dw → M) : G → Cd.Ce.V ⧸ Cd.Ce.L.T :=
  fun g => Cd.u (z (eG.symm g))
end Transport
section Record
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
abbrev Dw (n : ℕ) : Subgroup (GE D.nd) := (Aw i dc n).decompositionSubgroup D.host.E
abbrev Mc (c : Fin (D.R.t + 1)) : Type := blockRestrictedRepresentationType (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R) Dd.ρk c
abbrev ρc (c : Fin (D.R.t + 1)) (n : ℕ) : Representation (D.nd.O i) (Dw i dc n) (Mc i Dd c) :=
  resRep (uRep (D.nd.O i) (M := Mc i Dd c) Dd.r Dd.χ) (Dw i dc n)
def Hc (c : Fin (D.R.t + 1)) (n : ℕ) : Submodule (D.nd.O i) (H1z (ρc i dc Dd c n)) :=
  Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.lcH1 (ρc i dc Dd c n)
def Fc (c : Fin (D.R.t + 1)) (n : ℕ) : Submodule (D.nd.O i) (H1z (ρc i dc Dd c n)) :=
  if (c : ℕ) = 1 then
    Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.lcH1 (ρc i dc Dd c n) ⊓
      unrH1 (ρc i dc Dd c n) ((Ine (F := D.host.E) (Aw i dc n)).subgroupOf (Dw i dc n))
  else ⊥
def TBTarget (cB : ℕ) : Prop :=
  ∀ n ∈ rowsN i dc, ∀ c : Fin (D.R.t + 1), 1 ≤ (c : ℕ) →
    TBClause (Mc i Dd c) Dd.r Dd.χ Dd.E (Dw i dc n) (D.nd.l i) cB cB (Formalism.MainNotions.N.locDeg D.host.E (plOf i dc n))
      (Hc i dc Dd c n) (Fc i dc Dd c n)
theorem mem_plSet {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    w ∈ plSet i dc := by
  simp only [plSet, Finset.mem_union]
  exact Or.inl ((dc.cover w).2 hw)
theorem Dw_idx {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    Dw i dc (idx i dc w) = Dec (F := D.host.E) (D.nd.plOm.1 w) := by
  have hm := mem_plSet i dc hw
  have hpl : plOf i dc (idx i dc w) = w := by
    simp [plOf, idx, hm]
  simp only [Dw, Aw, hpl, ReciprocityTheory.Gal.Dec]
def eW {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    ↥(Dw i dc (idx i dc w)) ≃* Br.G D.nbr i w hw :=
  (MulEquiv.subgroupCongr (Dw_idx i dc hw)).trans (D.nbr i w hw).e
def Jr {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)} (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) :
    (Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) → Set ℤ :=
  fun τ => {a | IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r π))) τ a}
def selfO {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    D.nd.O i ≃+* ↥(OL (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL) :=
  (D.nbr i w hw).eO
def TBDict : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), w ∈ dc.row →
    ∀ c : Fin (D.R.t + 1), 1 ≤ (c : ℕ) →
      ∃ (Y : YtLat (G := Br.G D.nbr i w hw) (Qp := ℚ_[D.nd.l i]) ↥(TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL.1
          ↥(OL (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL))
        (Cd : CoefDict (Br.PD D.loc D.nbr i w hw) ↥(TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL.1
          ↥(OL (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL) (selfO i hw) (Mc i Dd c) Dd.r Dd.χ (Dw i dc (idx i dc w))
          (eW i dc hw) ((c : ℕ) - 1)),
        YtCrys (PD := Br.PD D.loc D.nbr i w hw) Y (Jr i r π (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)) ∧
        PsiExt (selfO i hw) Dd.r Dd.χ Dd.E (Dw i dc (idx i dc w)) (eW i dc hw) Y Cd ∧
        YLoc (O := D.nd.O i) (Mc i Dd c) Dd.r Dd.χ Dd.E (Dw i dc (idx i dc w))
end Record
end Formalism.MainNotions.N.K.TB
end


