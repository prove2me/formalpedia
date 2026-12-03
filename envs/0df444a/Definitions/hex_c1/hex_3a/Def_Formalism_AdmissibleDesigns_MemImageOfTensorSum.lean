-- Prove2me | Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
-- name    : Formalism_AdmissibleDesigns_MemImageOfTensorSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:38:48.730597+00:00
-- url     : https://prove2.me/theorems/c13a9444-1aa9-5a75-9b2d-ffa298bad439
-- title:
--   Mem Image Of Tensor Sum
-- statement:
--   Definitions and structural lemmas for Mem Image Of Tensor Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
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
open Classical Formalism.BasicNotions
namespace Formalism.MainNotions.N.KFin
open Formalism.NG
section Gen
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ]
  {L : Type} [AddCommGroup L] [Module O L]
  {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  {M : Type} [AddCommGroup M] [Module O M]
  (ρL : Representation O Γ L) (ρV : Representation O Γ V) (ρM : Representation O Γ M)
  (iL : L →ₗ[O] V) (qV : V →ₗ[O] M) (Zf : Submodule (FractionRing O) (Γ → V))
def finPreG : Submodule O (Γ → L) := (Zf.restrictScalars O).comap (LinearMap.compLeft iL Γ)
def FfG : Submodule O (H1z ρL) := ((finPreG iL Zf).comap (coZ1s ρL).subtype).map (Submodule.mkQ _)
def ImageOfFiniteCocycles : Submodule O (H1z ρM) :=
  (((Zf.restrictScalars O).map (LinearMap.compLeft qV Γ) ⊔ coB1 ρM).comap (coZ1s ρM).subtype).map (Submodule.mkQ _)
def LatBasisG (j : ℕ) : Prop :=
  ∃ κ' : Fin j → coZ1s ρL, (∀ a, (fun g => iL ((κ' a : Γ → L) g)) ∈ Zf) ∧
    (∀ z ∈ FfG ρL iL Zf, ∃ (b : Fin j → O) (c : O), c ≠ 0 ∧
      c • (z - ∑ a, b a • (Submodule.mkQ _ (κ' a) : H1z ρL)) = 0) ∧
    (∀ (b : Fin j → O) (c : O), c ≠ 0 → c • ∑ a, b a • (Submodule.mkQ _ (κ' a) : H1z ρL) = 0 → b = 0)
def kapG (j : ℕ) : Fin j → coZ1s ρL :=
  if h : LatBasisG ρL iL Zf j then h.choose else fun _ => 0
end Gen
section Lat
open Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A]
  (n : Type) [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n O)
end Lat
section Rec
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
abbrev Lr : Type := LatM (D.nd.O i) (D.nd.O i) {a // RepresentationBoundsCohomology.blk D.R a = 0} (Dd.ρk 0).toRingHom
abbrev Vr : Type := LatM (D.nd.O i) (FractionRing (D.nd.O i)) {a // RepresentationBoundsCohomology.blk D.R a = 0} (Dd.ρk 0).toRingHom
abbrev iLr : Lr i Dd →ₗ[D.nd.O i] Vr i Dd := iLM (D.nd.O i) _ (Dd.ρk 0).toRingHom
abbrev qVr : Vr i Dd →ₗ[D.nd.O i] blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0 := qVM (D.nd.O i) _ (Dd.ρk 0).toRingHom
abbrev tensr : Lr i Dd →ₗ[D.nd.O i] KO (D.nd.O i) →ₗ[D.nd.O i] blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0 :=
  tensM (D.nd.O i) _ (Dd.ρk 0).toRingHom
abbrev Γc (l : K.Col i dc) := KHf.Γn i dc (K.colIdx i dc l)
abbrev ρL (l : K.Col i dc) : Representation (D.nd.O i) ↥(Γc i dc l) (Lr i Dd) :=
  resRep (uRep (D.nd.O i) (M := Lr i Dd) Dd.r Dd.χ) (Γc i dc l)
abbrev ρV (l : K.Col i dc) : Representation (D.nd.O i) ↥(Γc i dc l) (Vr i Dd) :=
  resRep (uRep (D.nd.O i) (M := Vr i Dd) Dd.r Dd.χ) (Γc i dc l)
abbrev ρM (l : K.Col i dc) : Representation (D.nd.O i) ↥(Γc i dc l) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0) :=
  resRep (uRep (D.nd.O i) (M := blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0) Dd.r Dd.χ) (Γc i dc l)
abbrev Zf (l : K.Col i dc) : Submodule (FractionRing (D.nd.O i)) (↥(Γc i dc l) → Vr i Dd) :=
  KHf.fZ i dc (K.colIdx i dc l) (ρV i dc Dd l)
abbrev Ffr (l : K.Col i dc) := KHf.Ff i dc Dd.r Dd.χ (iLr i Dd) l
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
abbrev jr : ℕ → ℕ := KHf.jK i dc ρ π
def CobFin (l : K.Col i dc) : Prop := ∀ v : Vr i Dd, coD0 (ρV i dc Dd l) v ∈ Zf i dc Dd l
def LatBasis (l : K.Col i dc) : Prop :=
  LatBasisG (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l) (jr i dc ρ π (K.colIdx i dc l))
def κz (l : K.Col i dc) (a : Fin (jr i dc ρ π (K.colIdx i dc l))) :
    coZ1s (resRep (uRep (D.nd.O i) (M := Lr i Dd) Dd.r Dd.χ) (Γc i dc l)) :=
  kapG (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l) (jr i dc ρ π (K.colIdx i dc l)) a
def κ (l : K.Col i dc) (a : Fin (jr i dc ρ π (K.colIdx i dc l))) (g : D.nd.Om ≃ₐ[D.host.E] D.nd.Om) : Lr i Dd :=
  if h : g ∈ Γc i dc l then (κz i dc Dd ρ π l a : ↥(Γc i dc l) → Lr i Dd) ⟨g, h⟩ else 0
def FinFf (l : K.Col i dc) : Prop := Module.Finite (D.nd.O i) ↥(FfG (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l))
def RankFf (l : K.Col i dc) : Prop :=
  Module.finrank (D.nd.O i) (↥(FfG (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l)) ⧸
      Submodule.torsion (D.nd.O i) ↥(FfG (ρL i dc Dd l) (iLr i Dd) (Zf i dc Dd l))) =
    jr i dc ρ π (K.colIdx i dc l)
end Rec
section Unr
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
abbrev Icol (l : K.Col i dc) : Subgroup ↥(Γc i dc l) :=
  (Ine (F := D.host.E) (K.Aw i dc (K.colIdx i dc l))).subgroupOf (decs D.host.E (K.Aw i dc) (K.colIdx i dc l))
def UnrAdm (l : K.Col i dc) (f : ↥(Γc i dc l) → D.nd.O i) : Prop :=
  (∀ g h, f (g * h) = f g + f h) ∧ (∀ g ∈ Icol i dc l, f g = 0) ∧
    ∀ hn : K.plOf i dc (K.colIdx i dc l) ∈ placesOver D.host.E (D.nd.l i),
      Continuous fun g => KHf.eK (D.nbr i _ hn)
        (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (f (Br.iota D.nbr i _ hn g)))
def UnrHom (l : K.Col i dc) : Prop := ∃ f, UnrAdm i dc l f ∧ ∃ g, f g = 1
def uzOf (l : K.Col i dc) (f : ↥(Γc i dc l) → D.nd.O i) (hf : ∀ g h, f (g * h) = f g + f h) :
    Formalism.NG.coZ1s (Representation.trivial (D.nd.O i) ↥(Γc i dc l) ↥(Ideal.span {δO})) :=
  ⟨fun g => ⟨δO * f g, Ideal.mem_span_singleton'.2 ⟨f g, mul_comm _ _⟩⟩, fun g h => by
    apply Subtype.ext
    simp [hf, mul_add]⟩
def UnrFinIn (l : K.Col i dc) : Prop :=
  ∀ f (hf : UnrAdm i dc l f), Submodule.mkQ _ (uzOf i dc δO l f hf.1) ∈ KHf.HfE₂ i dc δO l
def uCol (l : K.Col i dc) : ↥(Γc i dc l) → D.nd.O i :=
  if h : UnrHom i dc l then h.choose else 0
theorem uCol_add (l : K.Col i dc) (g h : ↥(Γc i dc l)) : uCol i dc l (g * h) = uCol i dc l g + uCol i dc l h := by
  by_cases hU : UnrHom i dc l
  · have e : uCol i dc l = hU.choose := dif_pos hU
    rw [e]
    obtain ⟨⟨hadd, _, _⟩, _⟩ := hU.choose_spec
    exact hadd g h
  · have e : uCol i dc l = 0 := dif_neg hU
    rw [e]
    simp
def u (l : K.Col i dc) (g : D.nd.Om ≃ₐ[D.host.E] D.nd.Om) : D.nd.O i :=
  if h : g ∈ Γc i dc l then uCol i dc l ⟨g, h⟩ else 0
def uz (l : K.Col i dc) : Formalism.NG.coZ1s (Representation.trivial (D.nd.O i) ↥(Γc i dc l) ↥(Ideal.span {δO})) :=
  uzOf i dc δO l (uCol i dc l) (uCol_add i dc l)
end Unr
end Formalism.MainNotions.N.KFin


