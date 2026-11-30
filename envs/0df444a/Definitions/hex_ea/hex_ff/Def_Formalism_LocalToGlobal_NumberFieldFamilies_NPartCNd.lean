-- Prove2me | Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:02:58.82706+00:00
-- url     : https://prove2.me/theorems/eaff0c31-05dc-4472-b1f9-b1053601f54b
-- title:
--   NPart CNd
-- statement:
--   Definitions and structural lemmas for NPart CNd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNd.lean

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_10.hex_8f.Thm_Formalism_GaloisCohomology_above_finite
import Theorems.hex_3c.hex_d7.Thm_Formalism_GaloisCohomology_chi_exists
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Fam.NPC
section Gen
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
def exceptionalPlaces (l : ℕ) : Set (HeightOneSpectrum (𝓞 H.E)) :=
  {v | (v ∈ placesOver H.E (H.g 0) ∨ v ∈ placesOver H.E (H.g 1) ∨
      v ∈ placesOver H.E (if l = H.pde then H.pde' else H.pde)) ∧
    v ∉ placesOver H.E l}
def GenAt0 (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 H.E))) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) : Prop :=
  IsSplitPl H v ∧ v ∉ placesOver H.E l ∧ v ∉ exceptionalPlaces H l ∧ v ∉ Q ∧ 1 ≤ k ∧ k ≤ R.nV
set_option synthInstance.maxHeartbeats 400000 in

structure LocBase0 where
  Oc : ℕ → what₂.places.Pl → Type
  [ringOc : ∀ j w, CommRing (Oc j w)]
  [domOc : ∀ j w, IsDomain (Oc j w)]
  [dvrOc : ∀ j w, IsDiscreteValuationRing (Oc j w)]
  [algOc : ∀ j w, haveI : Fact (what₂.places.resChar w).Prime := ⟨what₂.places.resChar_prime w⟩
    Algebra ℤ_[what₂.places.resChar w] (Oc j w)]
  [finOc : ∀ j w, haveI : Fact (what₂.places.resChar w).Prime := ⟨what₂.places.resChar_prime w⟩
    Module.Finite ℤ_[what₂.places.resChar w] (Oc j w)]
  [topOc : ∀ j w, TopologicalSpace (Oc j w)]
  [trOc : ∀ j w, IsTopologicalRing (Oc j w)]
  Oc_adic : ∀ j w, IsAdic (IsLocalRing.maximalIdeal (Oc j w))
  Oc_complete : ∀ j w, IsAdicComplete (IsLocalRing.maximalIdeal (Oc j w)) (Oc j w)
  ec : ∀ j w, what₂.LL →+* FractionRing (Oc j w)
  ec_w : ∀ j w (x : what₂.LL), 0 ≤ what₂.places.val w x ↔
    ec j w x ∈ (algebraMap (Oc j w) (FractionRing (Oc j w))).range
  V : ℕ → what₂.places.Pl → Type
  [acgV : ∀ j w, AddCommGroup (V j w)]
  [modV : ∀ j w, Module (FractionRing (Oc j w)) (V j w)]
  [modVO : ∀ j w, Module (Oc j w) (V j w)]
  [towV : ∀ j w, IsScalarTower (Oc j w) (FractionRing (Oc j w)) (V j w)]
  iV : ∀ j w, what₂.MtL (what₂.muTw w) j →ₛₗ[ec j w] V j w
  iV_basis : ∀ j w (b : Module.Basis (Module.Free.ChooseBasisIndex what₂.LL (what₂.MtL (what₂.muTw w) j))
      what₂.LL (what₂.MtL (what₂.muTw w) j)),
    LinearIndependent (FractionRing (Oc j w)) (fun a => iV j w (b a)) ∧
      Submodule.span (FractionRing (Oc j w)) (Set.range fun a => iV j w (b a)) = ⊤
  Qw : what₂.places.Pl → Finset (HeightOneSpectrum (𝓞 H.E))
  hL : ∀ j w, HeightOneSpectrum (𝓞 H.E) → ℕ → Module.End what₂.LL (what₂.MtL (what₂.muTw w) j)
  hK : ∀ j w, HeightOneSpectrum (𝓞 H.E) → ℕ → Module.End (FractionRing (Oc j w)) (V j w)
  hK_def : ∀ j w v k x, hK j w v k (iV j w x) = iV j w (hL j w v k x)
  split : ∀ j w v k, GenAt0 H (what₂.places.resChar w) (Qw w) v k → ⨆ μ, (hK j w v k).maxGenEigenspace μ = ⊤
attribute [instance] LocBase0.ringOc LocBase0.domOc LocBase0.dvrOc LocBase0.topOc LocBase0.trOc LocBase0.acgV LocBase0.modV
  LocBase0.modVO LocBase0.towV
abbrev OmC : Type := AlgebraicClosure H.E
def PlOverEx : Prop := ∀ v : HeightOneSpectrum (𝓞 H.E), ∃ A : ValuationSubring (OmC H), IsPlaceOver A v
def plOmC (h : PlOverEx H) : Formalism.GaloisCohomology.Places H.E (OmC H) := ⟨fun v => (h v).choose, fun v => (h v).choose_spec⟩
def ldatC (h : PlOverEx H) (p : ℕ) [Fact p.Prime] : Formalism.GaloisCohomology.LData H.E (OmC H) p where
  S := (Formalism.GaloisCohomology.above_finite (F := H.E) p).toFinset
  hS := by simp
  A v := (plOmC H h).1 v.1
  hA v := (plOmC H h).2 v.1
  chi := (Formalism.GaloisCohomology.chi_exists (F := H.E) (Ω := OmC H) p _ (fun v hv => by
    simpa [Formalism.GaloisCohomology.Above] using hv)).choose
  hchi := (Formalism.GaloisCohomology.chi_exists (F := H.E) (Ω := OmC H) p _ (fun v hv => by
    simpa [Formalism.GaloisCohomology.Above] using hv)).choose_spec
def TameEx (h : PlOverEx H) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 H.E), ∃ γ : G H.E (OmC H), TameGenAt ((plOmC H h).1 v) γ
def gamW (h : PlOverEx H) (v : HeightOneSpectrum (𝓞 H.E)) : G H.E (OmC H) := by
  classical
  exact if hv : ∃ γ : G H.E (OmC H), TameGenAt ((plOmC H h).1 v) γ then hv.choose else 1
def PlGC (k : Fin 2) : Type :=
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield H.E)) // ((H.g k : ℕ) : 𝓞 (maximalRealSubfield H.E)) ∈ v.asIdeal}
def PlGFin : Prop := ∀ k, Finite (PlGC H k)
variable {H what₂} (B : LocBase0 H what₂)
abbrev heckeAlg0 (j : ℕ) (w : what₂.places.Pl) :
    Subalgebra (B.Oc j w) (Module.End (FractionRing (B.Oc j w)) (B.V j w)) :=
  Algebra.adjoin (B.Oc j w) {f | ∃ v k, GenAt0 H (what₂.places.resChar w) (B.Qw w) v k ∧ f = B.hK j w v k}
def LocT : Type :=
  Σ jw : ℕ × what₂.places.Pl, {I : Ideal (heckeAlg0 B jw.1 jw.2) //
    I.IsMaximal ∧ 1 ≤ jw.1 ∧ jw.1 ≤ R.m ∧ what₂.muAt jw.2 ≠ what₂.mu0}
abbrev jOf (i : LocT B) : ℕ := i.1.1
abbrev wOf (i : LocT B) : what₂.places.Pl := i.1.2
abbrev lOf (i : LocT B) : ℕ := what₂.places.resChar (wOf B i)
abbrev OOf (i : LocT B) : Type := B.Oc (jOf B i) (wOf B i)
abbrev hAlg (i : LocT B) := heckeAlg0 B (jOf B i) (wOf B i)
def LocsFin : Prop := ∀ j w, Set.Finite {i : LocT B | jOf B i = j ∧ wOf B i = w}
def locsC (hF : LocsFin B) (j : ℕ) (w : what₂.places.Pl) : Finset (LocT B) := (hF j w).toFinset
def XOf (i : LocT B) : Type :=
  {ψ : hAlg B i →ₐ[OOf B i] OOf B i // NCov.cls ψ = i.2.1 ∧ NCov.W (hAlg B i) (NCov.pt ψ) ≠ ⊥}
def hTfun (i : LocT B) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) : XOf B i → OOf B i := by
  classical
  exact if h : GenAt0 H (lOf B i) (B.Qw (wOf B i)) v k then
    fun x => x.1 ⟨B.hK (jOf B i) (wOf B i) v k, Algebra.subset_adjoin ⟨v, k, h, rfl⟩⟩ else 0
def TOf (i : LocT B) : Subalgebra (OOf B i) (XOf B i → OOf B i) :=
  Algebra.adjoin (OOf B i) {f | ∃ v k, GenAt0 H (lOf B i) (B.Qw (wOf B i)) v k ∧ f = hTfun B i v k}
def hTOf (i : LocT B) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) : TOf B i := by
  classical
  exact if h : GenAt0 H (lOf B i) (B.Qw (wOf B i)) v k then
    ⟨hTfun B i v k, Algebra.subset_adjoin ⟨v, k, h, rfl⟩⟩ else 0
def partOf (i : LocT B) : Submodule (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i)) := NCov.part (hAlg B i) i.2.1
def offOf (i : LocT B) : Submodule (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i)) := NCov.off (hAlg B i) i.2.1
def PartCompl : Prop := ∀ i : LocT B, IsCompl (partOf B i) (offOf B i)
def projOf (hC : PartCompl B) (i : LocT B) : B.V (jOf B i) (wOf B i) →ₗ[FractionRing (OOf B i)] partOf B i :=
  Submodule.linearProjOfIsCompl _ _ (hC i)
def latL (i : LocT B) : Set (what₂.MtL (what₂.muTw (wOf B i)) (jOf B i)) :=
  {x | what₂.jMt (what₂.muTw (wOf B i)) (jOf B i) x ∈ (what₂.MtLat (what₂.muTw (wOf B i)) (jOf B i)).gen}
def MtSub (hC : PartCompl B) (i : LocT B) : Submodule (OOf B i) (partOf B i) :=
  Submodule.span (OOf B i) ((fun x => projOf B hC i (B.iV (jOf B i) (wOf B i) x)) '' latL B i)
def MtLoc (hC : PartCompl B) : Prop :=
  ∀ i : LocT B, IsLocalizedModule (nonZeroDivisors (OOf B i)) (MtSub B hC i).subtype
def mtEquiv (hC : PartCompl B) (hL : MtLoc B hC) (i : LocT B) :
    TensorProduct (OOf B i) (FractionRing (OOf B i)) (MtSub B hC i) ≃ₗ[FractionRing (OOf B i)] partOf B i :=
  haveI := hL i
  (IsLocalizedModule.isBaseChange (nonZeroDivisors (OOf B i)) (FractionRing (OOf B i)) (MtSub B hC i).subtype).equiv
def prMtC (hC : PartCompl B) (hL : MtLoc B hC) (i : LocT B) :
    what₂.MtL (what₂.muTw (wOf B i)) (jOf B i) →ₛₗ[B.ec (jOf B i) (wOf B i)]
      TensorProduct (OOf B i) (FractionRing (OOf B i)) (MtSub B hC i) :=
  ((mtEquiv B hC hL i).symm.toLinearMap.comp (projOf B hC i)).comp (B.iV (jOf B i) (wOf B i))
end Gen
end Formalism.L2.Fam.NPC


