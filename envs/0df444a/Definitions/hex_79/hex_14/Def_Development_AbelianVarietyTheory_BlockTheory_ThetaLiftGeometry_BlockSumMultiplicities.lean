-- Prove2me | Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:18:40.089919+00:00
-- url     : https://prove2.me/theorems/7914f0d1-34ec-497e-a4fa-94dd852f7951
-- title:
--   Block Sum Multiplicities
-- statement:
--   Definitions and structural lemmas for Block Sum Multiplicities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/BlockSumMultiplicities.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW
variable (D : D7)
abbrev Fam (i : D.nd.Loc) (k : ℕ) : Type := D.nd.X i → (GE D.nd →* GL (Fin k) (D.nd.O i))
def BlockSum (i : D.nd.Loc) (r : Fam D i D.R.nV) (ρ : Fam D i D.R.r) (π : D.nd.X i) : Prop :=
  ∃ e : (Fin D.R.nV → KK D.nd i) ≃ₗ[KK D.nd i] ((Fin D.R.r → KK D.nd i) × (Fin D.R.t → KK D.nd i)),
    ∀ (g : GE D.nd) (u : Fin D.R.nV → KK D.nd i),
      e ((mapM (toK D.nd i) (rO D.nd i r π) g).mulVec u) =
        ((mapM (toK D.nd i) (rhoO D.nd i ρ π) g).mulVec (e u).1,
          fun c : Fin D.R.t =>
            toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) g : (D.nd.O i)ˣ) : D.nd.O i) * (e u).2 c)
def UnramIn (p : ℕ) : Prop :=
  ∀ v ∈ placesOver D.host.E p, Algebra.IsUnramifiedAt ℤ v.asIdeal
def OffTypes (p : ℕ) : Prop := ∀ k : Fin 2, p ≠ D.host.g k
def SizesLarge {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ (g : D.R.GG) (j : Fin D.R.m) (s : Bool), (etaHat L : ℤ) < szT (hcAt D g) j s
section Place
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
abbrev Emb : Type := Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw
abbrev locRep {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    Representation (Br.LL D.nbr i w hw) (Br.G D.nbr i w hw) (Fin k → Br.LL D.nbr i w hw) :=
  matRep (Br.loc D.nbr i w hw M)
def CrysAt {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) : Prop :=
  IsCrys (Br.PD D.loc D.nbr i w hw) (locRep D i w hw M)
def mult {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (τ : Emb D i w hw) (a : ℤ) : ℤ :=
  multV (Br.PD D.loc D.nbr i w hw) (locRep D i w hw M) τ a
def FinDR {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (τ : Emb D i w hw) : Prop :=
  FiniteDimensional (Br.LL D.nbr i w hw) ↥(DdRE (Br.PD D.loc D.nbr i w hw) (locRep D i w hw M) τ)
def smallCount {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (τ : Emb D i w hw) (h : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), mult D i w hw M τ a
def Over (τ : Emb D i w hw) (g : D.R.GG) : Prop :=
  ∀ x : D.host.E, ∃ y : D.what₂.LL,
    Br.toLLK (D.nbr i w hw) (D.nd.embK i y) = τ (Br.cEw D.nbr i w hw x) ∧
      D.what₂.embLL y = D.host.emb g x
end Place
def jIdx (i : D.nd.Loc) : Fin D.R.m :=
  ⟨D.nd.j i - 1, by have := D.nd.j_range i; omega⟩
def HidaSetting (i : D.nd.Loc) (r : Fam D i D.R.nV) (ρ : Fam D i D.R.r) (π : D.nd.X i) : Prop :=
  GoodR D.nd i r ∧ π ∈ D.nd.Z i ∧ BlockSum D i r ρ π ∧ UnramIn D (D.nd.l i) ∧ OffTypes D (D.nd.l i)
variable {D}
def SecondTwistCrystallineSmall (L : SizeData₂ D) : Prop :=
  SizesLarge L →
  ∀ (i : D.nd.Loc) (r : Fam D i D.R.nV) (ρ : Fam D i D.R.r) (π : D.nd.X i), HidaSetting D i r ρ π →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    CrysAt D i w hw (T2O D.nd i ρ π) ∧
    ∀ τ : Emb D i w hw, FinDR D i w hw (T2O D.nd i ρ π) τ ∧
      smallCount D i w hw (T2O D.nd i ρ π) τ (etaHat L) = D.R.m
def SecondTwistCrystallineAtMost (L : SizeData₂ D) : Prop :=
  SizesLarge L →
  ∀ (i : D.nd.Loc) (r : Fam D i D.R.nV) (ρ : Fam D i D.R.r) (π : D.nd.X i), HidaSetting D i r ρ π →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    CrysAt D i w hw (T2O D.nd i ρ π) ∧
    ∀ τ : Emb D i w hw, FinDR D i w hw (T2O D.nd i ρ π) τ ∧
      smallCount D i w hw (T2O D.nd i ρ π) τ (etaHat L) ≤ D.R.m
variable (D)
def SecondTwistJumps (ε : ℤˣ) : Prop :=
  ∀ (i : D.nd.Loc) (r : Fam D i D.R.nV) (ρ : Fam D i D.R.r) (π : D.nd.X i), HidaSetting D i r ρ π →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (τ : Emb D i w hw) (g : D.R.GG), Over D i w hw τ g →
    ∀ a : ℤ, mult D i w hw (T2O D.nd i ρ π) τ a =
      ((jT2 (hcAt D g) (jIdx D i) (pos ε g)).count a : ℤ)
def PointsCrys : Prop :=
  ∀ (i : D.nd.Loc) (r : Fam D i D.R.nV), GoodR D.nd i r → OffTypes D (D.nd.l i) →
  ∀ (x : D.nd.X i) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    CrysAt D i w hw (rO D.nd i r x)
def PointsJumps (ε : ℤˣ) : Prop :=
  ∀ (i : D.nd.Loc) (r : Fam D i D.R.nV), GoodR D.nd i r →
  ∀ (x : D.nd.X i) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (τ : Emb D i w hw) (g : D.R.GG), Over D i w hw τ g →
    ∀ a : ℤ, mult D i w hw (rTwO D.nd i r x) τ a =
      ((jR (hcAt D g) (jIdx D i) (pos ε g)).count a : ℤ)
def FromInputs : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (ε : ℤˣ), PointsCrys D → PointsJumps D ε → SecondTwistJumps D ε ∧ SecondTwistCrystallineSmall L
example {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool) : (jT2 P j s).card = R.k - 1 + R.m := by
  cases s <;> simp [jT2, GlobalTheory.HTW.jW, cloud, lows]
end GlobalTheory.IndefiniteRowSideFullHecke.BlockSumMultiplicities


