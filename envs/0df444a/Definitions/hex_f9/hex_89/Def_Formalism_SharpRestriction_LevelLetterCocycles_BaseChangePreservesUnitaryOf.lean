-- Prove2me | Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:07:29.409656+00:00
-- url     : https://prove2.me/theorems/f98937ac-0e84-563b-91d8-372191994111
-- title:
--   Base Change Preserves Unitary Of
-- statement:
--   Definitions and structural lemmas for Base Change Preserves Unitary Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9a.hex_9a.Thm_Formalism_MainNotions_LiftingTheory_gammaA_comm
import Theorems.hex_38.hex_2a.Thm_Formalism_MainNotions_LiftingTheory_liftb_Q_bij
import Theorems.hex_bc.hex_83.Thm_Formalism_MainNotions_LiftingTheory_liftb_X_inj
import Theorems.hex_5f.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_liftb_unit_bij
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftKerD
variable {l : ℕ} [Fact l.Prime]
end LiftKerD
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftBCoh
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end LiftBCoh
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftBLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
@[reducible] def liftb_modZ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Module ℤ_[ℓ] (W.DD T) :=
  Module.compHom _ (algebraMap ℤ_[ℓ] O)
attribute [local instance] liftb_modZ
theorem liftb_towZO (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    IsScalarTower ℤ_[ℓ] O (W.DD T) :=
  ⟨fun z c x => by
    change (z • c) • x = (algebraMap ℤ_[ℓ] O z) • (c • x)
    rw [Algebra.smul_def, mul_smul]⟩
theorem liftb_towZA (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    IsScalarTower ℤ_[ℓ] (LetA O n) (W.DD T) :=
  ⟨fun z a x => by
    change (z • a) • x = (algebraMap ℤ_[ℓ] O z) • (a • x)
    rw [← algebraMap_smul O z a, smul_assoc]⟩
attribute [local instance] liftb_towZO liftb_towZA
def liftb_base (W : LocWach PD LL O v n) : Formalism.CoboundaryTransfers.Base ℤ_[ℓ] (LetA O n) where
  p := PD.p
  hp := PD.hp
  φ := W.φA.restrictScalars ℤ_[ℓ]
  γ := (W.γA W.gam).restrictScalars ℤ_[ℓ]
  X := W.X
  Q := W.Q
  comm := fun a => W.φA_γA W.gam a
  φX := ⟨W.Q, W.φA_X⟩
theorem liftb_φ_smul (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by
  have := W.φD_smul T (algebraMap (LetA O n) W.EE a) x
  rw [algebraMap_smul, W.φE_ext, algebraMap_smul] at this
  exact this
theorem liftb_γ_smul (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) :
    W.γ T (a • x) = W.γA W.gam a • W.γ T x := by
  have := W.γD_smul T W.gam (algebraMap (LetA O n) W.EE a) x
  rw [algebraMap_smul, W.γE_ext, algebraMap_smul] at this
  exact this
structure liftb_Good (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (M : ℕ) : Prop where
  φN : ∀ x ∈ W.N T, W.Q ^ M • W.φD T x ∈ W.N T
  γN : ∀ x ∈ W.N T, ∃ x' ∈ W.N T, W.γ T x - x = W.X • x'
  γQN : ∀ y : W.DD T, W.Q ^ M • y ∈ W.N T →
    ∃ y' : W.DD T, W.Q ^ M • y' ∈ W.N T ∧ W.γ T y - y = W.X • y'

  crys : IsCrys PD T.ρ
def liftb_wach (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (M : ℕ) (g : liftb_Good W T M) :
    Formalism.CoboundaryTransfers.WachMod (liftb_base (ℓ := ℓ) W) M (W.DD T) where
  N := W.N T
  φ := (W.φD T).restrictScalars ℤ_[ℓ]
  γ := (W.γ T).restrictScalars ℤ_[ℓ]
  φ_smul := liftb_φ_smul W T
  γ_smul := liftb_γ_smul W T
  comm := fun x => W.φγ_comm T W.gam x
  X_inj := liftb_X_inj W T
  Q_bij := liftb_Q_bij W T
  φ_N := g.φN
  γ_N := g.γN
  γ_QN := g.γQN
def liftb_hom (W : LocWach PD LL O v n) {T T' : LocLat G Qp LL O} (F : LatHom T.L T'.L) (M : ℕ)
    (g : liftb_Good W T M) (g' : liftb_Good W T' M) :
    Formalism.CoboundaryTransfers.Hom (liftb_wach (ℓ := ℓ) W T M g) (liftb_wach (ℓ := ℓ) W T' M g') where
  f := (W.map F).restrictScalars (LetA O n)
  φ_comm := W.map_φ F
  γ_comm := fun x => W.map_γ F W.gam x
  N_le := W.map_N F g.crys g'.crys
def liftb_DDExact (W : LocWach PD LL O v n) {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L)
    (π : LatHom T₁.L T₂.L) : Prop :=
  Function.Injective (W.map ι) ∧ ∀ x, W.map π x = 0 ↔ ∃ x₀, W.map ι x₀ = x
def liftb_ses (W : LocWach PD LL O v n) {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L)
    (π : LatHom T₁.L T₂.L) (M : ℕ) (g₀ : liftb_Good W T₀ M) (g₁ : liftb_Good W T₁ M)
    (g₂ : liftb_Good W T₂ M) (hE : liftb_DDExact W ι π)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) :
    Formalism.CoboundaryTransfers.SES (liftb_wach (ℓ := ℓ) W T₀ M g₀) (liftb_wach (ℓ := ℓ) W T₁ M g₁)
      (liftb_wach (ℓ := ℓ) W T₂ M g₂) where
  ι := liftb_hom W ι M g₀ g₁
  π := liftb_hom W π M g₁ g₂
  ι_inj := hE.1
  exact := hE.2
  sat := hsat
theorem liftb_Nl_le (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) :
    W.Nl T i ≤ W.N T := by
  rintro _ ⟨x, hx, rfl⟩
  exact (W.N T).smul_mem _ hx
def liftb_Complete (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Prop :=
  ∃ I : Ideal (LetA O n), W.Q ∈ I ∧ (∀ a ∈ I, W.φA a ∈ I) ∧ IsAdicComplete I ↥(W.N T)
def liftb_RegXQ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Prop :=
  ∀ x ∈ W.N T, (∃ m ∈ W.N T, W.Q • x = W.X • m) → ∃ m ∈ W.N T, x = W.X • m
def liftb_HKer (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L), Sur W F →
    ∃ (T₀ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L), IsSESLat (Qp := Qp) ι F ∧ IsCrys PD T₀.ρ
def liftb_HExact (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
    IsSESLat (Qp := Qp) ι π → liftb_DDExact W ι π
def liftb_HStr (W : LocWach PD LL O v n) : Prop :=
  ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → liftb_Complete W T ∧ liftb_RegXQ W T
def liftb_HExt (W : LocWach PD LL O v n) : Prop :=
  ∀ (T : LocLat G Qp LL O) (c : G → T.V), IsCrys PD T.ρ → c ∈ latticeFiniteCocycles PD T.L →
    ∃ (Tp : LocLat G Qp LL O) (ι : LatHom T.L Tp.L) (π : LatHom Tp.L W.one.L),
      IsCrys PD Tp.ρ ∧ IsExtOf W ι π c
def liftb_HOne (W : LocWach PD LL O v n) : Prop :=
  IsCrys PD W.one.ρ ∧ (∀ (τ : K →ₐ[Qp] LL) (a : ℤ), IsJumpV PD W.one.ρ τ a → a = 0) ∧
    ∃ e ∈ W.N W.one, W.N W.one = Submodule.span (LetA O n) {e} ∧ W.φD W.one e = e ∧
      ∀ g, W.γD W.one g e = e
def liftb_HOne0 (W : LocWach PD LL O v n) : Prop :=
  IsCrys PD W.one.ρ ∧ ∀ (τ : K →ₐ[Qp] LL) (a : ℤ), IsJumpV PD W.one.ρ τ a → a = 0
end LiftBLocal
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftAAvg
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
def lifta_avg (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (d : O) : W.DD T →ₗ[O] W.DD T :=
  d • ∑ δ ∈ W.DelF, W.γD T δ
end LiftAAvg
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftADss
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def lifta_δ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : W.EE) : W.DD T →ₗ[O] W.DD T :=
  ((LinearMap.lsmul W.EE (W.DD T) c).restrictScalars O).comp (W.γ T - LinearMap.id)
end LiftADss
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftACore
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
end LiftACore
section LiftALocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
structure lifta_Ring (W : LocWach PD LL O v n) : Prop where
  πΔ : W.π₀ ∈ W.AΔ
  πU : IsUnit (algebraMap (LetA O n) W.EE W.π₀)
  qU : IsUnit (algebraMap (LetA O n) W.EE (qp W))
  ππ : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1)
  qq : ∃ w : (LetA O n)ˣ, W.q = (w : LetA O n) * qp W
  φπ : ∃ t ∈ W.AΔ, W.φA W.π₀ = W.π₀ * qp W ^ (PD.p - 1) * t
  γπ : ∃ t ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * (algebraMap O (LetA O n) (u₁ W) + W.π₀ * t)
  γq : ∃ t ∈ W.AΔ, W.γA W.gam (qp W) = (1 + W.π₀ * t) * qp W
theorem lifta_qΔ (W : LocWach PD LL O v n) (hπ : W.π₀ ∈ W.AΔ) : qp W ∈ W.AΔ :=
  W.AΔ.add_mem hπ (natCast_mem W.AΔ PD.p)
theorem lifta_φΔ (W : LocWach PD LL O v n) (a : LetA O n) (ha : a ∈ W.AΔ) : W.φA a ∈ W.AΔ :=
  fun δ hδ => by rw [← W.φA_γA, ha δ hδ]
theorem lifta_γΔ (W : LocWach PD LL O v n) (g : W.Gam) (a : LetA O n) (ha : a ∈ W.AΔ) :
    W.γA g a ∈ W.AΔ :=
  fun δ hδ => by rw [gammaA_comm, ha δ hδ]
theorem lifta_towZ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    IsScalarTower ℤ_[ℓ] ↥W.AΔ (W.DD T) :=
  ⟨fun z a x => smul_assoc z (a : LetA O n) x⟩
attribute [local instance] lifta_towZ
def lifta_φ₀ (W : LocWach PD LL O v n) : ↥W.AΔ →ₐ[O] ↥W.AΔ :=
  (W.φA.comp W.AΔ.val).codRestrict W.AΔ (fun a => lifta_φΔ W a a.2)
def lifta_γ₀ (W : LocWach PD LL O v n) : ↥W.AΔ →ₐ[O] ↥W.AΔ :=
  ((W.γA W.gam).comp W.AΔ.val).codRestrict W.AΔ (fun a => lifta_γΔ W W.gam a a.2)
def lifta_base (W : LocWach PD LL O v n) (R : lifta_Ring W) : Formalism.CoboundaryTransfers.Base ℤ_[ℓ] ↥W.AΔ where
  p := PD.p
  hp := PD.hp
  φ := (lifta_φ₀ W).restrictScalars ℤ_[ℓ]
  γ := (lifta_γ₀ W).restrictScalars ℤ_[ℓ]
  X := ⟨W.π₀, R.πΔ⟩
  Q := ⟨qp W, lifta_qΔ W R.πΔ⟩
  comm := fun a => Subtype.ext (W.φA_γA W.gam a)
  φX := by
    obtain ⟨t, ht, h⟩ := R.φπ
    exact ⟨⟨qp W ^ (PD.p - 1) * t, W.AΔ.mul_mem (W.AΔ.pow_mem (lifta_qΔ W R.πΔ) _) ht⟩,
      Subtype.ext (h.trans (mul_assoc _ _ _))⟩
def lifta_N (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Submodule ↥W.AΔ (W.DD T) where
  carrier := {x | x ∈ W.NΔ T}
  add_mem' := fun ha hb => (W.NΔ T).add_mem ha hb
  zero_mem' := (W.NΔ T).zero_mem
  smul_mem' := fun a x hx => invariant_smul_mem_invariants' W T a a.2 x hx
structure lifta_Good (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (M : ℕ) : Prop where
  φN : ∀ x ∈ W.NΔ T, qp W ^ M • W.φD T x ∈ W.NΔ T
  γN : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γ T x - x = W.π₀ • x'
  γQN : ∀ y : W.DD T, qp W ^ M • y ∈ W.NΔ T →
    ∃ y' : W.DD T, qp W ^ M • y' ∈ W.NΔ T ∧ W.γ T y - y = W.π₀ • y'

  crys : IsCrys PD T.ρ
def lifta_wach (W : LocWach PD LL O v n) (R : lifta_Ring W) (T : LocLat G Qp LL O) (M : ℕ)
    (g : lifta_Good W T M) : Formalism.CoboundaryTransfers.WachMod (lifta_base (ℓ := ℓ) W R) M (W.DD T) where
  N := lifta_N W T
  φ := (W.φD T).restrictScalars ℤ_[ℓ]
  γ := (W.γ T).restrictScalars ℤ_[ℓ]
  φ_smul := fun a x => liftb_φ_smul W T (a : LetA O n) x
  γ_smul := fun a x => liftb_γ_smul W T (a : LetA O n) x
  comm := fun x => W.φγ_comm T W.gam x
  X_inj := fun x hx => (liftb_unit_bij W T W.π₀ R.πU).1 (by
    change W.π₀ • x = W.π₀ • (0 : W.DD T)
    rw [smul_zero]; exact hx)
  Q_bij := liftb_unit_bij W T (qp W) R.qU
  φ_N := g.φN
  γ_N := g.γN
  γ_QN := g.γQN
def lifta_hom (W : LocWach PD LL O v n) (R : lifta_Ring W) {T T' : LocLat G Qp LL O}
    (F : LatHom T.L T'.L) (M : ℕ) (g : lifta_Good W T M) (g' : lifta_Good W T' M) :
    Formalism.CoboundaryTransfers.Hom (lifta_wach (ℓ := ℓ) W R T M g) (lifta_wach (ℓ := ℓ) W R T' M g') where
  f := ((W.map F).restrictScalars (LetA O n)).restrictScalars ↥W.AΔ
  φ_comm := W.map_φ F
  γ_comm := fun x => W.map_γ F W.gam x
  N_le := fun x hx => ⟨W.map_N F g.crys g'.crys x hx.1, fun δ hδ => by
    change W.γD T' δ (W.map F x) = W.map F x
    rw [← W.map_γ, hx.2 δ hδ]⟩
def lifta_ses (W : LocWach PD LL O v n) (R : lifta_Ring W) {T₀ T₁ T₂ : LocLat G Qp LL O}
    (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (M : ℕ) (g₀ : lifta_Good W T₀ M)
    (g₁ : lifta_Good W T₁ M) (g₂ : lifta_Good W T₂ M) (hE : liftb_DDExact W ι π)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) :
    Formalism.CoboundaryTransfers.SES (lifta_wach (ℓ := ℓ) W R T₀ M g₀) (lifta_wach (ℓ := ℓ) W R T₁ M g₁)
      (lifta_wach (ℓ := ℓ) W R T₂ M g₂) where
  ι := lifta_hom W R ι M g₀ g₁
  π := lifta_hom W R π M g₁ g₂
  ι_inj := hE.1
  exact := hE.2
  sat := fun x hx => ⟨hsat x hx.1, fun δ hδ => hE.1 (by rw [W.map_γ]; exact hx.2 δ hδ)⟩
def lifta_Complete (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Prop :=
  ∃ I : Ideal ↥W.AΔ, (∀ h : qp W ∈ W.AΔ, (⟨qp W, h⟩ : ↥W.AΔ) ∈ I) ∧ (∀ a ∈ I, lifta_φ₀ W a ∈ I) ∧
    IsAdicComplete I ↥(lifta_N W T)
def lifta_Inv (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Submodule O (W.DD T) where
  carrier := {x | ∀ δ ∈ W.DelF, W.γD T δ x = x}
  add_mem' := fun ha hb δ hδ => by rw [map_add, ha δ hδ, hb δ hδ]
  zero_mem' := fun δ _ => map_zero _
  smul_mem' := fun c x hx δ hδ => by rw [map_smul, hx δ hδ]
def lifta_HStr (W : LocWach PD LL O v n) : Prop :=
  CaseA W → ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → lifta_Complete W T
end LiftALocal
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftOne
open Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
def lone_coord {ι : Type} (b : Basis ι Qp V) (i : ι) (C : Type) [AddCommGroup C] [Module Qp C] :
    V ⊗[Qp] C →ₗ[Qp] C :=
  (TensorProduct.lid Qp C).toLinearMap ∘ₗ LinearMap.rTensor C (b.coord i)
variable (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x)
def lone_map : V ⊗[Qp] K₀ →ₗ[LL] V ⊗[Qp] B :=
  AlgebraTensorModule.lTensor LL V ((Algebra.linearMap K₀ B).restrictScalars Qp)
end LiftOne
section LiftOneW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end LiftOneW
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section LiftInj
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
abbrev linj_res {T T' : LocLat G Qp LL O} (f : LatHom T.L T'.L) : ↥T.L.T →ₗ[O] ↥T'.L.T :=
  (f.f.restrictScalars O).restrict f.T_le
def linj_HMid (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
    IsSESLat (Qp := Qp) ι π → ∀ x : W.DD T₁, W.map π x = 0 → ∃ x₀, W.map ι x₀ = x
end LiftInj
section LiftInjD
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
    {LL : FinExt l} {h : Good K s LL}
end LiftInjD
def linjMidOpen (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    linj_HMid ((HW l).W K s LL h)
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section LiftExt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def lext_act {T U : LocLat G Qp LL O} (lam : U.V →ₗ[LL] LL) (c : G → T.V) (g : G) :
    T.V × U.V →ₗ[LL] T.V × U.V :=
  (((T.ρ g).comp (LinearMap.fst LL T.V U.V)) +
    ((lam.smulRight (c g)).comp (LinearMap.snd LL T.V U.V))).prod (LinearMap.snd LL T.V U.V)
theorem lext_act_apply {T U : LocLat G Qp LL O} (lam : U.V →ₗ[LL] LL) (c : G → T.V) (g : G)
    (z : T.V × U.V) : lext_act lam c g z = (T.ρ g z.1 + lam z.2 • c g, z.2) := rfl
def lext_rep {T U : LocLat G Qp LL O} (lam : U.V →ₗ[LL] LL) (c : G → T.V)
    (hc : ∀ g h, c (g * h) = c g + T.ρ g (c h)) : Representation LL G (T.V × U.V) where
  toFun := lext_act lam c
  map_one' := by
    have h1 : c 1 = 0 := by
      have := hc 1 1
      rw [mul_one, map_one] at this
      simpa using this
    ext z <;> simp [lext_act_apply, h1]
  map_mul' := fun g h => by
    apply LinearMap.ext
    intro z
    rw [Module.End.mul_apply, lext_act_apply, lext_act_apply, lext_act_apply, hc, map_mul]
    ext
    · simp only [Module.End.mul_apply, map_add, map_smul, smul_add]
      abel
    · rfl
def lext_prodEquiv {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module O M] [Module O M']
    (p : Submodule O M) (q : Submodule O M') : ↥(p.prod q) ≃ₗ[O] ↥p × ↥q where
  toFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  invFun w := ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
@[reducible] def lext_Tp [IsTopologicalRing LL] (T U : LocLat G Qp LL O) (lam : U.V →ₗ[LL] LL)
    (c : G → T.V) (hc : c ∈ latticeCocycles T.L) (hlam : ∀ y ∈ U.L.T, ∃ o : O, lam y = algebraMap O LL o) :
    LocLat G Qp LL O where
  V := T.V × U.V
  ρ := lext_rep lam c hc.1.2
  cont := fun z => ((T.cont z.1).add (hc.1.1.const_smul (lam z.2))).prodMk continuous_const
  L :=
    { T := T.L.T.prod U.L.T
      stable := fun g z hz => by
        refine ⟨T.L.T.add_mem (T.L.stable g _ hz.1) ?_, hz.2⟩
        obtain ⟨o, ho⟩ := hlam z.2 hz.2
        change lam z.2 • c g ∈ T.L.T
        rw [ho, algebraMap_smul]
        exact T.L.T.smul_mem o (hc.2 g (Set.mem_univ g))
      fg := T.L.fg.prod U.L.fg
      free := by
        have := T.L.free
        have := U.L.free
        exact Module.Free.of_equiv (lext_prodEquiv T.L.T U.L.T).symm
      span := by
        rw [eq_top_iff]
        rintro ⟨x, y⟩ -
        have hx : x ∈ Submodule.span LL (T.L.T : Set T.V) := by rw [T.L.span]; trivial
        have hy : y ∈ Submodule.span LL (U.L.T : Set U.V) := by rw [U.L.span]; trivial
        have h1 : (Submodule.span LL (T.L.T : Set T.V)).map (LinearMap.inl LL T.V U.V) ≤
            Submodule.span LL ((T.L.T.prod U.L.T : Submodule O (T.V × U.V)) : Set (T.V × U.V)) := by
          rw [Submodule.map_span]
          apply Submodule.span_mono
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨ht, U.L.T.zero_mem⟩
        have h2 : (Submodule.span LL (U.L.T : Set U.V)).map (LinearMap.inr LL T.V U.V) ≤
            Submodule.span LL ((T.L.T.prod U.L.T : Submodule O (T.V × U.V)) : Set (T.V × U.V)) := by
          rw [Submodule.map_span]
          apply Submodule.span_mono
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨T.L.T.zero_mem, ht⟩
        have : ((x, y) : T.V × U.V) = LinearMap.inl LL T.V U.V x + LinearMap.inr LL T.V U.V y := by
          simp
        rw [this]
        exact Submodule.add_mem _ (h1 ⟨x, hx, rfl⟩) (h2 ⟨y, hy, rfl⟩) }
def lext_ι [IsTopologicalRing LL] (T U : LocLat G Qp LL O) (lam : U.V →ₗ[LL] LL)
    (c : G → T.V) (hc : c ∈ latticeCocycles T.L) (hlam : ∀ y ∈ U.L.T, ∃ o : O, lam y = algebraMap O LL o) :
    LatHom T.L (lext_Tp T U lam c hc hlam).L where
  f := LinearMap.inl LL T.V U.V
  equiv := fun g x => by
    change (T.ρ g x, (0 : U.V)) = (T.ρ g x + lam 0 • c g, (0 : U.V))
    simp
  cont := continuous_id.prodMk continuous_const
  T_le := fun x hx => ⟨hx, U.L.T.zero_mem⟩
def lext_π [IsTopologicalRing LL] (T U : LocLat G Qp LL O) (lam : U.V →ₗ[LL] LL)
    (c : G → T.V) (hc : c ∈ latticeCocycles T.L) (hlam : ∀ y ∈ U.L.T, ∃ o : O, lam y = algebraMap O LL o)
    (htriv : ∀ g x, U.ρ g x = x) : LatHom (lext_Tp T U lam c hc hlam).L U.L where
  f := LinearMap.snd LL T.V U.V
  equiv := fun g z => (htriv g z.2).symm
  cont := continuous_snd
  T_le := fun _ hz => hz.2
section Crys
variable {V U V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
def lext_mapB (f : V →ₗ[LL] V') : V ⊗[Qp] B →ₗ[LL] V' ⊗[Qp] B :=
  AlgebraTensorModule.map f (LinearMap.id : B →ₗ[Qp] B)
def lext_coord {ι : Type} (b : Module.Basis ι Qp U) (i : ι) : U ⊗[Qp] B →ₗ[Qp] B :=
  (TensorProduct.lid Qp B).toLinearMap ∘ₗ LinearMap.rTensor B (b.coord i)
end Crys
end LiftExt
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section LiftKer
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section KerCrys
variable {V₀ V₁ V₂ : Type} [AddCommGroup V₀] [Module LL V₀] [Module Qp V₀] [IsScalarTower Qp LL V₀]
    [AddCommGroup V₁] [Module LL V₁] [Module Qp V₁] [IsScalarTower Qp LL V₁]
    [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂]
end KerCrys
def lker_Den (LL O : Type) [Field LL] [CommRing O] [Algebra O LL] : Prop :=
  ∀ c : LL, ∃ a : O, algebraMap O LL a ≠ 0 ∧ ∃ o : O, algebraMap O LL a * c = algebraMap O LL o
theorem lker_surj {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hOnto : F.Onto) :
    Function.Surjective F.f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← T₂.L.span, Submodule.span_le]
  intro y hy
  obtain ⟨x, _, h⟩ := hOnto y hy
  exact ⟨x, h⟩
def lker_rep {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) :
    Representation LL G ↥(LinearMap.ker F.f) where
  toFun g := (T₁.ρ g).restrict (fun x hx => by
    rw [LinearMap.mem_ker, F.equiv, LinearMap.mem_ker.1 hx, map_zero])
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp
theorem lker_splitV {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hOnto : F.Onto) :
    ∃ (r : T₁.V →ₗ[LL] ↥(LinearMap.ker F.f)) (s : T₂.V →ₗ[LL] T₁.V),
      r ∘ₗ (LinearMap.ker F.f).subtype = LinearMap.id ∧
      (LinearMap.ker F.f).subtype ∘ₗ r + s ∘ₗ F.f = LinearMap.id ∧ F.f ∘ₗ s = LinearMap.id := by
  obtain ⟨s, hs⟩ := F.f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (lker_surj F hOnto))
  have hs' : ∀ y, F.f (s y) = y := fun y => LinearMap.congr_fun hs y
  refine ⟨(LinearMap.id - s ∘ₗ F.f).codRestrict (LinearMap.ker F.f) (fun x => by
    rw [LinearMap.mem_ker]
    simp [hs']), s, ?_, ?_, hs⟩
  · ext x
    simp [LinearMap.mem_ker.1 x.2]
  · ext x
    simp
def lker_lat {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) :
    Submodule O ↥(LinearMap.ker F.f) :=
  T₁.L.T.comap ((LinearMap.ker F.f).subtype.restrictScalars O)
theorem lker_lat_split {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hOnto : F.Onto) :
    ∃ (i : ↥(lker_lat F) →ₗ[O] ↥T₁.L.T) (p : ↥T₁.L.T →ₗ[O] ↥(lker_lat F)),
      p ∘ₗ i = LinearMap.id := by
  have : Module.Free O ↥T₂.L.T := T₂.L.free
  let φ : ↥T₁.L.T →ₗ[O] ↥T₂.L.T := (F.f.restrictScalars O).restrict F.T_le
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨x, hx, hxy⟩ := hOnto y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hφ
  have hσ' : ∀ y, F.f ((σ y : ↥T₁.L.T) : T₁.V) = (y : T₂.V) := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hσ y)
  have hk : ∀ x : ↥T₁.L.T, (x : T₁.V) - ((σ (φ x) : ↥T₁.L.T) : T₁.V) ∈ LinearMap.ker F.f := by
    intro x
    rw [LinearMap.mem_ker, map_sub, hσ']
    exact sub_self _
  let i : ↥(lker_lat F) →ₗ[O] ↥T₁.L.T :=
    { toFun := fun x => ⟨((x : ↥(LinearMap.ker F.f)) : T₁.V), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : ↥T₁.L.T →ₗ[O] ↥(lker_lat F) :=
    { toFun := fun x => ⟨⟨(x : T₁.V) - ((σ (φ x) : ↥T₁.L.T) : T₁.V), hk x⟩,
        T₁.L.T.sub_mem x.2 (σ (φ x)).2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        apply Subtype.ext
        change ((a + b : ↥T₁.L.T) : T₁.V) - ((σ (φ (a + b)) : ↥T₁.L.T) : T₁.V) =
          ((a : T₁.V) - ((σ (φ a) : ↥T₁.L.T) : T₁.V)) + ((b : T₁.V) - ((σ (φ b) : ↥T₁.L.T) : T₁.V))
        rw [map_add, map_add]
        push_cast
        abel
      map_smul' := fun c a => by
        apply Subtype.ext
        apply Subtype.ext
        change ((c • a : ↥T₁.L.T) : T₁.V) - ((σ (φ (c • a)) : ↥T₁.L.T) : T₁.V) =
          c • ((a : T₁.V) - ((σ (φ a) : ↥T₁.L.T) : T₁.V))
        rw [map_smul, map_smul, smul_sub]
        rfl }
  refine ⟨i, p, ?_⟩
  ext1 x
  apply Subtype.ext
  apply Subtype.ext
  change ((x : ↥(LinearMap.ker F.f)) : T₁.V) - ((σ (φ (i x)) : ↥T₁.L.T) : T₁.V) = _
  have h0 : φ (i x) = 0 := Subtype.ext (LinearMap.mem_ker.1 (x : ↥(LinearMap.ker F.f)).2)
  rw [h0, map_zero]
  simp
theorem lker_den (hden : lker_Den LL O) (T : LocLat G Qp LL O) (y : T.V) :
    ∃ a : O, algebraMap O LL a ≠ 0 ∧ a • y ∈ T.L.T := by
  have hy : y ∈ Submodule.span LL (T.L.T : Set T.V) := by rw [T.L.span]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, by simp, by simpa using hx⟩
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine T.L.T.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact T.L.T.smul_mem b hax
    · rw [mul_smul]; exact T.L.T.smul_mem a hby
  | smul c x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨a', ha', o, ho⟩ := hden c
    refine ⟨a' * a, by rw [map_mul]; exact mul_ne_zero ha' ha, ?_⟩
    have : (a' * a) • (c • x) = o • (a • x) := by
      rw [← algebraMap_smul LL (a' * a), ← algebraMap_smul LL o, ← algebraMap_smul LL a, smul_smul,
        smul_smul, map_mul, ← ho]
      congr 1
      ring
    rw [this]
    exact T.L.T.smul_mem o hax
def lker_T₀ [IsLocalRing O] {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (hOnto : F.Onto) (hden : lker_Den LL O) : LocLat G Qp LL O :=
  letI : TopologicalSpace ↥(LinearMap.ker F.f) := moduleTopology LL ↥(LinearMap.ker F.f)
  haveI : IsModuleTopology LL ↥(LinearMap.ker F.f) := ⟨rfl⟩
  haveI : ContinuousAdd ↥(LinearMap.ker F.f) := ModuleTopology.continuousAdd LL _
  haveI : ContinuousSMul LL ↥(LinearMap.ker F.f) := ModuleTopology.continuousSMul LL _
  { V := ↥(LinearMap.ker F.f)
    ρ := lker_rep F
    cont := fun x => by
      obtain ⟨r, s, hr, _, _⟩ := lker_splitV F hOnto
      have hc : Continuous r := IsModuleTopology.continuous_of_linearMap r
      have : (fun g => lker_rep F g x) = fun g => r (T₁.ρ g (x : T₁.V)) := by
        funext g
        exact (LinearMap.congr_fun hr (lker_rep F g x)).symm
      rw [this]
      exact hc.comp (T₁.cont (x : T₁.V))
    L :=
      { T := lker_lat F
        stable := fun g x hx => T₁.L.stable g _ hx
        fg := by
          obtain ⟨i, p, hpi⟩ := lker_lat_split F hOnto
          have : Module.Finite O ↥T₁.L.T := Module.Finite.iff_fg.2 T₁.L.fg
          have hp : Function.Surjective p := fun y => ⟨i y, LinearMap.congr_fun hpi y⟩
          exact Module.Finite.iff_fg.1 (Module.Finite.of_surjective p hp)
        free := by
          obtain ⟨i, p, hpi⟩ := lker_lat_split F hOnto
          have : Module.Finite O ↥T₁.L.T := Module.Finite.iff_fg.2 T₁.L.fg
          have : Module.Free O ↥T₁.L.T := T₁.L.free
          have hp : Function.Surjective p := fun y => ⟨i y, LinearMap.congr_fun hpi y⟩
          have : Module.Finite O ↥(lker_lat F) := Module.Finite.of_surjective p hp
          have : Module.Projective O ↥(lker_lat F) := Module.Projective.of_split i p hpi
          exact Module.free_of_flat_of_isLocalRing
        span := by
          rw [eq_top_iff]
          intro x _
          obtain ⟨a, ha, hax⟩ := lker_den hden T₁ (x : T₁.V)
          have hx : x = (algebraMap O LL a)⁻¹ • (a • x) := by
            rw [← algebraMap_smul LL a x, smul_smul, inv_mul_cancel₀ ha, one_smul]
          rw [hx]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hax) } }
def lker_ι [IsLocalRing O] {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hOnto : F.Onto)
    (hden : lker_Den LL O) : LatHom (lker_T₀ F hOnto hden).L T₁.L where
  f := (LinearMap.ker F.f).subtype
  equiv := fun _ _ => rfl
  cont := by
    have : ContinuousSMul LL T₁.V := IsModuleTopology.toContinuousSMul LL T₁.V
    change @Continuous ↥(LinearMap.ker F.f) T₁.V (moduleTopology LL ↥(LinearMap.ker F.f)) _
      (LinearMap.ker F.f).subtype
    let _ : TopologicalSpace ↥(LinearMap.ker F.f) := moduleTopology LL ↥(LinearMap.ker F.f)
    have : IsModuleTopology LL ↥(LinearMap.ker F.f) := ⟨rfl⟩
    exact IsModuleTopology.continuous_of_linearMap (LinearMap.ker F.f).subtype
  T_le := fun _ hx => hx
end LiftKer
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftReg
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def lreg_HCompl (W : LocWach PD LL O v n) : Prop :=
  ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → liftb_Complete W T
end LiftReg
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
def liftOpen (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    linj_HMid ((HW l).W K s LL h)
def liftBOpen (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    liftb_HStr ((HW l).W K s LL h)
def liftAOpen (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    lifta_HStr ((HW l).W K s LL h)
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open PowerSeries
section HStr1
variable {O : Type} [CommRing O]
def gradedIdeal (ϖ : O) (k : ℕ) : Ideal (PowerSeries O) where
  carrier := {f | ∀ j, coeff j f ∈ Ideal.span {ϖ} ^ (k - j)}
  add_mem' := by
    intro a b ha hb j
    rw [map_add]
    exact Ideal.add_mem _ (ha j) (hb j)
  zero_mem' := by
    intro j
    rw [map_zero]
    exact Ideal.zero_mem _
  smul_mem' := by
    intro c f hf j
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ (fun p hp => ?_)
    have hle : p.2 ≤ j := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf p.2))
end HStr1
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section HStrRing
variable (O : Type) [CommRing O] (n p : ℕ)
def hstrConst : PowerSeries O →+* LetA O n := Pi.constRingHom (ZMod n) (PowerSeries O)
def hstrI₀ : Ideal (PowerSeries O) := Ideal.span {PowerSeries.C ((p : ℕ) : O), PowerSeries.X}
def hstrI : Ideal (LetA O n) := (hstrI₀ O p).map (hstrConst O n)
variable {O n p}
end HStrRing
section HStrB
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n]
def hstrSyn (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (r : ZMod n → ℕ)
    (b : ∀ i, Fin (r i) → W.DD T) (hb : ∀ i j, b i j ∈ W.Nl T i) :
    ((Σ i, Fin (r i)) → PowerSeries O) →+ ↥(W.N T) where
  toFun c := ∑ κ : (Σ i, Fin (r i)), (Pi.single κ.1 (c κ) : LetA O n) •
    (⟨b κ.1 κ.2, liftb_Nl_le W T κ.1 (hb κ.1 κ.2)⟩ : ↥(W.N T))
  map_zero' := by simp
  map_add' c c' := by
    simp only [Pi.add_apply, Pi.single_add, add_smul, Finset.sum_add_distrib]
end HStrB
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section HStrAbs
end HStrAbs
section HStrA0
variable {O : Type} [CommRing O]
theorem hstra_algHom_ext (F G : PowerSeries O →ₐ[O] PowerSeries O)
    (hX : F PowerSeries.X = G PowerSeries.X) (hd : PowerSeries.X ∣ F PowerSeries.X) : F = G := by
  have hpoly : ∀ P : Polynomial O, F (P : PowerSeries O) = G (P : PowerSeries O) := by
    intro P
    have h : F.comp (Polynomial.coeToPowerSeries.algHom O) =
        G.comp (Polynomial.coeToPowerSeries.algHom O) := by
      apply Polynomial.algHom_ext
      simp [Polynomial.coeToPowerSeries.algHom_apply, hX]
    have h2 := DFunLike.congr_fun h P
    simpa [Polynomial.coeToPowerSeries.algHom_apply] using h2
  apply AlgHom.ext
  intro f
  rw [← sub_eq_zero]
  ext k
  have hdiv : (PowerSeries.X : PowerSeries O) ^ (k + 1) ∣ F f - G f := by
    have hf := PowerSeries.eq_shift_mul_X_pow_add_trunc (k + 1) f
    set g : PowerSeries O := PowerSeries.mk fun i => PowerSeries.coeff (i + (k + 1)) f with hg
    have e1 : F f = F g * (F PowerSeries.X) ^ (k + 1) +
        F ((f.trunc (k + 1) : Polynomial O) : PowerSeries O) := by
      conv_lhs => rw [hf]
      rw [map_add, map_mul, map_pow]
    have e2 : G f = G g * (G PowerSeries.X) ^ (k + 1) +
        G ((f.trunc (k + 1) : Polynomial O) : PowerSeries O) := by
      conv_lhs => rw [hf]
      rw [map_add, map_mul, map_pow]
    have e3 : F f - G f = (F g - G g) * (F PowerSeries.X) ^ (k + 1) := by
      rw [e1, e2, hpoly, ← hX]
      ring
    rw [e3]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hd _) _
  rw [map_zero]
  exact (PowerSeries.X_pow_dvd_iff.1 hdiv) k (Nat.lt_succ_self k)
end HStrA0
section HStrA1
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
theorem hstra_cc (W : LocWach PD LL O v n) (h9 : P9π₀ W) :
    PowerSeries.constantCoeff W.π₀₁ = 0 := by
  obtain ⟨w, hw⟩ := h9.2.2.1
  have h0 := congrFun hw (0 : ZMod n)
  have hk : PD.p - 1 ≠ 0 := by have := PD.hp.two_le; omega
  have h1 : W.π₀₁ = (w : LetA O n) 0 * PowerSeries.X ^ (PD.p - 1) := h0
  rw [h1, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hk, mul_zero]
theorem hstra_hasSubst (W : LocWach PD LL O v n) (h9 : P9π₀ W) : PowerSeries.HasSubst W.π₀₁ :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (hstra_cc W h9)
def hstraS (W : LocWach PD LL O v n) (h9 : P9π₀ W) : PowerSeries O →ₐ[O] PowerSeries O :=
  PowerSeries.substAlgHom (hstra_hasSubst W h9)
theorem hstraS_X (W : LocWach PD LL O v n) (h9 : P9π₀ W) : hstraS W h9 PowerSeries.X = W.π₀₁ :=
  PowerSeries.substAlgHom_X (hstra_hasSubst W h9)
theorem hstraS_inv (W : LocWach PD LL O v n) (h9 : P9π₀ W) (δ : W.Gam) (hδ : δ ∈ W.DelF)
    (f : PowerSeries O) : W.γ₀ δ (hstraS W h9 f) = hstraS W h9 f := by
  have hπ : W.γ₀ δ W.π₀₁ = W.π₀₁ := congrFun (h9.1 δ hδ) (0 : ZMod n)
  have h := hstra_algHom_ext ((W.γ₀ δ).comp (hstraS W h9)) (hstraS W h9)
    (by rw [AlgHom.comp_apply, hstraS_X, hπ])
    (by rw [AlgHom.comp_apply, hstraS_X, hπ]; exact PowerSeries.X_dvd_iff.2 (hstra_cc W h9))
  exact DFunLike.congr_fun h f
def hstraΘ (W : LocWach PD LL O v n) (h9 : P9π₀ W) : LetA O n →ₐ[O] ↥W.AΔ :=
  (letγ (hstraS W h9)).codRestrict W.AΔ (fun a δ hδ => by
    funext i
    exact hstraS_inv W h9 δ hδ (a i))
end HStrA1
section HStrA2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def hstraIA (O : Type) [CommRing O] (n p : ℕ) : Ideal (LetA O n) :=
  Ideal.span {((p : ℕ) : LetA O n), letπ}
def maximalIdealPowerSeries (O : Type) [CommRing O] (p : ℕ) : Ideal (PowerSeries O) :=
  Ideal.span {PowerSeries.C ((p : ℕ) : O), PowerSeries.X}
def hstraI (W : LocWach PD LL O v n) (h9 : P9π₀ W) : Ideal ↥W.AΔ :=
  Ideal.span {((PD.p : ℕ) : ↥W.AΔ), ⟨W.π₀, h9.1⟩}
end HStrA2
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
end Formalism.MainNotions.CrystallineLiftingBounds
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LqbAbs
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}
def lqb_semi (f : D₁ →ₗ[O] D₁) (σ : A →ₐ[O] A) (h : ∀ (a : A) (x : D₁), f (a • x) = σ a • f x) :
    D₁ →ₛₗ[(σ : A →+* A)] D₁ where
  toFun := f
  map_add' := f.map_add
  map_smul' := h
def lqb_desc (P : Submodule A D₁) (f : D₁ →ₗ[O] D₁) (σ : A →ₐ[O] A)
    (h : ∀ (a : A) (x : D₁), f (a • x) = σ a • f x) (hP : ∀ x ∈ P, f x ∈ P) :
    (D₁ ⧸ P) →ₗ[O] (D₁ ⧸ P) where
  toFun := P.mapQ P (lqb_semi f σ h) (fun x hx => hP x hx)
  map_add' := map_add _
  map_smul' := fun c x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change (Submodule.Quotient.mk (f (c • x)) : D₁ ⧸ P) = c • Submodule.Quotient.mk (f x)
      rw [f.map_smul]
      rfl
theorem lqb_desc_mk (P : Submodule A D₁) (f : D₁ →ₗ[O] D₁) (σ : A →ₐ[O] A)
    (h : ∀ (a : A) (x : D₁), f (a • x) = σ a • f x) (hP : ∀ x ∈ P, f x ∈ P) (x : D₁) :
    lqb_desc P f σ h hP (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl
abbrev lqbD (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) : Type := D₁ ⧸ LinearMap.range ι.f
theorem lqb_mk_eq_zero (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (x : D₁) :
    (Submodule.Quotient.mk x : lqbD ι) = 0 ↔ ∃ d, ι.f d = x := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
theorem lqb_Qpow_surj (W : Formalism.CoboundaryTransfers.WachMod B M D₀) (k : ℕ) :
    Function.Surjective (fun x : D₀ => B.Q ^ k • x) := by
  induction k with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨y, hy⟩ := W.Q_bij.2 x
    obtain ⟨z, hz⟩ := ih y
    refine ⟨z, ?_⟩
    change B.Q ^ (k + 1) • z = x
    rw [pow_succ', mul_smul]
    have hz' : B.Q ^ k • z = y := hz
    rw [hz']
    exact hy
def lqbW (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x)) :
    Formalism.CoboundaryTransfers.WachMod B M (lqbD ι) where
  N := W₁.N.map (LinearMap.range ι.f).mkQ
  φ := lqb_desc _ W₁.φ B.φ W₁.φ_smul (by rintro _ ⟨d, rfl⟩; exact ⟨W₀.φ d, ι.φ_comm d⟩)
  γ := lqb_desc _ W₁.γ B.γ W₁.γ_smul (by rintro _ ⟨d, rfl⟩; exact ⟨W₀.γ d, ι.γ_comm d⟩)
  φ_smul := fun a x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, lqb_desc_mk, lqb_desc_mk, W₁.φ_smul]
      rfl
  γ_smul := fun a x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, lqb_desc_mk, lqb_desc_mk, W₁.γ_smul]
      rfl
  comm := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H x => rw [lqb_desc_mk, lqb_desc_mk, lqb_desc_mk, lqb_desc_mk, W₁.comm]
  X_inj := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      intro h
      rw [← Submodule.Quotient.mk_smul, lqb_mk_eq_zero] at h
      obtain ⟨d, hd⟩ := h
      obtain ⟨d', hd'⟩ := hX d
      have hd'' : B.X • d' = d := hd'
      rw [lqb_mk_eq_zero]
      refine ⟨d', ?_⟩
      have : B.X • (x - ι.f d') = 0 := by rw [smul_sub, ← map_smul, hd'', hd, sub_self]
      exact (sub_eq_zero.1 (W₁.X_inj _ this)).symm
  Q_bij := by
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        induction y using Submodule.Quotient.induction_on with
        | H y =>
          have h : (Submodule.Quotient.mk (B.Q • (x - y)) : lqbD ι) = 0 := by
            have hxy' : B.Q • (Submodule.Quotient.mk x : lqbD ι) = B.Q • Submodule.Quotient.mk y := hxy
            rw [smul_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
              Submodule.Quotient.mk_smul, hxy', sub_self]
          rw [lqb_mk_eq_zero] at h
          obtain ⟨d, hd⟩ := h
          obtain ⟨d', hd'⟩ := W₀.Q_bij.2 d
          have hd'' : B.Q • d' = d := hd'
          have h2 : B.Q • (x - y) = B.Q • ι.f d' := by rw [← map_smul, hd'', hd]
          have h3 : x - y = ι.f d' := W₁.Q_bij.1 h2
          have h4 : (Submodule.Quotient.mk (x - y) : lqbD ι) = 0 := (lqb_mk_eq_zero ι _).2 ⟨d', h3.symm⟩
          rw [Submodule.Quotient.mk_sub] at h4
          exact sub_eq_zero.1 h4
    · intro x
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        obtain ⟨y, hy⟩ := W₁.Q_bij.2 x
        have hy' : B.Q • y = x := hy
        exact ⟨Submodule.Quotient.mk y, by
          change B.Q • (Submodule.Quotient.mk y : lqbD ι) = _
          rw [← Submodule.Quotient.mk_smul, hy']⟩
  φ_N := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨B.Q ^ M • W₁.φ x, W₁.φ_N x hx, rfl⟩
  γ_N := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', h⟩ := W₁.γ_N x hx
    refine ⟨Submodule.Quotient.mk x', ⟨x', hx', rfl⟩, ?_⟩
    change (Submodule.Quotient.mk (W₁.γ x) : lqbD ι) - Submodule.Quotient.mk x = _
    rw [← Submodule.Quotient.mk_sub, h]
    rfl
  γ_QN := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rintro ⟨n₁, hn₁, hn⟩
      have h0 : (Submodule.Quotient.mk (B.Q ^ M • y - n₁) : lqbD ι) = 0 := by
        rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
        exact sub_eq_zero.2 hn.symm
      obtain ⟨d, hd⟩ := (lqb_mk_eq_zero ι _).1 h0
      obtain ⟨d', hd'⟩ := lqb_Qpow_surj W₀ M d
      have hd'' : B.Q ^ M • d' = d := hd'
      have hy1 : B.Q ^ M • (y - ι.f d') = n₁ := by
        rw [smul_sub, ← map_smul, hd'', hd]; abel
      obtain ⟨y', hy', h⟩ := W₁.γ_QN (y - ι.f d') (by rw [hy1]; exact hn₁)
      refine ⟨Submodule.Quotient.mk y', ⟨B.Q ^ M • y', hy', rfl⟩, ?_⟩
      have hmk : (Submodule.Quotient.mk (y - ι.f d') : lqbD ι) = Submodule.Quotient.mk y := by
        rw [Submodule.Quotient.mk_sub, (lqb_mk_eq_zero ι _).2 ⟨d', rfl⟩, sub_zero]
      rw [← hmk]
      change (Submodule.Quotient.mk (W₁.γ (y - ι.f d')) : lqbD ι) - Submodule.Quotient.mk _ = _
      rw [← Submodule.Quotient.mk_sub, h]
      rfl
def lqbπ (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x)) :
    Formalism.CoboundaryTransfers.Hom W₁ (lqbW ι hX) where
  f := (LinearMap.range ι.f).mkQ
  φ_comm := fun _ => rfl
  γ_comm := fun _ => rfl
  N_le := fun x hx => ⟨x, hx, rfl⟩
def lqbS (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) :
    Formalism.CoboundaryTransfers.SES W₀ W₁ (lqbW ι hX) where
  ι := ι
  π := lqbπ ι hX
  ι_inj := hinj
  exact := fun x => lqb_mk_eq_zero ι x
  sat := hsat
abbrev lqaQ (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) : Type := lqbD ι
abbrev lqaW (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : ∀ x₀ : D₀, ∃ x, B.X • x = x₀) :
    Formalism.CoboundaryTransfers.WachMod B M (lqaQ ι) := lqbW ι hX
abbrev lqaS (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : ∀ x₀ : D₀, ∃ x, B.X • x = x₀)
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) :
    Formalism.CoboundaryTransfers.SES W₀ W₁ (lqaW ι hX) := lqbS ι hX hinj hsat
end LqbAbs
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LqbLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
def lqb_DDLeft (W : LocWach PD LL O v n) {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L)
    (π : LatHom T₁.L T₂.L) : Prop :=
  Function.Injective (W.map ι) ∧ ∀ x, W.map π (W.map ι x) = 0
def lqb_HLeft (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
    IsSESLat (Qp := Qp) ι π → lqb_DDLeft W ι π
end LqbLocal
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LqaLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA lifta_towZ
def lqa_HLeft (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
    IsSESLat (Qp := Qp) ι π →
      Function.Injective (W.map ι) ∧ ∀ x, W.map π (W.map ι x) = 0
end LqaLocal
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
end Formalism.MainNotions.CrystallineLiftingBounds


