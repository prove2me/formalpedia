-- Prove2me | Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:15:57.894747+00:00
-- url     : https://prove2.me/theorems/d735218b-26ee-584f-8f04-6af80fde7fcf
-- title:
--   Base Font
-- statement:
--   Definitions and structural lemmas for Base Font, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseFont.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
section Font
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
section Fil
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL V]
end Fil
section Constr
variable (A : GRep G Qp LL O) (U : Submodule LL A.V) (hU : ∀ g, ∀ u ∈ U, A.ρ g u ∈ U)
def subRho : Representation LL G ↥U where
  toFun g := (A.ρ g).restrict (hU g)
  map_one' := by
    ext u
    simp
  map_mul' g h := by
    ext u
    simp [Module.End.mul_apply]
def GRep.sub : GRep G Qp LL O :=
  letI : TopologicalSpace ↥U := moduleTopology LL ↥U
  haveI : IsModuleTopology LL ↥U := ⟨rfl⟩
  haveI : ContinuousAdd ↥U := IsModuleTopology.toContinuousAdd LL ↥U
  haveI : ContinuousSMul LL ↥U := IsModuleTopology.toContinuousSMul LL ↥U
  { V := ↥U
    ρ := subRho A U hU
    cont := by
      intro x
      obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
      have hrc : Continuous r := IsModuleTopology.continuous_of_linearMap r
      have e : (fun g => subRho A U hU g x) = fun g => r (A.ρ g (x : A.V)) := by
        funext g
        have := LinearMap.congr_fun hr (subRho A U hU g x)
        exact this.symm
      rw [e]
      exact hrc.comp (A.cont x) }
def quotRho : Representation LL G (A.V ⧸ U) where
  toFun g := U.mapQ U (A.ρ g) (fun u hu => hU g u hu)
  map_one' := by
    apply Submodule.linearMap_qext
    ext u
    simp
  map_mul' g h := by
    apply Submodule.linearMap_qext
    ext u
    simp [Module.End.mul_apply]
def GRep.quot : GRep G Qp LL O :=
  letI : TopologicalSpace (A.V ⧸ U) := moduleTopology LL (A.V ⧸ U)
  haveI : IsModuleTopology LL (A.V ⧸ U) := ⟨rfl⟩
  haveI : ContinuousAdd (A.V ⧸ U) := IsModuleTopology.toContinuousAdd LL (A.V ⧸ U)
  haveI : ContinuousSMul LL (A.V ⧸ U) := IsModuleTopology.toContinuousSMul LL (A.V ⧸ U)
  { V := A.V ⧸ U
    ρ := quotRho A U hU
    cont := by
      intro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective U x
      have hc : Continuous U.mkQ := IsModuleTopology.continuous_of_linearMap U.mkQ
      exact hc.comp (A.cont y) }
end Constr
@[reducible] def GRep.ofLat (T : LocLat G Qp LL O) : GRep G Qp LL O :=
  { V := T.V, ρ := T.ρ, cont := T.cont }
def CJ (A : GRep G Qp LL O) (S : (K →ₐ[Qp] LL) → Set ℤ) : Prop :=
  IsCrys PD A.ρ ∧ ∀ τ, JumpsInV PD A.ρ τ (S τ)
variable {PD}
section Sums
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hc : ∀ x v, Continuous fun g => (Ms x g).mulVec v)
def sumRho {m : ℕ} (xs : Fin m → ι) : Representation LL G (Fin m → Fin k → LL) where
  toFun g := LinearMap.pi fun a => (Matrix.toLin' (Ms (xs a) g)) ∘ₗ LinearMap.proj a
  map_one' := by
    ext u a j
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    funext a
    simp [Module.End.mul_apply, Matrix.toLin'_mul]
def GRep.sum {m : ℕ} (xs : Fin m → ι) : GRep G Qp LL O :=
  { V := Fin m → Fin k → LL
    ρ := sumRho Ms xs
    cont := fun u => continuous_pi fun a => hc (xs a) (u a) }
def GRep.mat (x : ι) : GRep G Qp LL O :=
  { V := Fin k → LL
    ρ := matRep (Ms x)
    cont := fun v => hc x v }
section Plain
variable {m : ℕ} (xs : Fin (m + 1) → ι)
def inc0 (LL : Type) [Field LL] (k m : ℕ) : (Fin k → LL) →ₗ[LL] (Fin (m + 1) → Fin k → LL) :=
  LinearMap.single LL (fun _ : Fin (m + 1) => Fin k → LL) 0
def tl (LL : Type) [Field LL] (k m : ℕ) : (Fin (m + 1) → Fin k → LL) →ₗ[LL] (Fin m → Fin k → LL) :=
  LinearMap.pi fun a => LinearMap.proj a.succ
def cons0 (LL : Type) [Field LL] (k m : ℕ) : (Fin m → Fin k → LL) →ₗ[LL] (Fin (m + 1) → Fin k → LL) :=
  LinearMap.pi fun a => Fin.cases 0 (fun b => LinearMap.proj b) a
end Plain
end Sums
end Font
end Formalism.MainNotions.N


