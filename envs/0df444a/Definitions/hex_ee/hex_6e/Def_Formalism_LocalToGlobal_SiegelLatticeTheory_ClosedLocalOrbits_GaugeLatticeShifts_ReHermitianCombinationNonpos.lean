-- Prove2me | Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:57.182297+00:00
-- url     : https://prove2.me/theorems/ee6efa7e-667b-5ff1-8d43-ff5dabc675e6
-- title:
--   Re Hermitian Combination Nonpos
-- statement:
--   Definitions and structural lemmas for Re Hermitian Combination Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical
namespace Formalism.L2.SG.Pf
open NumberField Module
section Quot
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
abbrev Xc (W X : Submodule E V) : Submodule E W := X.comap W.subtype
abbrev QW (W X : Submodule E V) : Type := W ⧸ Xc W X
def qForm1 (h : V →ₗ⋆[E] V →ₗ[E] E) (W X : Submodule E V)
    (hR : ∀ x ∈ W, ∀ y ∈ X, h x y = 0) : W →ₗ⋆[E] QW W X →ₗ[E] E where
  toFun w := (Xc W X).liftQ (h.domRestrict₁₂ W W w) (by
    intro y hy
    simp only [LinearMap.mem_ker, LinearMap.domRestrict₁₂_apply]
    exact hR _ w.2 _ hy)
  map_add' a b := by
    apply Submodule.linearMap_qext
    ext y
    simp
  map_smul' c a := by
    apply Submodule.linearMap_qext
    ext y
    simp
def qForm (h : V →ₗ⋆[E] V →ₗ[E] E) (W X : Submodule E V)
    (hR : ∀ x ∈ W, ∀ y ∈ X, h x y = 0) (hL : ∀ x ∈ X, ∀ y ∈ W, h x y = 0) :
    QW W X →ₗ⋆[E] QW W X →ₗ[E] E :=
  (Xc W X).liftQ (qForm1 h W X hR) (by
    intro x hx
    simp only [LinearMap.mem_ker]
    apply Submodule.linearMap_qext
    ext y
    simp only [qForm1, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.domRestrict₁₂_apply, LinearMap.zero_comp,
      LinearMap.zero_apply]
    exact hL _ hx _ y.2)
theorem mem_of_map_eq {γ : V ≃ₗ[E] V} {U U' : Submodule E V} (hU : U.map (γ : V →ₗ[E] V) = U') (v : V) :
    γ v ∈ U' ↔ v ∈ U := by
  constructor
  · intro hv
    rw [← hU] at hv
    obtain ⟨y, hy, hyv⟩ := hv
    have : y = v := γ.injective hyv
    exact this ▸ hy
  · intro hv
    rw [← hU]
    exact Submodule.mem_map_of_mem hv
def qEquiv (δ : V ≃ₗ[E] V) (W X : Submodule E V) (hW : W.map (δ : V →ₗ[E] V) = W)
    (hX : X.map (δ : V →ₗ[E] V) = X) : QW W X ≃ₗ[E] QW W X :=
  Submodule.Quotient.equiv (Xc W X) (Xc W X) (δ.ofSubmodules W W hW) (by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Submodule.mem_comap, Submodule.subtype_apply] at hy ⊢
      rw [LinearEquiv.coe_coe, LinearEquiv.ofSubmodules_apply]
      exact (mem_of_map_eq hX _).2 hy
    · intro hw
      simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw
      have h1 : δ (δ.symm w) ∈ W := by simpa using w.2
      have h2 : δ (δ.symm w) ∈ X := by simpa using hw
      refine ⟨⟨δ.symm w, (mem_of_map_eq hW _).1 h1⟩, (mem_of_map_eq hX _).1 h2, ?_⟩
      apply Subtype.ext
      simp)
def qLat (Λ : Submodule (𝓞 E) V) (W X : Submodule E V) : Submodule (𝓞 E) (QW W X) :=
  (Λ.comap ((W.subtype).restrictScalars (𝓞 E))).map ((Xc W X).mkQ.restrictScalars (𝓞 E))
end Quot
section Helpers
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Helpers
section Sig
open Matrix
def cform {n : Type} [Fintype n] (G : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star x ⬝ᵥ (G *ᵥ y)
end Sig
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Corank
def IotaLift (D : D7) (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → ∀ x : Carrier (PD D Λ (lf D F0) u'), ∀ x' ∈ Lrep Λ x.1,
      ∃ l ∈ Lrep Λ (lf D F0), l - x' ∈ NgX Λ (gS D) (lf D F0) x.1
def PosW (D : D7) : Prop :=
  ∀ T' : ℕ, 0 < T' → ∀ F' : FlagG (VS D) D.R.rS (T' : D.host.E), ∀ v ∈ orth (VS D) F'.Xplus, v ∉ F'.X →
    0 < Algebra.trace ℚ D.host.E ((VS D).hT v v)
end D7
section PosWPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
end PosWPf
section Final
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Corank
end Final
end Formalism.L2.SG.Pf


