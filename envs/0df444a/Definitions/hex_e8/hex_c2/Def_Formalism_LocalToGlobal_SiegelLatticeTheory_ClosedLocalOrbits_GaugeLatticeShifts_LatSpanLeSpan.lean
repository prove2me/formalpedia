-- Prove2me | Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:38.358146+00:00
-- url     : https://prove2.me/theorems/e8c24cec-e435-5951-ba1a-d0536775a40e
-- title:
--   Lat Span Le Span
-- statement:
--   Definitions and structural lemmas for Lat Span Le Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LatSpanLeSpan.lean

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_42.hex_39.Thm_Formalism_L2_SG_Pf_perpX_of_X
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
section Levi
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
def pX : S.V →ₗ[E] S.V := ∑ a, (S.hT (f a)).smulRight (e a)
def pY : S.V →ₗ[E] S.V := ∑ a, (S.hT (e a)).smulRight (f a)
theorem pX_apply (v : S.V) : pX e f v = ∑ a, S.hT (f a) v • e a := by
  simp [pX, LinearMap.sum_apply]
theorem pY_apply (v : S.V) : pY e f v = ∑ a, S.hT (e a) v • f a := by
  simp [pY, LinearMap.sum_apply]
theorem pj_eq (v : S.V) : pj e f v = v - pX e f v - pY e f v := by
  rw [pj_apply, pX_apply, pY_apply]
theorem decomp (v : S.V) : v = pX e f v + pY e f v + pj e f v := by
  rw [pj_eq]; abel
def lmap (δ : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V :=
  pj e f + (δ : S.V →ₗ[E] S.V) ∘ₗ pX e f + pY e f ∘ₗ (δ : S.V →ₗ[E] S.V) ∘ₗ pY e f
theorem lmap_apply (δ : S.V ≃ₗ[E] S.V) (v : S.V) :
    lmap e f δ v = pj e f v + δ (pX e f v) + pY e f (δ (pY e f v)) := by
  simp [lmap]
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hef in
theorem hT_f_pX (v : S.V) (b : Fin r) : S.hT (f b) (pX e f v) = S.hT (f b) v := by
  simp [pX_apply, map_sum, hfe' hef]
include hef in
theorem hT_e_pY (v : S.V) (b : Fin r) : S.hT (e b) (pY e f v) = S.hT (e b) v := by
  simp [pY_apply, map_sum, hef]
include hff in
theorem hT_f_pY (v : S.V) (b : Fin r) : S.hT (f b) (pY e f v) = 0 := by
  simp [pY_apply, map_sum, hff]
include hff in
theorem pX_pY (v : S.V) : pX e f (pY e f v) = 0 := by
  rw [pX_apply]; simp [hT_f_pY hff]
include hef in
theorem pY_pY (v : S.V) : pY e f (pY e f v) = pY e f v := by
  rw [pY_apply e f (pY e f v)]; simp only [hT_e_pY hef]; rw [pY_apply]
include hff hef in
theorem pj_pY (v : S.V) : pj e f (pY e f v) = 0 := by
  rw [pj_eq, pY_pY hef, pX_pY hff]; abel
include hef in
theorem pX_of_mem (x : S.V) (hx : x ∈ Submodule.span E (Set.range e)) : pX e f x = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  rw [pX_apply]
  simp [map_sum, hfe' hef]
include hee in
theorem pY_of_memX (x : S.V) (hx : x ∈ Submodule.span E (Set.range e)) : pY e f x = 0 := by
  rw [pY_apply]; simp [perpX_of_X hee x hx]
theorem pX_mem (v : S.V) : pX e f v ∈ Submodule.span E (Set.range e) := by
  rw [pX_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
include hee hef in
theorem pj_of_memX (x : S.V) (hx : x ∈ Submodule.span E (Set.range e)) : pj e f x = 0 := by
  rw [pj_eq, pX_of_mem hef x hx, pY_of_memX hee x hx]; abel
theorem hT_pX_left (v w : S.V) :
    S.hT (pX e f v) w = ∑ a, starRingEnd E (S.hT (f a) v) * S.hT (e a) w := by
  simp [pX_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
theorem hT_pY_left (v w : S.V) :
    S.hT (pY e f v) w = ∑ a, starRingEnd E (S.hT (e a) v) * S.hT (f a) w := by
  simp [pY_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
include hee hff hef in
theorem hT_pj_left (v w : S.V) : S.hT (pj e f v) w = S.hT (pj e f v) (pj e f w) := by
  conv_lhs => rw [decomp (e := e) (f := f) w]
  have h0 : ∀ a, S.hT (pj e f v) (e a) = 0 := fun a => by
    rw [← S.herm.eq (e a) (pj e f v), hT_e_pj hee hef, map_zero]
  have h0' : ∀ a, S.hT (pj e f v) (f a) = 0 := fun a => by
    rw [← S.herm.eq (f a) (pj e f v), hT_f_pj hff hef, map_zero]
  have h1 : S.hT (pj e f v) (pX e f w) = 0 := by
    simp [pX_apply, map_sum, h0]
  have h2 : S.hT (pj e f v) (pY e f w) = 0 := by
    simp [pY_apply, map_sum, h0']
  simp [map_add, h1, h2]
include hee hff hef in

theorem hT_coord (v w : S.V) :
    S.hT v w = ∑ a, starRingEnd E (S.hT (f a) v) * S.hT (e a) w +
      ∑ a, starRingEnd E (S.hT (e a) v) * S.hT (f a) w + S.hT (pj e f v) (pj e f w) := by
  conv_lhs => rw [decomp (e := e) (f := f) v]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hT_pX_left, hT_pY_left,
    hT_pj_left hee hff hef]
end Levi
section LeviIso
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  {δ : S.V ≃ₗ[E] S.V} (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
  (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
include hff hef in
theorem lmap_coordX (v : S.V) (b : Fin r) : S.hT (f b) (lmap e f δ v) = S.hT (f b) (δ (pX e f v)) := by
  rw [lmap_apply]
  simp [map_add, hT_f_pj hff hef, hT_f_pY hff]
include hee hef hX in
theorem lmap_coordY (v : S.V) (b : Fin r) : S.hT (e b) (lmap e f δ v) = S.hT (e b) (δ (pY e f v)) := by
  rw [lmap_apply]
  simp [map_add, hT_e_pj hee hef, hT_e_pY hef, perpX_of_X hee _ (hX _ (pX_mem v))]
include hee hff hef hX in
theorem pj_lmap (v : S.V) : pj e f (lmap e f δ v) = pj e f v := by
  rw [lmap_apply, map_add, map_add, pj_pj hee hff hef, pj_of_memX hee hef _ (hX _ (pX_mem v)),
    pj_pY hff hef]
  abel
include hee hff hef hδ hX in

theorem lmap_isom (v w : S.V) : S.hT (lmap e f δ v) (lmap e f δ w) = S.hT v w := by
  rw [hT_coord hee hff hef (lmap e f δ v), hT_coord hee hff hef v w]
  simp only [lmap_coordX hff hef, lmap_coordY hee hef hX, pj_lmap hee hff hef hX]
  have hx : ∀ u, δ (pX e f u) ∈ Submodule.span E (Set.range e) := fun u => hX _ (pX_mem u)
  have e1 : ∑ a, starRingEnd E (S.hT (f a) (δ (pX e f v))) * S.hT (e a) (δ (pY e f w)) =
      ∑ a, starRingEnd E (S.hT (f a) v) * S.hT (e a) w := by
    rw [← hT_pX_left, pX_of_mem hef _ (hx v), isom_apply hδ, hT_pX_left]
    simp only [hT_e_pY hef]
  have e2 : ∑ a, starRingEnd E (S.hT (e a) (δ (pY e f v))) * S.hT (f a) (δ (pX e f w)) =
      ∑ a, starRingEnd E (S.hT (e a) v) * S.hT (f a) w := by
    rw [← hT_pY_left]
    have h0 : S.hT (pY e f (δ (pY e f v))) (δ (pX e f w)) = S.hT (δ (pY e f v)) (δ (pX e f w)) := by
      conv_rhs => rw [decomp (e := e) (f := f) (δ (pY e f v))]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hT_pX_left,
        hT_pj_left hee hff hef, pj_of_memX hee hef _ (hx w)]
      simp [perpX_of_X hee _ (hx w)]
    rw [h0, isom_apply hδ, hT_pY_left]
    simp only [hT_f_pX hef]
  rw [e1, e2]
include hee hff hef hδ hX in
theorem lmap_inj : Function.Injective (lmap e f δ) := by
  intro v w h
  have h0 : ∀ y, S.hT (v - w) y = 0 := fun y => by
    rw [← lmap_isom hee hff hef hδ hX, map_sub, h, sub_self, map_zero, LinearMap.zero_apply]
  exact sub_eq_zero.1 (S.nondeg.1 _ h0)
def lequiv : S.V ≃ₗ[E] S.V :=
  haveI := S.fd
  LinearEquiv.ofInjectiveEndo (lmap e f δ) (lmap_inj hee hff hef hδ hX)
end LeviIso
section LeviLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  {δ : S.V ≃ₗ[E] S.V} (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
  (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
  (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) {Λ L : Submodule (𝓞 E) S.V}
  (hΛ : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
  (hLp : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
  (hδ1 : ∀ x ∈ latSpan aa e, δ x ∈ Λ) (hδ2 : ∀ x ∈ latSpan aa e, δ.symm x ∈ Λ)
end LeviLat
section Witt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Witt
section Lift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
end Lift
end Formalism.L2.SG.Pf.Act


