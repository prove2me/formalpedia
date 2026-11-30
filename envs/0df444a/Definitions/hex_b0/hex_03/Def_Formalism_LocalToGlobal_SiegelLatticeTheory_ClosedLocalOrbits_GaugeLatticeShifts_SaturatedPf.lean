-- Prove2me | Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:29:15.277829+00:00
-- url     : https://prove2.me/theorems/b00398da-2f01-4e65-99a2-fb3c05625470
-- title:
--   Saturated Pf
-- statement:
--   Definitions and structural lemmas for Saturated Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open scoped Classical
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
section Transport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
section Lin
variable (β : S.V ≃ₗ[E] S.V)
end Lin
section Isom
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T T' : E}
end Isom
section Group
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T : E}
end Group
section Rel
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T T' : E}
def conjL (Y : S.V →ₗ[E] S.V) : S.V →ₗ[E] S.V :=
  (β : S.V →ₗ[E] S.V) ∘ₗ Y ∘ₗ (β.symm : S.V →ₗ[E] S.V)
end Rel
section Conv
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E}
end Conv
end Transport
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
end D7
section Loc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem hT_span_left {s : Set S.V} {v : S.V} (h : ∀ x ∈ s, S.hT x v = 0) :
    ∀ x ∈ Submodule.span E s, S.hT x v = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]
variable {T T' : E}
end Loc
section Mplus
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Mplus
section BBF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def Apart (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) : Submodule (𝓞 E) S.V :=
  XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt}
def Mint (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') : Submodule (𝓞 E) S.V :=
  Submodule.span (𝓞 E) ((Apart Λ F : Set S.V) ∪
    (fun w => (g : E)⁻¹ • w) '' ((UU Λ F F' ⊓ Ideal.span {(g : 𝓞 E)} • Λ : Submodule (𝓞 E) S.V) : Set S.V))
variable (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T')
end BBF
section DC
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
variable {F : LFlag S r T} {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
end DC
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
end D7
section Split
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
def pj : S.V →ₗ[E] S.V :=
  LinearMap.id - ∑ a, (S.hT (f a)).smulRight (e a) - ∑ a, (S.hT (e a)).smulRight (f a)
theorem pj_apply (v : S.V) : pj e f v = v - ∑ a, S.hT (f a) v • e a - ∑ a, S.hT (e a) v • f a := by
  simp [pj, LinearMap.sub_apply, LinearMap.sum_apply]
def bmap (δ : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V :=
  (LinearMap.id - pj e f) + pj e f ∘ₗ (δ : S.V →ₗ[E] S.V) ∘ₗ pj e f
theorem bmap_apply (δ : S.V ≃ₗ[E] S.V) (v : S.V) : bmap e f δ v = (v - pj e f v) + pj e f (δ (pj e f v)) := by
  simp [bmap]
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hef in
theorem hfe' (a b : Fin r) : S.hT (f a) (e b) = if b = a then 1 else 0 := by
  rw [← S.herm.eq (e b) (f a), hef]
  split_ifs <;> simp
include hee hef in
theorem pj_e (b : Fin r) : pj e f (e b) = 0 := by
  rw [pj_apply]
  simp [hfe' hef, hee]
theorem pj_perp (v : S.V) (hv : ∀ a, S.hT (e a) v = 0 ∧ S.hT (f a) v = 0) : pj e f v = v := by
  rw [pj_apply]
  simp [(hv _).1, (hv _).2]
include hee hef in
theorem hT_e_pj (v : S.V) (b : Fin r) : S.hT (e b) (pj e f v) = 0 := by
  rw [pj_apply]
  simp [hee, hef]
include hff hef in
theorem hT_f_pj (v : S.V) (b : Fin r) : S.hT (f b) (pj e f v) = 0 := by
  rw [pj_apply]
  simp [hff, hfe' hef]
include hee hff hef in
theorem pj_pj (v : S.V) : pj e f (pj e f v) = pj e f v :=
  pj_perp _ fun a => ⟨hT_e_pj hee hef v a, hT_f_pj hff hef v a⟩
include hee hef in
theorem pj_X (x : S.V) (hx : x ∈ Submodule.span E (Set.range e)) : pj e f x = 0 := by
  have : Submodule.span E (Set.range e) ≤ LinearMap.ker (pj e f) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact pj_e hee hef b
  exact this hx
theorem pj_sub_mem (u : S.V) (hu : ∀ a, S.hT (e a) u = 0) :
    pj e f u - u ∈ Submodule.span E (Set.range e) := by
  have : pj e f u - u = -∑ a, S.hT (f a) u • e a := by
    rw [pj_apply]; simp only [hu, zero_smul, Finset.sum_const_zero, sub_zero]; abel
  rw [this]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
theorem hT_X_left (y : S.V) (hy : ∀ a, S.hT (e a) y = 0) (x : S.V) (hx : x ∈ Submodule.span E (Set.range e)) :
    S.hT x y = 0 :=
  hT_span_left (by rintro _ ⟨b, rfl⟩; exact hy b) x hx
theorem perpX_map (δ : S.V ≃ₗ[E] S.V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX' : ∀ x ∈ Submodule.span E (Set.range e), δ.symm x ∈ Submodule.span E (Set.range e))
    (y : S.V) (hy : ∀ a, S.hT (e a) y = 0) (a : Fin r) : S.hT (e a) (δ y) = 0 := by
  have := isom_apply hδ (δ.symm (e a)) y
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this]
  exact hT_X_left y hy _ (hX' _ (Submodule.subset_span ⟨a, rfl⟩))
include hee hff hef in
theorem bmap_inv (δ : S.V ≃ₗ[E] S.V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX' : ∀ x ∈ Submodule.span E (Set.range e), δ.symm x ∈ Submodule.span E (Set.range e)) (v : S.V) :
    bmap e f δ.symm (bmap e f δ v) = v := by
  have hpw : pj e f (pj e f v) = pj e f v := pj_pj hee hff hef v
  have hq : pj e f (bmap e f δ v) = pj e f (δ (pj e f v)) := by
    rw [bmap_apply, map_add, map_sub, hpw, sub_self, zero_add, pj_pj hee hff hef]
  have hu := perpX_map δ hδ hX' _ (fun a => hT_e_pj hee hef v a)
  have hx₁ := pj_sub_mem (e := e) (f := f) _ hu
  have key : pj e f (δ.symm (pj e f (δ (pj e f v)))) = pj e f v := by
    have : δ.symm (pj e f (δ (pj e f v))) = pj e f v + δ.symm (pj e f (δ (pj e f v)) - δ (pj e f v)) := by
      rw [map_sub, LinearEquiv.symm_apply_apply]; abel
    rw [this, map_add, hpw, pj_X hee hef _ (hX' _ hx₁), add_zero]
  rw [bmap_apply, hq, key, bmap_apply]
  abel
end Split
section SplitEquiv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}
def bEquiv (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0) (δ : S.V ≃ₗ[E] S.V)
    (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
    (hX' : ∀ x ∈ Submodule.span E (Set.range e), δ.symm x ∈ Submodule.span E (Set.range e)) :
    S.V ≃ₗ[E] S.V :=
  LinearEquiv.ofLinearMap (bmap e f δ) (bmap e f δ.symm)
    (LinearMap.ext fun v => by
      have := bmap_inv hee hff hef δ.symm (Subgroup.inv_mem _ hδ)
        (fun x hx => by rw [LinearEquiv.symm_symm]; exact hX x hx) v
      rw [LinearEquiv.symm_symm] at this
      simpa using this)
    (LinearMap.ext fun v => by simpa using bmap_inv hee hff hef δ hδ hX' v)
end SplitEquiv
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
end D7
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end D7
section Int
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def MplusInt (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') :
    Submodule (𝓞 E) S.V :=
  UU Λ F F' ⊔ Submodule.span (𝓞 E) {v | ∃ u' ∈ Apart Λ F', ∃ u ∈ Apart Λ F,
    u' - u ∈ Ideal.span {(g : 𝓞 E)} • Λ ∧ v = (g : E)⁻¹ • (u' - u)}
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}
end Int
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
end D7
end Formalism.L2.SG.Pf


