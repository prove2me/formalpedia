-- Prove2me | Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:51:11.409463+00:00
-- url     : https://prove2.me/theorems/a86d7871-71b1-5d1e-a37c-663cce59c7a4
-- title:
--   Card Le Of Span
-- statement:
--   Definitions and structural lemmas for Card Le Of Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeOfSpan.lean

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
section Frames
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk]
def Phi (φ : Rk →ₐ[k] Rk) (m : ℕ) : Rk ⊗[k] (Fin m → k) →ₗ[k] Rk ⊗[k] (Fin m → k) :=
  φ.toLinearMap.rTensor _
def Act (a : G → (Rk →ₐ[k] Rk)) (A : Ob k G) (g : G) : Rk ⊗[k] (Fin A.m → k) →ₗ[k] Rk ⊗[k] (Fin A.m → k) :=
  TensorProduct.map (a g).toLinearMap (A.ρ g)
@[simp] theorem Phi_tmul (φ : Rk →ₐ[k] Rk) (m : ℕ) (r : Rk) (t : Fin m → k) :
    Phi φ m (r ⊗ₜ[k] t) = φ r ⊗ₜ[k] t := rfl
@[simp] theorem Act_tmul (a : G → (Rk →ₐ[k] Rk)) (A : Ob k G) (g : G) (r : Rk) (t : Fin A.m → k) :
    Act a A g (r ⊗ₜ[k] t) = a g r ⊗ₜ[k] A.ρ g t := rfl
def IsFrame (κ : k⸨X⸩ →+* Rk) (ε : Rk) {m : ℕ} (β : Vc k m →+ Rk ⊗[k] (Fin m → k)) : Prop :=
  Function.Injective β ∧ (∀ (c : k⸨X⸩) x, β (c • x) = κ c • β x) ∧ (∀ x, ε • β x = β x) ∧
    ∀ t, ε ⊗ₜ[k] t ∈ Submodule.span Rk (Set.range β)
structure IsFrames {l n : ℕ} [NeZero n] (R : RingPG k l) (κ : k⸨X⸩ →+* Rk) (φ : Rk →ₐ[k] Rk)
    (a : G → (Rk →ₐ[k] Rk)) (g₀ : G) (ε : ZMod n → Rk) (Obj : Ob k G → Prop)
    (β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))) : Prop where
  κ_k : ∀ c : k, κ (algebraMap k k⸨X⸩ c) = algebraMap k Rk c
  κ_φ : ∀ c, φ (κ c) = κ (R.φ c)
  κ_γ : ∀ c, a g₀ (κ c) = κ (R.γ c)
  comm : ∀ x, φ (a g₀ x) = a g₀ (φ x)
  ε_idem : ∀ i, IsIdempotentElem (ε i)
  ε_orth : ∀ i j, i ≠ j → ε i * ε j = 0
  ε_sum : ∑ i, ε i = 1
  ε_ne : ∀ i, ε i ≠ 0
  ε_φ : ∀ i, φ (ε (i - 1)) = ε i
  ε_γ : ∀ i, a g₀ (ε i) = ε i
  obj_sub : ∀ A B f, IsHom A B f → Function.Injective f → Obj B → Obj A
  obj_quot : ∀ A B f, IsHom A B f → Function.Surjective f → Obj A → Obj B
  obj_sum : ∀ A B C i j, IsHom A C i → IsHom B C j → Function.Surjective (i.coprod j) → Obj A → Obj B → Obj C
  obj_one : Obj (chr 1)
  frame : ∀ A, Obj A → ∀ i, IsFrame κ (ε i) (β A i)
  st_φ : ∀ A, Obj A → ∀ i x, ∃ y, β A i y = Phi φ A.m (β A (i - 1) x)
  st_γ : ∀ A, Obj A → ∀ i x, ∃ y, β A i y = Act a A g₀ (β A i x)
  γ_inj : ∀ A, Function.Injective (Act a A g₀)
  γ_surj : ∀ A, Obj A → ∀ i y, ∃ x, β A i y = Act a A g₀ (β A i x)
  st_map : ∀ A B f, Obj A → Obj B → IsHom A B f → ∀ i x, ∃ y, β B i y = f.baseChange Rk (β A i x)
  unit : ∀ i, ∃ x, β (chr 1) i x = ε i ⊗ₜ[k] (fun _ => 1)
  fix : ∀ A, Obj A → ∀ y, Phi φ A.m y = y → Act a A g₀ y = y → (∀ i, ∃ x, β A i x = ε i • y) →
    ∃ t, y = (1 : Rk) ⊗ₜ[k] t ∧ ∀ g, A.ρ g t = t
end Frames
section Comparison₂
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
def redT {M : Type} [AddCommGroup M] [Module O M] {m : ℕ} (q : M →ₗ[O] (Fin m → k)) :
    RW ⊗[O] M →+ Rk ⊗[k] (Fin m → k) :=
  TensorProduct.liftAddHom
    { toFun := fun w =>
        { toFun := fun t => ρ w ⊗ₜ[k] q t
          map_zero' := by simp
          map_add' := fun _ _ => by simp [tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_tmul] }
    (fun c w t => by
      change ρ (c • w) ⊗ₜ[k] q t = ρ w ⊗ₜ[k] q (c • t)
      rw [map_smul, map_smul, ← algebraMap_smul k c (ρ w), ← algebraMap_smul k c (q t), smul_tmul])
def J (T : LocLat G Qp LL O) {m : ℕ} (q : ↥T.L.T →ₗ[O] (Fin m → k)) : W.DD T →+ Rk ⊗[k] (Fin m → k) :=
  (redT ρ q).comp (E.jD T).toAddMonoidHom
def rE : W.EE →+* Rk := (ρ : RW →+* Rk).comp (E.ioE : W.EE →+* RW)
def eps (i : ZMod n) : Rk := rE E ρ (algebraMap (LetA O n) W.EE (letE i))
structure IsRed (lam : O) (κ : k⸨X⸩ →+* Rk) : Prop where
  res_surj : Function.Surjective (algebraMap O k)
  res_ker : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x
  lam_ne : algebraMap O LL lam ≠ 0
  eps_ne : ∀ i, eps E ρ i ≠ 0
  κ_of : ∀ i c, ∃ e, eps E ρ i * κ c = eps E ρ i * rE E ρ e
  of_κ : ∀ i e, ∃ c, eps E ρ i * rE E ρ e = eps E ρ i * κ c
  ker : ∀ i e, eps E ρ i * rE E ρ e = 0 →
    ∃ e', algebraMap (LetA O n) W.EE (letE i) * e = algebraMap O W.EE lam * e'
  κ_A : ∀ i (c : LetA O n), eps E ρ i * rE E ρ (algebraMap (LetA O n) W.EE c) =
    eps E ρ i * κ ((PowerSeries.map (algebraMap O k) (c i) : k⟦X⟧) : k⸨X⸩)
structure IsDel (κ : k⸨X⸩ →+* Rk) (a : G → (Rk →ₐ[k] Rk)) (ι : k⸨X⸩ →+* k⸨X⸩)
    (σ : {δ // δ ∈ W.DelF} → (k⸨X⸩ →+* k⸨X⸩)) : Prop where
  a_ρ : ∀ g w, a g (ρ w) = ρ (gR g w)
  a_eps : ∀ g i, a g (eps E ρ i) = eps E ρ i
  a_κ : ∀ g (δ : {δ // δ ∈ W.DelF}), W.resΓ g = δ.1 → ∀ c, a g (κ c) = κ (σ δ c)
  σ_inj : Function.Injective σ
  σ_fix : ∀ c, (∀ δ, σ δ c = c) ↔ ∃ c₀, ι c₀ = c
  card_ne : ((W.DelF.card : ℕ) : k) ≠ 0
end Comparison₂
end GlobalTheory.RedFun


