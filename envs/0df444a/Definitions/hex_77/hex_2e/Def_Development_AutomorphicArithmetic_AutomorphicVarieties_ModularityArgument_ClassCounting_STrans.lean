-- Prove2me | Definitions.hex_77.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_STrans
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_STrans
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:15:22.321979+00:00
-- url     : https://prove2.me/theorems/772efc44-1678-5585-a9db-a0248ffe0b1c
-- title:
--   STrans
-- statement:
--   Definitions and structural lemmas for STrans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/STrans.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_81.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SChain
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrism
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single


set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace UpperTheory.V.ZK.Trans
section Abstract
variable (A : Type) [CommRing A] {G H X Y M : Type} [Group G] [Group H] [CommGroup M]
def term (a : G → X → X) (c : G → X → M) (x : X) {m : ℕ} (g : Fin m → G) : Fin m → M :=
  fun i => c (g i) (a (Fin.partialProd g i.castSucc) x)
def tr [Fintype X] (a : G → X → X) (c : G → X → M) (m : ℕ) : Ch A G m →ₗ[A] Ch A M m :=
  Finsupp.linearCombination A fun g => ∑ x, Finsupp.single (term a c x g) 1
structure IsCoc (a : G → X → X) (c : G → X → M) : Prop where
  a_one : ∀ x, a 1 x = x
  a_mul : ∀ g h x, a (g * h) x = a h (a g x)
  c_mul : ∀ g h x, c (g * h) x = c g x * c h (a g x)
variable {A}
def IsCoc.perm {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (g : G) : X ≃ X where
  toFun := a g
  invFun := a g⁻¹
  left_inv x := by rw [← h.a_mul, mul_inv_cancel, h.a_one]
  right_inv x := by rw [← h.a_mul, inv_mul_cancel, h.a_one]
end Abstract
section Lines
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {G : Type} [Group G] {A : Type} [CommRing A]
def Homog (l : V → kˣ) : Prop := ∀ (u : kˣ) (v : V), v ≠ 0 → l (u • v) = u * l v
theorem exists_homog (k V : Type) [Field k] [AddCommGroup V] [Module k V] : ∃ l : V → kˣ, Homog l := by
  classical
  have h : ∀ (v : V) (hv : v ≠ 0), ∃ u : kˣ, u • (Projectivization.mk k v hv).rep = v := fun v hv => by
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
    exact ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩
  choose l hl using h
  refine ⟨fun v => if hv : v = 0 then 1 else l v hv, fun u v hv => ?_⟩
  have huv : u • v ≠ 0 := (smul_ne_zero_iff_ne u).2 hv
  simp only [dif_neg hv, dif_neg huv]
  have e : Projectivization.mk k (u • v) huv = Projectivization.mk k v hv :=
    (Projectivization.mk_eq_mk_iff k _ _ _ _).2 ⟨u, rfl⟩
  have h1 := hl _ huv
  rw [e] at h1
  have h2 : (u * l v hv) • (Projectivization.mk k v hv).rep = u • v := by rw [mul_smul, hl]
  apply Units.ext
  exact smul_left_injective k (Projectivization.rep_nonzero _) (h1.trans h2.symm)
def lam (k V : Type) [Field k] [AddCommGroup V] [Module k V] : V → kˣ := (exists_homog k V).choose
def la (ρ : G →* (V ≃ₗ[k] V)) (g : G) (x : ℙ k V) : ℙ k V := (ρ g)⁻¹ • x
def lc (ρ : G →* (V ≃ₗ[k] V)) (l : V → kˣ) (g : G) (x : ℙ k V) : kˣ := l x.rep / l ((ρ g)⁻¹ x.rep)
theorem ne0 (e : V ≃ₗ[k] W) {v : V} (hv : v ≠ 0) : e v ≠ 0 := by simpa using hv
instance fin [Finite V] : Fintype (ℙ k V) :=
  @Fintype.ofFinite _ (Finite.of_injective _ fun x y (h : x.rep = y.rep) => by
    rw [← x.mk_rep, ← y.mk_rep]; congr 1)
def theta (k : Type) [Field k] {m : ℕ} (t : Ch A kˣ m →ₗ[A] A) : Fam k A m := fun V _ _ _ =>
  t.comp (tr A (la (MonoidHom.id _)) (lc (MonoidHom.id _) (lam k V)) m)
open Classical in
def pr0 (v : V × W) (hv : v ≠ 0) : ℙ k V ⊕ ℙ k W :=
  if h : v.1 = 0 then Sum.inr (Projectivization.mk k v.2 fun h2 => hv (Prod.ext h h2))
  else Sum.inl (Projectivization.mk k v.1 h)
def pr (x : ℙ k (V × W)) : ℙ k V ⊕ ℙ k W := pr0 x.rep x.rep_nonzero
end Lines
end UpperTheory.V.ZK.Trans
end


