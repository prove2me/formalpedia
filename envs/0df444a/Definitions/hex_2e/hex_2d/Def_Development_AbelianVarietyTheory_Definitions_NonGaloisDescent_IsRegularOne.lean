-- Prove2me | Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRegularOne
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRegularOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:20:08.857717+00:00
-- url     : https://prove2.me/theorems/2e2d83e5-2858-59a6-88eb-a923f2319f16
-- title:
--   Is Regular One
-- statement:
--   Definitions and structural lemmas for Is Regular One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRegularOne.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace GlobalTheory.BCen
section Abstract
variable {M V W ι : Type} [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def shift (V : Type) [AddCommGroup V] [Module ℂ V] (μ : ι → ℤ) : Module.End ℂ ((ι → ℤ) →₀ V) :=
  Finsupp.lmapDomain V ℂ fun l => l + μ
def univ (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) : Representation ℂ M ((ι → ℤ) →₀ V) where
  toFun g := shift V (deg g).toAdd ∘ₗ Finsupp.mapRange.linearMap (ρ g)
  map_one' := by ext l v; simp [shift]
  map_mul' g h := by ext l v; simp [shift, add_assoc, add_comm (deg g).toAdd]
def lau (V : Type) [AddCommGroup V] [Module ℂ V] (c : (ι → ℤ) →₀ ℂ) : Module.End ℂ ((ι → ℤ) →₀ V) :=
  c.sum fun μ w => w • shift V μ
theorem shift_univ (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (μ : ι → ℤ) (g : M) :
    shift V μ ∘ₗ univ deg ρ g = univ deg ρ g ∘ₗ shift V μ := by
  ext l v; simp [shift, univ, add_right_comm]
def lauHom (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (c : (ι → ℤ) →₀ ℂ) :
    (univ deg ρ).IntertwiningMap (univ deg ρ) where
  toLinearMap := lau V c
  isIntertwining' g := by
    refine LinearMap.ext fun y => ?_
    simp only [lau, Finsupp.sum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun μ _ => congrArg _ (LinearMap.congr_fun (shift_univ deg ρ μ g) y)
def evalLau [Fintype ι] (c : (ι → ℤ) →₀ ℂ) (u : ι → ℂˣ) : ℂ := c.sum fun μ w => w * ((∏ a, u a ^ μ a : ℂˣ) : ℂ)
def unr [Fintype ι] (deg : M →* Multiplicative (ι → ℤ)) (u : ι → ℂˣ) : M →* ℂˣ where
  toFun g := ∏ a, u a ^ (deg g).toAdd a
  map_one' := by simp
  map_mul' g h := by simp [zpow_add, Finset.prod_mul_distrib]
def part (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (τ : Representation ℂ M W) : Submodule ℂ W :=
  ⨆ φ : (univ deg ρ).IntertwiningMap τ, LinearMap.range φ.toLinearMap
def copart (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (τ : Representation ℂ M W) : Submodule ℂ W :=
  ⨅ (ψ : W →ₗ[ℂ] V) (_ : ∀ g, deg g = 1 → ψ ∘ₗ τ g = ρ g ∘ₗ ψ), LinearMap.ker ψ
variable [TopologicalSpace M] [IsTopologicalGroup M]
def IsLocProf (M : Type) [Group M] [TopologicalSpace M] : Prop :=
  ∀ U ∈ nhds (1 : M), ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ U
def IsCompactRep (ρ : Representation ℂ M V) : Prop :=
  IsSmooth ρ ∧ ∀ (v : V) (l : Module.Dual ℂ V), l ∈ smoothPart ρ.dual → ∃ C : Set M, IsCompact C ∧ ∀ g, l (ρ g v) ≠ 0 → g ∈ C
structure CuspDatum (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) : Prop where
  prof : IsLocProf M
  surj : Function.Surjective deg
  isOpen : IsOpen (deg.ker : Set M)
  index : (Subgroup.center M ⊔ deg.ker).FiniteIndex
  irr : ρ.IsIrreducible
  adm : IsAdmissible ρ
  central : ∀ z ∈ Subgroup.center M, ∃ c : ℂ, ∀ v, ρ z v = c • v
  cpt : IsCompactRep (ρ.comp deg.ker.subtype : Representation ℂ deg.ker V)
variable (M) in

structure Centre : Type 1 where

  act : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V), IsSmooth π → π.IntertwiningMap π
  nat : ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ M V) (hπ : IsSmooth π)
    (τ : Representation ℂ M W) (hτ : IsSmooth τ) (f : π.IntertwiningMap τ) (v : V), f (act π hπ v) = act τ hτ (f v)
def Centre.one : Centre M where
  act π _ := .id π
  nat _ _ _ _ _ _ := rfl
def IsBlockOp (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (c : (ι → ℤ) →₀ ℂ) (z : Centre M) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ M W) (hτ : IsSmooth τ),
    (∀ (φ : (univ deg ρ).IntertwiningMap τ) y, z.act τ hτ (φ y) = φ (lau V c y)) ∧ ∀ w ∈ copart deg ρ τ, z.act τ hτ w = 0
def IsInvariant [Fintype ι] (deg : M →* Multiplicative (ι → ℤ)) (ρ : Representation ℂ M V) (c : (ι → ℤ) →₀ ℂ) : Prop :=
  ∀ u u', Nonempty ((twist ρ (unr deg u)).Equiv (twist ρ (unr deg u'))) → evalLau c u = evalLau c u'
end Abstract
section Linear
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def degL (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] : Levi k m →* Multiplicative (α → ℤ) where
  toFun g := Multiplicative.ofAdd fun a => ord k (Matrix.GeneralLinearGroup.det (g a))
  map_one' := by ext a; simp [ord_eq_zero]
  map_mul' g h := by ext a; simp [ord_mul]
def permLevi (w : α ≃ β) (f : ∀ a, m' (w a) ≃ m a) : Levi k m' →* Levi k m :=
  MonoidHom.pi fun a => (Units.map (Matrix.reindexAlgEquiv k k (f a)).toMonoidHom).comp (Pi.evalMonoidHom (fun j => GL (m' j) k) (w a))
variable {k}
def IsCuspLevi (ρ : Representation ℂ (Levi k m) W) : Prop :=
  IsSmooth ρ ∧ ∀ (s : ℕ) (c : α → Fin s → ℕ) (f : ∀ i, (Σ j, Fin (c i j)) ≃ m i), relUnip k f ≠ ⊥ →
    Subsingleton (Jacquet ρ (relUnip k f))
def cellMap [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β] {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j) {ρ : Representation ℂ (Levi k m) V}
    {σ : Representation ℂ (Levi k m) W} (b : ρ.IntertwiningMap σ) : (cellFunctor f g ρ).IntertwiningMap (cellFunctor f g σ) :=
  smIndMap (compMap (twistMap (compMap (twistMap (jacquetMap b _ _ _) _) _) _) _)
abbrev LeviOf {t : ℕ} (x : Fin t → IrrGL k) : Type := Levi k fun a => Fin (x a).1
abbrev tens {t : ℕ} (x : Fin t → IrrGL k) := piTensor fun a => (x a).rep
abbrev degOf {t : ℕ} (x : Fin t → IrrGL k) : LeviOf x →* Multiplicative (Fin t → ℤ) := degL k fun a => Fin (x a).1
def twFam {t : ℕ} (x : Fin t → IrrGL k) (u : Fin t → ℂˣ) (a : Fin t) : IrrGL k :=
  (x a).tw (unrChar k (u a)) (isSmoothChar_of_isUnram (isUnram_unrChar k (u a)))
def Reps (Z : Multiset (IrrGL k) → ℂ) {t : ℕ} (x : Fin t → IrrGL k) (c : (Fin t → ℤ) →₀ ℂ) : Prop :=
  ∀ u, Z (Finset.univ.val.map (twFam x u)) = evalLau c u
variable (k) in

def IsRegular (n : ℕ) (Z : Multiset (IrrGL k) → ℂ) : Prop :=
  ∀ (t : ℕ) (x : Fin t → IrrGL k), (∀ a, (x a).IsCusp) → ∑ a, (x a).1 = n → ∃ c, Reps Z x c
end Linear
def CentreOp : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (Z : Multiset (IrrGL k) → ℂ),
    IsRegular k n Z → ∀ K : Subgroup (GL (Fin n) k), IsOpen (K : Set (GL (Fin n) k)) → IsCompact (K : Set (GL (Fin n) k)) →
    ∃ f : GL (Fin n) k →₀ ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)
      (s : Multiset (IrrGL k)), HasSupport π s → ∀ v ∈ fixed π K, GlobalTheory.Cong.opOf π f v = Z s • v
end GlobalTheory.BCen
end


