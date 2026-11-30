-- Prove2me | Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
-- name    : CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:20.565179+00:00
-- url     : https://prove2.me/theorems/fdc416ac-352e-53d3-9272-acb89bd9655a
-- title:
--   Complementary
-- statement:
--   Definitions and structural lemmas for Complementary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/Complementary.lean

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_a5.hex_a0.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_PropsCos
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
namespace CompanionTheory.RgGu.NR
section N
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def DerEquiv : Prop :=
  ∀ (ψ : AddChar k Circle) (n j : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V),
    Nonempty ((GlobalTheory.BZMir.deriv k ψ j π).Equiv (GlobalTheory.BZMir.derRep k ψ (show n + (j + 1) = n + j + 1 from rfl) π))
def DerFin : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n j : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V), IsSmooth π → π.IsIrreducible →
    HasFiniteLength (GlobalTheory.BZMir.deriv k ψ j π)
end N
section Forms
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def HasSesq (π : Representation ℂ G V) : Prop :=
  ∃ B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ, B ≠ 0 ∧ ∀ g v w, B (π g v) (π g w) = B v w
def ConjEquiv (π : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∃ φ : V →ₛₗ[starRingEnd ℂ] W, Function.Bijective φ ∧ ∀ g v, φ (π g v) = σ g (φ v)
structure IsFamily (K₀ : Subgroup G) (F : ℝ → Representation ℂ G V) : Prop where
  const : ∀ s, ∀ x ∈ K₀, F s x = F 0 x
  expo : ∀ (g : G) (v : V), ∃ (m : ℕ) (r : Fin m → ℝ) (u : Fin m → V),
    ∀ s, F s g v = ∑ i, ((Real.exp (r i * s) : ℝ) : ℂ) • u i
end Forms
def Signature : Prop :=
  ∀ (I W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ι : I → I) (T : ℝ → I → Module.End ℂ W),
    (∀ (i : I) (w : W) (l : Module.Dual ℂ W), Continuous fun s => l (T s i w)) →
    (∀ s, 0 ≤ s → ∀ U : Submodule ℂ W, (∀ i, ∀ w ∈ U, T s i w ∈ U) → U = ⊥ ∨ U = ⊤) →
    (∀ s, 0 ≤ s → ∃ B : W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ, B ≠ 0 ∧ (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      ∀ i v w, B (T s i v) w = B v (T s (ι i) w)) →
    (∃ B : W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ, (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧ (∀ v, v ≠ 0 → 0 < (B v v).re) ∧
      ∀ i v w, B (T 0 i v) w = B v (T 0 (ι i) w)) →
    Function.Surjective ι →
    ∀ s, 0 ≤ s → ∀ B : W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ, B ≠ 0 → (∀ v w, B w v = starRingEnd ℂ (B v w)) →
      (∀ i v w, B (T s i v) w = B v (T s (ι i) w)) →
      (∀ v, v ≠ 0 → 0 < (B v v).re) ∨ ∀ v, v ≠ 0 → (B v v).re < 0
def Complementary : Prop :=
  ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (K₀ : Subgroup G), IsOpen (K₀ : Set G) → IsCompact (K₀ : Set G) → ∀ F : ℝ → Representation ℂ G V, IsFamily K₀ F →
    (∀ s, 0 ≤ s → IsAdmissible (F s) ∧ IsSmooth (F s) ∧ (F s).IsIrreducible ∧ HasSesq (F s)) →
    IsUnitarisable (F 0) → ∀ s, 0 ≤ s → IsUnitarisable (F s)
section R
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def chi (d : ℕ) (s : ℝ) : Levi k (fun _ : Fin 2 => Fin d) →* ℂˣ :=
  ((detChar (Fin d) (absPow k (-(s : ℂ)))).comp (Pi.evalMonoidHom (fun _ : Fin 2 => GL (Fin d) k) 0)) *
    ((detChar (Fin d) (absPow k (s : ℂ))).comp (Pi.evalMonoidHom (fun _ : Fin 2 => GL (Fin d) k) 1))
theorem sum_two (d : ℕ) : ∑ _a : Fin 2, d = d + d := by simp [two_mul]
def blk2 (d : ℕ) : (Σ _ : Fin 2, Fin d) ≃ Fin (d + d) := stdBlocks (fun _ : Fin 2 => d) (sum_two d)
def Compact : Prop :=
  ∀ (d : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (Levi k fun _ : Fin 2 => Fin d) W),
    ∃ (K₀ : Subgroup (GL (Fin (d + d)) k)) (F : ℝ → Representation ℂ (GL (Fin (d + d)) k) (IndSp (blk2 d) τ)),
      IsOpen (K₀ : Set (GL (Fin (d + d)) k)) ∧ IsCompact (K₀ : Set (GL (Fin (d + d)) k)) ∧ IsFamily K₀ F ∧
        ∀ s, Nonempty ((F s).Equiv (parInd (blk2 d) (twist τ (chi k d s))))
def Bound : Prop :=
  ∀ (d : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (τ : Representation ℂ (Levi k fun _ : Fin 2 => Fin d) W), IsSmooth τ →
    IsAdmissible (parInd (blk2 d) τ) → IsUnitarisable (parInd (blk2 d) τ) → ∀ (t : kˣ) (c : ℂ), nabs k t ≤ 1 →
      (∀ w, τ ![Matrix.GeneralLinearGroup.scalar (Fin d) t, 1] w = c • w) →
        ‖c‖ * nabs k t ^ (((d * d : ℕ) : ℝ) / 2) ≤ 1
def ConjProd : Prop :=
  ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (X Y : Fin h → Type) [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a))
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (Y a)), (∀ a, ConjEquiv (π a) (σ a)) →
      ConjEquiv (multiProd (stdBlocks d hd) π) (multiProd (stdBlocks d hd) σ)
def ConjDual : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V), IsSmooth ρ →
    ρ.IsIrreducible → IsUnitarisable ρ → ∀ s : ℝ,
      ConjEquiv (twist ρ (detChar (Fin n) (absPow k (s : ℂ)))) (twist (contra ρ) (detChar (Fin n) (absPow k (s : ℂ))))
def Herm : Prop :=
  ∀ (x : IrrGL k), IsUnitarisable x.rep → ∀ (s : ℝ) (N : ℕ) (hd : ∑ a, (![x.nu (-(s : ℂ)), x.nu (s : ℂ)] a).1 = N),
    (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] hd).IsIrreducible → HasSesq (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] hd)
def ProdModel : Prop :=
  ∀ (x : IrrGL k) (s : ℝ) (hd : ∑ a, (![x.nu (-(s : ℂ)), x.nu (s : ℂ)] a).1 = x.1 + x.1),
    Nonempty ((prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] hd).Equiv
      (parInd (blk2 x.1) (twist (piTensor fun _ : Fin 2 => x.rep) (chi k x.1 s))))
def CuspUnit : Prop := ∀ y : IrrGL k, y.IsCusp → ∃ (ρ : IrrGL k) (z : ℝ), ρ.IsCusp ∧ IsUnitarisable ρ.rep ∧ y = ρ.nu z
def SomeRed : Prop :=
  ∀ (x : IrrGL k), x.IsCusp → IsUnitarisable x.rep →
    ∃ s : ℝ, 0 ≤ s ∧ ∀ (N : ℕ) (hd : ∑ a, (![x.nu (-(s : ℂ)), x.nu (s : ℂ)] a).1 = N),
      ¬ (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] hd).IsIrreducible
def RedCl : Prop :=
  ∀ (y : IrrGL k), y.IsCusp → ∀ (N : ℕ) (hd : ∑ a, (![y, y.nu 1] a).1 = N), ¬ (prodIrr ![y, y.nu 1] hd).IsIrreducible
end R
end CompanionTheory.RgGu.NR
end


