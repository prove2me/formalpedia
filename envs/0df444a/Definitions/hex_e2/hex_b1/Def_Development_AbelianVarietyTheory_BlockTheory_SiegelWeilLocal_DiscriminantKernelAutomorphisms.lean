-- Prove2me | Definitions.hex_e2.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DiscriminantKernelAutomorphisms
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DiscriminantKernelAutomorphisms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:44:39.962057+00:00
-- url     : https://prove2.me/theorems/e2b102b9-f388-4c8f-8d37-da5d538def1f
-- title:
--   Discriminant Kernel Automorphisms
-- statement:
--   Definitions and structural lemmas for Discriminant Kernel Automorphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DiscriminantKernelAutomorphisms.lean

import Mathlib
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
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
open scoped Classical
namespace GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section AnyLat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def autGrp (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) : Subgroup (V ≃ₗ[K] V) where
  carrier := Formalism.ThetaLiftIndependence.autL h M
  one_mem' := ⟨(Formalism.HermitianLatticesTheory.isom h).one_mem, by ext x; simp [Formalism.HermitianLatticesTheory.gmap]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(Formalism.HermitianLatticesTheory.isom h).mul_mem ha hb, ?_⟩
    have e : Formalism.HermitianLatticesTheory.gmap (a * b) M = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b M) := by
      unfold Formalism.HermitianLatticesTheory.gmap
      rw [← Submodule.map_comp]
      rfl
    rw [e, hb', ha']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(Formalism.HermitianLatticesTheory.isom h).inv_mem ha, ?_⟩
    have e : Formalism.HermitianLatticesTheory.gmap a⁻¹ (Formalism.HermitianLatticesTheory.gmap a M) = M := by
      unfold Formalism.HermitianLatticesTheory.gmap
      rw [← Submodule.map_comp]
      have : (((a⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V).restrictScalars (𝓞 K)) ∘ₗ
          ((a : V →ₗ[K] V).restrictScalars (𝓞 K)) = LinearMap.id := by
        ext x
        exact a.symm_apply_apply x
      rw [this, Submodule.map_id]
    rwa [ha'] at e
def discKerAt (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) (P : Ideal (𝓞 K)) : Set (V ≃ₗ[K] V) :=
  {γ | γ ∈ Formalism.HermitianLatticesTheory.isom h ∧
    Formalism.HermitianLatticesTheory.gmap γ (Formalism.HermitianLatticesTheory.loc (K := K) P M) = Formalism.HermitianLatticesTheory.loc (K := K) P M ∧
    ∀ x ∈ Formalism.HermitianLatticesTheory.loc (K := K) P (Formalism.HermitianLatticesTheory.dual h M), γ x - x ∈ Formalism.HermitianLatticesTheory.loc (K := K) P M}
end AnyLat
section Row
variable (D : D7)
def sumMap {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) :
    ((D.sp.X 0).V × D.host.E) →ₗ[D.host.E] (VS D).V :=
  (D.sp.iXY 0).coprod (LinearMap.toSpanSingleton D.host.E (VS D).V F0.z)
def latL {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) :
    Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E) :=
  (Lsub Λ (lf D F0)).comap ((sumMap D F0).restrictScalars (𝓞 D.host.E))
abbrev flagPairDefinitePartLattice {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) :
    Submodule (𝓞 D.host.E) (D.sp.X 0).V :=
  L0X D Λ (lf D F0)
def massFlagLatticeZero {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) : ℝ :=
  Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (flagPairDefinitePartLattice D F0 Λ)
def stabPairAt {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) (P : Ideal (𝓞 D.host.E)) :
    Set ((D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) :=
  {γ | γ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT ∧
    Formalism.HermitianLatticesTheory.gmap (γ.prodCongr (LinearEquiv.refl D.host.E D.host.E))
              (Formalism.HermitianLatticesTheory.loc (K := D.host.E) P (latL D F0 Λ)) =
      Formalism.HermitianLatticesTheory.loc (K := D.host.E) P (latL D F0 Λ)}
def HidaSetting (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D) : Prop :=
  F0.e = D.sp.hypE ∧ F0.z = D.zmOf u ∧ (Tu D u).Prime ∧ SplitsCompletely (E := D.host.E) (Tu D u) ∧
    IsRowLat D F0 Λ
end Row
def RowMasses : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D),
    HidaSetting D u F0 Λ →
      (∀ s : Finset (LatV D), IsRowReps D F0 s →
        massRows D F0 s = massS D D.R.k * (((Tu D u : ℕ) : ℝ) ^ D.R.k - 1) ^ D.R.f ∧
        massFlagLatticeZero D F0 Λ = massRows D F0 s / (((Tu D u : ℕ) : ℝ) - 1) ^ D.R.f) ∧
      massFlagLatticeZero D F0 Λ = massS D D.R.k * (∑ i ∈ Finset.range D.R.k, ((Tu D u : ℕ) : ℝ) ^ i) ^ D.R.f ∧
      massS D D.R.k * NT D u ^ (D.R.k - 1) ≤ massFlagLatticeZero D F0 Λ
def RowRepsExist : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D),
    HidaSetting D u F0 Λ → ∃ s : Finset (LatV D), IsRowReps D F0 s
def KernelIsStabiliser : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D),
    HidaSetting D u F0 Λ → ∀ P : Ideal (𝓞 D.host.E), P.IsMaximal →
      discKerAt (D.sp.X 0).hT (flagPairDefinitePartLattice D F0 Λ) P = stabPairAt D F0 Λ P
def DiamondQuotient : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D),
    HidaSetting D u F0 Λ →
      omegaF D.host.F (Tu D u) = D.R.f ∧
      (∀ P : Ideal (𝓞 D.host.E), P.IsMaximal → ((Tu D u : ℕ) : 𝓞 D.host.E) ∈ P →
        Nonempty ((𝓞 D.host.F ⧸ P.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))) ≃+* ZMod (Tu D u)) ∧
        ∃ χ : autGrp (D.sp.X 0).hT (Formalism.HermitianLatticesTheory.loc (K := D.host.E) P (flagPairDefinitePartLattice D F0 Λ)) →*
            (𝓞 D.host.F ⧸ P.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)))ˣ,
          Function.Surjective χ ∧
          ∀ γ, χ γ = 1 ↔ γ.1 ∈ discKerAt (D.sp.X 0).hT (flagPairDefinitePartLattice D F0 Λ) P) ∧
      levelIdx (D.sp.X 0).hT (flagPairDefinitePartLattice D F0 Λ) (Tu D u ^ D.R.f) = (Tu D u - 1) ^ D.R.f
def RowMassesFull : Prop :=
  KernelIsStabiliser ∧ DiamondQuotient ∧ RowRepsExist ∧ RowMasses
example (T : ℝ) (hT : T ≠ 1) (k f : ℕ) :
    (T ^ k - 1) ^ f / (T - 1) ^ f = (∑ i ∈ Finset.range k, T ^ i) ^ f := by
  rw [← div_pow, geom_sum_eq hT]
end GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms
end


