-- Prove2me | Definitions.hex_8e.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:41:45.905917+00:00
-- url     : https://prove2.me/theorems/8e629cfb-b832-4f14-b05f-20c7edaa0413
-- title:
--   Statement
-- statement:
--   Definitions and structural lemmas for Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/Statement.lean

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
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
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable (D : D7)
def HfS (T : Tor D) (N N' : ℕ) : Sesq (VC D N N') :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun z w => Hf D T z w)
    (by intro a b c; simp only [Hf, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div])
    (by intro c a b; simp only [Hf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_div_assoc', Finset.mul_sum]; simp only [Finset.mul_sum, mul_assoc])
    (by intro a b c; simp only [Hf, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, add_div])
    (by intro c a b; simp only [Hf, Pi.smul_apply, smul_eq_mul, map_mul]
        rw [mul_div_assoc', Finset.mul_sum]; simp only [Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => by ring)
def Bridge : Prop :=
  ∀ (D : D7) (T : Tor D) (N N' : ℕ),
    IsHerm (HfS D T N N') ∧
    (∀ (x : VC D N N') (G : VC D N N' → ℂ), U D T x G = opU (HfS D T N N') x G) ∧
    (∀ (La₁ La₂ : AddSubgroup (VC D N N')) (G : VC D N N' → ℂ),
      Iop D T La₁ La₂ G = inter (HfS D T N N') (al D T) La₁ La₂ G) ∧
    (∀ La' : AddSubgroup (VC D N N'), ThSp D T La' ⊆ (fixedBy (HfS D T N N') (al D T) La' : Set _)) ∧
    ∀ La' : AddSubgroup (VC D N N'), Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt T La' → IsSemiChar (HfS D T N N') La' (al D T)
abbrev Pair (N N' : ℕ) : Type :=
  Submodule (𝓞 D.host.E) (Fin N → D.host.E) × Submodule (𝓞 D.host.E) (Fin N' → D.host.E)
def HalvesRec : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 →
    ∀ (N N' : ℕ) (L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L₀ L₀' →
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E), SplitP D P →
    ∀ s : Finset (Pair D N N'), (∀ q ∈ s, admitted D N N' q.1 q.2 ∧ EqOff D P q.1 L₀ ∧ EqOff D P q.2 L₀') →
      ∃ (A B : AddSubgroup (VC D N N')) (φ : A → Matrix (Fin N') (Fin N) (EP D P)),
        IsSemiChar (HfS D (tor0 D cc δ) N N') A (al D (tor0 D cc δ)) ∧
        IsSemiChar (HfS D (tor0 D cc δ) N N') B (al D (tor0 D cc δ)) ∧
        GoodLat (HfS D (tor0 D cc δ) N N') (al D (tor0 D cc δ)) A B (La D (tor0 D cc δ) L₀ L₀') ∧
        ∀ q ∈ s, GoodLat (HfS D (tor0 D cc δ) N N') (al D (tor0 D cc δ)) A B (La D (tor0 D cc δ) q.1 q.2) ∧
          relIdx (La D (tor0 D cc δ) L₀ L₀') (La D (tor0 D cc δ) q.1 q.2) ≠ 0 ∧
          (∀ a : A, (a : VC D N N') ∈ La D (tor0 D cc δ) q.1 q.2 ↔ φ a ∈ (YP D P q.1 q.2 : Set _)) ∧
          volP (YP D P L₀ L₀') (YP D P q.1 q.2) = volA A (La D (tor0 D cc δ) L₀ L₀') (La D (tor0 D cc δ) q.1 q.2)
def ModelXiNZ : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 →
    ∀ (N N' : ℕ) (L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L₀ L₀' →
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E), SplitP D P →
    ∀ th ∈ Th D (tor0 D cc δ) L₀ L₀',
    ∃ Xi : (Matrix (Fin N') (Fin N) (EP D P) → ℂ) →ₗ[ℂ] (VC D N N' → ℂ),
      Xi (Set.indicator (YP D P L₀ L₀' : Set (Matrix (Fin N') (Fin N) (EP D P))) 1) = th ∧
      ∀ L L', admitted D N N' L L' → EqOff D P L L₀ → EqOff D P L' L₀' →
        Iop D (tor0 D cc δ) (La D (tor0 D cc δ) L₀ L₀') (La D (tor0 D cc δ) L L') th =
          fun z => (((Real.sqrt (volP (YP D P L₀ L₀') (YP D P L L')))⁻¹ : ℝ) : ℂ) *
            Xi (Set.indicator (YP D P L L' : Set (Matrix (Fin N') (Fin N) (EP D P))) 1) z
def DiscrNZ : Prop := ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → discr (lamOf D cc 1) ≠ 0
end Formalism.L2.PairingIndexBounds.Rec


