-- Prove2me | solution 1 for GlobalTheory.SummandJumps.local_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:44.511991+00:00
-- url     : https://prove2.me/submissions/bf344dfe-48a0-4444-81fe-4941d1136f7c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisBasicTheoremsProofStatement
import Definitions.hex_81.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAddStatement
import Definitions.hex_07.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJumpStatement
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumpsStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensionalStatement
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
import Theorems.hex_c7.hex_4e.Thm_GlobalTheory_SummandJumps_matRep_apply
import Theorems.hex_8f.hex_5a.Thm_GlobalTheory_SummandJumps_dual_equivariant
import Theorems.hex_13.hex_67.Thm_GlobalTheory_SummandJumps_pairing_twist
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_SummandJumps_twist_dual_apply
import Theorems.hex_21.hex_30.Thm_GlobalTheory_SummandJumps_charRep_one_apply
import Theorems.hex_1b.hex_f9.Thm_GlobalTheory_SummandJumps_exists_block
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineSubrepresentation_fontaineFormalism_iff
import Theorems.hex_69.hex_9f.Thm_GlobalTheory_RegularRing_fontaineFormalism
import Theorems.hex_be.hex_5b.Thm_GlobalTheory_T_cyc_zpow_crys_dR_jump_alt
import Theorems.hex_a3.hex_43.Thm_GlobalTheory_T_directSum_deRham_crystalline_jumps_add
import Theorems.hex_0c.hex_6a.Thm_GlobalTheory_T_fontaineBcrisBasicTheorems_proof
import Theorems.hex_bc.hex_fc.Thm_GlobalTheory_T_galois_representation_hom_finite_dimensional
import Theorems.hex_f9.hex_5e.Thm_GlobalTheory_T_negCycPowerBlock_crys_deRham_jumps
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_TwistCrys_isCrys_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SummandJumps
namespace GlobalTheory.SummandJumps
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : LocTied l P AI)
    (K LL : FinExt l) (hs : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = Module.finrank ℚ_[l] ↥K.1)
    {n r t : ℕ} (M : ↥(GK K) →* Matrix (Fin n) (Fin n) ↥LL.1)
    (W T : ↥(GK K) →* Matrix (Fin r) (Fin r) ↥LL.1)
    (e : (Fin n → ↥LL.1) ≃ₗ[↥LL.1] ((Fin r → ↥LL.1) × (Fin t → ↥LL.1)))
    (he : ∀ g u, e ((M g).mulVec u) = ((W g).mulVec (e u).1, fun c : Fin t =>
      (((cycLL (P.PD K) ↥LL.1 g)⁻¹ ^ (c : ℕ) : (↥LL.1)ˣ) : ↥LL.1) * (e u).2 c))
    (hTW : ∀ g, T g = ((cycLL (P.PD K) ↥LL.1 g : (↥LL.1)ˣ) : ↥LL.1) • (W g⁻¹).transpose) :
    (IsCrys (P.PD K) (matRep M) → IsCrys (P.PD K) (matRep W) ∧ IsCrys (P.PD K) (matRep T)) ∧
    (IsDR (P.PD K) (matRep M) → IsDR (P.PD K) (matRep W) ∧ IsDR (P.PD K) (matRep T) ∧
      ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ),
        multV (P.PD K) (matRep W) τ a =
          multV (P.PD K) (matRep M) τ a - (if 0 ≤ a ∧ a < (t : ℤ) then 1 else 0) ∧
        multV (P.PD K) (matRep T) τ a = multV (P.PD K) (matRep W) τ (-a - 1)) := by
  obtain ⟨Z, hZ⟩ := exists_block t (cycLL (P.PD K) ↥LL.1)
  obtain ⟨-, -, zm⟩ := GlobalTheory.T.negCycPowerBlock_crys_deRham_jumps l P AI hT K LL t Z hZ
  obtain ⟨sd, sc, sm⟩ := GlobalTheory.T.directSum_deRham_crystalline_jumps_add l P AI hT K LL _ (matRep M) _ (matRep W) _ Z e
    (fun g v => by
      rw [matRep_apply, he, matRep_apply]
      exact Prod.ext rfl (funext fun c => (hZ g _ c).symm))
  constructor
  · intro hM
    have hW := (sc.1 hM).1
    refine ⟨hW, ?_⟩
    have h := (GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.fontaineFormalism_iff l P).1
      (GlobalTheory.RegularRing.fontaineFormalism GlobalTheory.T.fontaineBcrisBasicTheorems_proof l P AI ⟨hT⟩) K LL
    have hq := h.2.2.2.2.1
    have ht := h.2.2.2.2.2.2.1
    have hd := h.2.2.2.2.2.2.2.1
    have hD : IsCrys (P.PD K) (matRep (dualM W)) :=
      hq _ (matRep W).dual _ (matRep (dualM W)) _ (dual_equivariant W)
        (LinearEquiv.surjective _) (hd _ _ hW)
    exact GlobalTheory.TwistCrys.isCrys_twist (P.PD K) ht hq (matRep (dualM W)) (matRep T)
      (WeaklyAdmissibleFiltrations.charRep (cycLL (P.PD K) ↥LL.1 ^ (1 : ℤ)))
      (fun g => ((cycLL (P.PD K) ↥LL.1 g : (↥LL.1)ˣ) : ↥LL.1)) LinearMap.id 1 rfl
      (charRep_one_apply _) (twist_dual_apply W T _ hTW) (GlobalTheory.T.cyc_zpow_crys_dR_jump_alt l P AI hT K LL 1).1 hD
  · intro hM
    have hW := (sd.1 hM).1
    obtain ⟨td, tm⟩ := GlobalTheory.T.galois_representation_hom_finite_dimensional l P AI hT K LL _ (matRep W) _ (matRep T)
      _ 1 (LinearEquiv.bijective _) (pairing_twist W T _ hTW) hW
    refine ⟨hW, td, fun τ a => ⟨?_, ?_⟩⟩
    · rw [sm τ a, zm τ a, add_sub_cancel_right]
    · have h1 := tm τ (-a - 1) hs
      rwa [show -(-a - 1) - 1 = a by ring] at h1
end GlobalTheory.SummandJumps
