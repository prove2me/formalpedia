-- Prove2me | solution 1 for GlobalTheory.SummandJumps.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:15:31.700883+00:00
-- url     : https://prove2.me/submissions/6577a3ae-f5c7-4533-a959-92571c565e16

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
import Theorems.hex_d9.hex_18.Thm_GlobalTheory_SummandJumps_exists_decomp_twist
import Theorems.hex_87.hex_b7.Thm_GlobalTheory_SummandJumps_twist_dual_map
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_SummandJumps_local_core
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_97.hex_f5.Thm_GlobalTheory_CycBridge_locChi_epsU
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_28.hex_3d.Thm_GlobalTheory_splits_of_conjugates_mem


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
set_option maxHeartbeats 800000
namespace GlobalTheory.SummandJumps
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), LocTied (D.nd.l i) (D.loc (D.nd.l i)) (D.locA (D.nd.l i)) → ∀ (LL' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).LL.1 ≤ LL'.1) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i), (∃ e, GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.IsDecomp (t := D.R.t) (r π) (ρ π) (D.nd.chi i) e) → (IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rTwO D.nd i r π)))) → IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (WpO D.nd i ρ π)))) ∧ IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (T2O D.nd i ρ π))))) ∧ (IsDR (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rTwO D.nd i r π)))) → IsDR (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (WpO D.nd i ρ π)))) ∧ IsDR (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (T2O D.nd i ρ π)))) ∧ ∀ (τ' : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥LL'.1) (a : ℤ), multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (WpO D.nd i ρ π)))) τ' a = multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rTwO D.nd i r π)))) τ' a - (if 0 ≤ a ∧ a < (D.R.t : ℤ) then 1 else 0) ∧ multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (T2O D.nd i ρ π)))) τ' a = multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (WpO D.nd i ρ π)))) τ' (-a - 1)) := by
  intro D i w hw hT LL' h r ρ π hd
  let ψ : D.nd.O i →+* ↥LL'.1 :=
    (IntermediateField.inclusion h).toRingHom.comp (D.nbr i w hw).toLL
  have hψ : Function.Injective ψ :=
    (IntermediateField.inclusion_injective h).comp (Br.toLL_inj (D.nbr i w hw))
  let j : Br.G D.nbr i w hw →* GE D.nd := (decS D.nd w).comp (Br.iota D.nbr i w hw)
  have hloc : ∀ {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (g : Br.G D.nbr i w hw),
      mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw M) g =
        (M (j g)).map ψ := fun M g => rfl
  have hε : ∀ g, ψ (epsU D.nd i (j g) : (D.nd.O i)ˣ) =
      ((cycLL (Br.PD D.loc D.nbr i w hw) ↥LL'.1 g : (↥LL'.1)ˣ) : ↥LL'.1) := by
    intro g
    have h1 := congrArg (fun u : (Br.LL D.nbr i w hw)ˣ =>
      IntermediateField.inclusion h (u : Br.LL D.nbr i w hw))
      (GlobalTheory.CycBridge.locChi_epsU D i w hw g)
    exact h1.trans ((IntermediateField.inclusion h).commutes _)
  have hε' : ∀ g, Units.map (ψ : D.nd.O i →* ↥LL'.1) (epsU D.nd i (j g)) =
      cycLL (Br.PD D.loc D.nbr i w hw) ↥LL'.1 g := fun g => Units.ext (hε g)
  have key : ∀ c : ℕ, c < D.R.t →
      D.nd.chi i (c + 1) * (D.nd.chi i 1)⁻¹ = epsU D.nd i ^ (-(c : ℤ)) := by
    intro c hc
    rw [D.nd.chi_def i (c + 1) (by omega) hc, mul_inv_cancel_comm]
    push_cast
    rw [add_sub_cancel_right]
    rfl
  obtain ⟨e', he'⟩ := exists_decomp_twist ψ hψ (r π) (ρ π) (D.nd.chi i) (epsU D.nd i) key hd
  have hs : Nat.card (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥LL'.1) =
      Module.finrank ℚ_[D.nd.l i] ↥(D.nbr i w hw).Kw.1 := by
    have := (D.nbr i w hw).Kw.2
    have := LL'.2
    have h2 := (GlobalTheory.splits_of_conjugates_mem _ (D.nbr i w hw).Kw LL'
      (fun τ x => h ((D.nbr i w hw).LL_split τ x)) (Fintype.ofFinite _)).2
    rw [← h2]
    exact @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)
  refine local_core _ _ _ hT (D.nbr i w hw).Kw LL' hs _ _ _ e' (fun g u => ?_) (fun g => ?_)
  · have h1 := he' (j g) u
    rw [hε'] at h1
    have a1 := hloc (rTwO D.nd i r π) g
    have a2 := hloc (WpO D.nd i ρ π) g
    exact (congrArg (fun N => e' (Matrix.mulVec N u)) a1).trans (h1.trans
      (Prod.ext (congrArg (fun N => Matrix.mulVec N (e' u).1) a2.symm) rfl))
  · have h1 := twist_dual_map ψ (WpO D.nd i ρ π) (epsU D.nd i) (j g)
    rw [hε', ← map_inv j] at h1
    exact (hloc (T2O D.nd i ρ π) g).trans h1
end GlobalTheory.SummandJumps
