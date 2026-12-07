-- Prove2me | solution 1 for GlobalTheory.TwistLinModel.linearModel_at_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T05:25:04.004773+00:00
-- url     : https://prove2.me/submissions/141cd11f-bbdc-44ee-8e6b-9ee4fcf30869

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_84.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlaceStatement
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorPureTensorCoefficientSplitsTrivialPlacStatement
import Definitions.hex_4c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalTwistDatumRenumberRowsColumnsStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsChartsAtTwistPlacesChainStatement
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepVectorLocalPureTensor
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOne
import Definitions.hex_3b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceMatrixCoordinateOnHalf
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuum
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TameLiftResidueCharacterIsTameNotUnramified
import Definitions.hex_7d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceTwistSchwartzBruhat
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_AdTh_VecFock_isCartanInv_cart
import Theorems.hex_68.hex_f8.Thm_GlobalTheory_Chain_InnerSteps_theta_pureTensorO
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_FockFiniteHeis_pureTensorO_lin
import Theorems.hex_58.hex_19.Thm_GlobalTheory_FockFiniteHeis_pureTensorO_zero
import Theorems.hex_43.hex_ec.Thm_GlobalTheory_OrientedHeis_om_fin_pureTensorO
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_OrientedHeis_theta_zero
import Theorems.hex_db.hex_99.Thm_GlobalTheory_PlaceCoord_isCoord_mapCo
import Theorems.hex_01.hex_d1.Thm_GlobalTheory_StepVec_stepVecLocal
import Theorems.hex_a5.hex_47.Thm_GlobalTheory_T_exists_charts_at_twist_places_chain
import Theorems.hex_3b.hex_80.Thm_GlobalTheory_T_exists_linearMap_vary_pureTensor_factor_split_place
import Theorems.hex_2f.hex_b0.Thm_GlobalTheory_T_fockVector_pureTensor_coefficient_splits_trivial_place
import Theorems.hex_49.hex_6a.Thm_GlobalTheory_T_local_twist_datum_renumber_rows_columns
import Theorems.hex_13.hex_50.Thm_GlobalTheory_TwistLinModel_detAt_exists
import Theorems.hex_3d.hex_5b.Thm_GlobalTheory_TwistLinModel_mem_GfC_of_gAt
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_TwistLinModel_placeModel_isometry_borel
import Theorems.hex_76.hex_99.Thm_GlobalTheory_TwistLinModel_splitFac_coe
import Theorems.hex_d8.hex_f9.Thm_GlobalTheory_TwistLinModel_triv_eq_ofLocal
import Theorems.hex_34.hex_39.Thm_GlobalTheory_tameLift_isTame_not_isUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (IsBase IsPure IsBaseOff StepVecLocal onHalf mapCo ipO wAt idem FinPl Place)
theorem solution : ∀ D : D7, ForStepQ D fun c w k s s' p => ∀ PP ∈ w.Q, ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (φ : SplitProj D v), IsProjAt φ PP → ∀ ι ι', IsChart s k φ ι → IsChart s' (k + 1) φ ι' → ∀ μS μT ξl : (Fv D.host.F v)ˣ →* ℂˣ, (∀ (x : (AE D)ˣ) (y : (Fv D.host.F v)ˣ), (∃ e, IsIdemOf φ e ∧ (1 - e) * (x : AE D) = 1 - e ∧ rdA φ (x : AE D) = y) → μS y = Circle.toUnits (c.chS (k + 1) x)) → (∀ (x : (AE D)ˣ) (y : (Fv D.host.F v)ˣ), (∃ e, IsIdemOf φ e ∧ (1 - e) * (x : AE D) = 1 - e ∧ rdA φ (x : AE D) = y) → μT y = Circle.toUnits (c.chT (k + 1) x)) → LiftsChar φ PP ξl (w.ξ PP) → ∀ P m X, IsCovolOne (ratL s'.V s.V) m X → ∃ (hW : ∀ g h, ∀ u ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)), GlobalTheory.ParHecke.omTwo μS μT g h u ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v))) (hΦ : datum ξl⁻¹ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v))) (T : GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)) →ₗ[ℂ] (WO s.V s'.V → ℂ)), T ⟨_, hΦ⟩ = p.pt P ∧ (∀ u, IsThetaFunO c.ψ s.V s'.V (T u)) ∧ (∀ g h (u : GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v))), p.ω (ι g, ι' h) (T u) = T ⟨_, hW g h u u.2⟩) ∧ ∀ [MeasurableSpace (Fv D.host.F v)] [BorelSpace (Fv D.host.F v)] (ν : Measure (Fv D.host.F v)), GlobalTheory.SplitWeil.IsUnitVol ν → ∀ x : GA D s.V, gAt s.V (.inl v) x = 1 → ∃ C : ℂ, ∀ u u' : GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)), ∫ z in X, p.ω (x, 1) (T u) z * conj (T u' z) ∂m = C * GlobalTheory.SplitWeil.ip ν u.1 u'.1 := by
  classical
  intro D hgap c w hw k hk s s' hs hs' p hp PP hPP v φ hφ ι ι' hι hι' μS μT ξl hμS hμT hξl P m X hX
  have hs0 := hs
  obtain ⟨hr, hsL, hsf⟩ := hs
  obtain ⟨hr', hsL', hsf'⟩ := hs'
  have hψ : IsStdChar D c.ψ (-1) := hw.com.std
  have hθ : IsInfFam c.θ := hw.com.inf
  obtain ⟨f₀, hvec⟩ := hp.vec
  have hbase : IsBase c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) s.Λ s'.Λ f₀ :=
    ⟨fun τ => GlobalTheory.AdTh.VecFock.isCartanInv_cart s.M τ, fun τ => GlobalTheory.AdTh.VecFock.isCartanInv_cart s'.M τ,
      hsf.selfDual, hsf'.selfDual, hvec.1⟩
  have hLP : s.L.P = LevelP.ofLocal (fun _ => ⊥) (fun _ => 1) := by
    rw [hsL]; exact GlobalTheory.TwistLinModel.triv_eq_ofLocal _ _
  have hPg : s.L.Pg = w.Pg := by rw [hsL]; rfl
  have hLr : s.L.r = D.R.r := by rw [hsL]; rfl
  have hdisj : Disjoint s.L.Pg w.Q := hPg ▸ hw.disj
  have ht : s.V.rank + D.R.t = s'.V.rank := by
    have h1 : s.V.rank = D.R.rankY k := hsf.rank
    have h2 : s'.V.rank = D.R.rankY (k + 1) := hsf'.rank
    rw [h1, h2]; show D.R.r + k * D.R.t + D.R.t = D.R.r + (k + 1) * D.R.t; ring
  obtain ⟨⟨x, hxoff, hxloc⟩, hxall⟩ := GlobalTheory.StepVec.stepVecLocal D c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) s.Λ s'.Λ s.β s'.β
    s.L (w.chi (k + 1)) w.Q w.ξ f₀ p.f m X D.R.t ht _ _ hLP hbase hX hsf.frame hsf'.frame hdisj hvec
  have hxpure := hxall x ⟨hxoff, hxloc⟩

  obtain ⟨e, he⟩ := ((GlobalTheory.T.exists_charts_at_twist_places_chain D c w hw k hk.le s hs0 PP hPP).2 v φ hφ).1

  obtain ⟨ε, hε, hιy⟩ := hι
  obtain ⟨ε', hε', hιy'⟩ := hι'
  have hre := GlobalTheory.T.local_twist_datum_renumber_rows_columns D v D.R.r s.V.rank s'.V.rank (Blocks k D.R.t) (Blocks (k + 1) D.R.t) ε ε' hε hε'

  have htame : GlobalTheory.SplitWeil.IsTame ξl⁻¹ := by
    have h := (GlobalTheory.tameLift_isTame_not_isUnram D v φ PP (w.ξ PP) hφ (hw.ne PP hPP) ξl hξl).1
    intro y hy; rw [MonoidHom.inv_apply, h y hy, inv_one]
  have hlift : LiftsChar φ PP ξl⁻¹ (w.ξ PP)⁻¹ := by
    intro u k' hu; rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hξl u k' hu]
  have hΦ : datum ξl⁻¹ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)) :=
    (hre.1 ξl⁻¹).2 htame

  obtain ⟨R, hR⟩ : ∃ R : GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)) →ₗ[ℂ]
      GlobalTheory.SplitWeil.SB (Matrix (Fin s'.V.rank) (Fin s.V.rank) (Fv D.host.F v)),
      ∀ u z, (R u).1 z = u.1 (z.submatrix ε' ε) :=
    ⟨{ toFun := fun u => ⟨fun z => u.1 (z.submatrix ε' ε), (hre.2.1 u.1).1 u.2⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩

  have hth := (hxloc v φ e he ξl⁻¹).2 PP hPP hφ hlift
  obtain ⟨⟨Tm, hTm⟩, hall⟩ := hth
  have hxv : x (.inl v) = Tm (onHalf φ s.V s'.V (frCo φ s.β) (frCo φ s'.β) e (R ⟨_, hΦ⟩).1) := by
    rw [hall Tm hTm, hLr, (hre.1 ξl⁻¹).1]; congr 2; funext z; rw [hR]
  obtain ⟨T₀, hT₀Φ, hT₀pure, hT₀act⟩ := GlobalTheory.T.exists_linearMap_vary_pureTensor_factor_split_place D c.ψ c.θ s.V s'.V (c.chS (k + 1)) (c.chT (k + 1)) p.ω (cart s.M) (cart s'.M)
    s.Λ s'.Λ f₀ m X hp.weil hθ hbase hX x p.f hxpure v φ e he (frCo φ s.β) (frCo φ s'.β) (R ⟨_, hΦ⟩) Tm hTm hxv
  have hT₀θ : ∀ u, IsThetaFunO c.ψ s.V s'.V (T₀ u) := fun u => by
    obtain ⟨x', -, -, hx'⟩ := hT₀pure u; exact hx'.2.1
  have hW : ∀ g h, ∀ u ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)),
      GlobalTheory.ParHecke.omTwo μS μT g h u ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin D.R.r ⊕ Blocks (k + 1) D.R.t) (Fin D.R.r ⊕ Blocks k D.R.t) (Fv D.host.F v)) :=
    fun g h u hu => (hre.2.2.1 μS μT g h u).1 hu
  refine ⟨hW, hΦ,
    { toFun := fun u => pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R u)) P
      map_add' := fun u u' => ?_
      map_smul' := fun a u => ?_ }, ?_, fun u => ?_, fun g h u => ?_, ?_⟩
  · simp only [map_add]
    have := GlobalTheory.FockFiniteHeis.pureTensorO_lin c.ψ c.θ s.V s'.V hψ hθ (cart s.M) (onb s.M) (cart s'.M) (onb s'.M) 1
      (hT₀θ (R u)) (hT₀θ (R u')) P
    simpa using this
  · simp only [map_smul, RingHom.id_apply]
    have h := GlobalTheory.FockFiniteHeis.pureTensorO_lin c.ψ c.θ s.V s'.V hψ hθ (cart s.M) (onb s.M) (cart s'.M) (onb s'.M) a
      (hT₀θ (R u)) GlobalTheory.OrientedHeis.theta_zero P
    rwa [add_zero, GlobalTheory.FockFiniteHeis.pureTensorO_zero c.ψ c.θ s.V s'.V hψ hθ, add_zero] at h
  · show pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R ⟨_, hΦ⟩)) P = p.pt P
    rw [hT₀Φ]; rfl
  · exact GlobalTheory.Chain.InnerSteps.theta_pureTensorO hψ hθ (cart s.M) (onb s.M) (cart s'.M) (onb s'.M) (hT₀θ _) P
  · show p.ω (ι g, ι' h) (pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R u)) P) =
      pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R ⟨_, hW g h u u.2⟩)) P
    have hg := (hιy g).1
    have hh := (hιy' h).1
    rw [GlobalTheory.OrientedHeis.om_fin_pureTensorO c.ψ s.V s'.V (c.chS (k + 1)) (c.chT (k + 1)) p.ω hp.weil c.θ hθ (ι g)
      (GlobalTheory.TwistLinModel.mem_GfC_of_gAt φ he s.V (ι g) hg) (ι' h) (GlobalTheory.TwistLinModel.mem_GfC_of_gAt φ he s'.V (ι' h) hh)
      (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R u)) P (hT₀θ _)]
    obtain ⟨a, hda, ha1, ha2⟩ := GlobalTheory.TwistLinModel.detAt_exists φ he s.V (frCo φ s.β) (ι g)
    obtain ⟨b, hdb, hb1, hb2⟩ := GlobalTheory.TwistLinModel.detAt_exists φ he s'.V (frCo φ s'.β) (ι' h)
    have hra := (hre.2.2.1 μS μT g h u.1).2 (grpCo φ s.V (frCo φ s.β) (ι g)) (grpCo φ s'.V (frCo φ s'.β) (ι' h))
      (hιy g).2 (hιy' h).2
    have hmuT := hμT a _ ⟨e, he, ha1, ha2⟩
    have hmuS := hμS b _ ⟨e, he, hb1, hb2⟩
    obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = (((μT (Matrix.GeneralLinearGroup.det (grpCo φ s.V (frCo φ s.β) (ι g))))⁻¹ *
      μS (Matrix.GeneralLinearGroup.det (grpCo φ s'.V (frCo φ s'.β) (ι' h))) : ℂˣ) : ℂ) := ⟨_, rfl⟩
    have hcc0 : cc ≠ 0 := by rw [hcc]; exact Units.ne_zero _
    rw [← hcc] at hra
    have hlin : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.linOm v (grpCo φ s.V (frCo φ s.β) (ι g)) (grpCo φ s'.V (frCo φ s'.β) (ι' h)) (R u).1 ∈
        GlobalTheory.SplitWeil.SB (Matrix (Fin s'.V.rank) (Fin s.V.rank) (Fv D.host.F v)) := by
      have e1 : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.linOm v (grpCo φ s.V (frCo φ s.β) (ι g)) (grpCo φ s'.V (frCo φ s'.β) (ι' h)) (R u).1 =
          cc⁻¹ • (R ⟨_, hW g h u u.2⟩).1 := by
        funext z
        have := congrFun hra z
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [hR]; dsimp only; rw [this, ← mul_assoc, inv_mul_cancel₀ hcc0, one_mul]
        congr 1; funext z'; rw [hR]
      rw [e1]; exact Submodule.smul_mem _ _ (R _).2
    have hact := hT₀act (ι g) (ι' h) hg hh a b hda hdb (R u) ⟨_, hlin⟩ rfl
    rw [hact]
    have hRu : R ⟨_, hW g h u u.2⟩ = cc • (⟨_, hlin⟩ : GlobalTheory.SplitWeil.SB (Matrix (Fin s'.V.rank) (Fin s.V.rank) (Fv D.host.F v))) := by
      apply Subtype.ext; funext z
      have := congrFun hra z
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hR]; dsimp only; rw [this]
      congr 1; congr 1; funext z'; rw [hR]
    have hsf : ((splitFacO (c.chS (k + 1)) (c.chT (k + 1)) a b : Circle) : ℂ) = cc := by
      rw [hcc, hmuT, hmuS]; exact GlobalTheory.TwistLinModel.splitFac_coe _ _ _ _
    have hfin : T₀ (R ⟨_, hW g h u u.2⟩) = cc • T₀ ⟨_, hlin⟩ := (congrArg T₀ hRu).trans (T₀.map_smul cc _)
    have hfin2 := (congrArg (fun z : ℂ => z • T₀ ⟨_, hlin⟩) hsf).trans hfin.symm
    exact congrArg (fun f => pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) f P) hfin2
  · intro inst1 inst2 ν hν g hg1
    have hri := hre.2.2.2 ν hν.1
    obtain ⟨C₁, hC₁⟩ := GlobalTheory.T.fockVector_pureTensor_coefficient_splits_trivial_place D c.ψ c.θ s.V s'.V (c.chS (k + 1)) (c.chT (k + 1)) p.ω (cart s.M) (cart s'.M) s.Λ s'.Λ f₀
      m X hp.weil hθ hbase hX (onb s.M) (onb s'.M) x hxoff.1 v P g hg1
    have hco := (GlobalTheory.PlaceCoord.isCoord_mapCo D s.V s'.V s.Λ s'.Λ hsf.selfDual hsf'.selfDual v φ e he (frCo φ s.β) (frCo φ s'.β)).1
    have hI := GlobalTheory.TwistLinModel.placeModel_isometry_borel D c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) s.Λ s'.Λ f₀ m X
      hbase hX v e he.1 s'.V.rank s.V.rank (mapCo φ s.V s'.V (frCo φ s.β) (frCo φ s'.β)) hco Tm hTm (inst := inst1) (hbor := inst2) ν hν.1
    have hv0 := hI.1
    have hvtop := hI.2.1
    have hiso := hI.2.2
    have hvol : (ENNReal.toReal (GlobalTheory.SplitWeil.volM ν (Fin s'.V.rank) (Fin s.V.rank)
        (mapCo φ s.V s'.V (frCo φ s.β) (frCo φ s'.β) '' {t | t ∈ latO s.V s'.V s.Λ s'.Λ (fun _ => True) ∧ IsHalf e t})) : ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_ne_zero.mpr ⟨hv0, hvtop⟩)
    refine ⟨C₁ / (ENNReal.toReal (GlobalTheory.SplitWeil.volM ν (Fin s'.V.rank) (Fin s.V.rank)
        (mapCo φ s.V s'.V (frCo φ s.β) (frCo φ s'.β) '' {t | t ∈ latO s.V s'.V s.Λ s'.Λ (fun _ => True) ∧ IsHalf e t})) : ℂ),
      fun u u' => ?_⟩
    have hx₁ := (hT₀pure (R u)).choose_spec
    have hx₂ := (hT₀pure (R u')).choose_spec
    have key := hC₁ _ _ (T₀ (R u)) (T₀ (R u')) hx₁.1 hx₂.1 hx₁.2.2 hx₂.2.2
    have hx₁v := hx₁.2.1
    have hx₂v := hx₂.2.1
    have h3 := hiso (R u).1 (R u).2 (R u').1 (R u').2
    have h4 := hri u.1 u'.1
    have e1 : (fun z : Matrix (Fin s'.V.rank) (Fin s.V.rank) (Fv D.host.F v) => u.1 (z.submatrix ε' ε)) = (R u).1 := by
      funext z; rw [hR]
    have e2 : (fun z : Matrix (Fin s'.V.rank) (Fin s.V.rank) (Fv D.host.F v) => u'.1 (z.submatrix ε' ε)) = (R u').1 := by
      funext z; rw [hR]
    rw [e1, e2] at h4
    change ipO m X (p.ω (g, 1) (pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R u)) P))
      (pureTensorO c.ψ c.θ s.V s'.V (cart s.M) (cart s'.M) (onb s.M) (onb s'.M) (T₀ (R u')) P) = _
    rw [key, hx₁v, hx₂v]
    rw [← h4, ← h3, ← mul_assoc, div_mul_cancel₀ C₁ hvol]
    rfl
