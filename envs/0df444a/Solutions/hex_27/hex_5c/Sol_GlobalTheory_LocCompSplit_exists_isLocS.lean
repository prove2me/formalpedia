-- Prove2me | solution 1 for GlobalTheory.LocCompSplit.exists_isLocS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:43:58.984194+00:00
-- url     : https://prove2.me/submissions/55e96118-336b-4379-93dc-debee217597f

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplEquiv
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompletionEquivUnique
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
import Definitions.hex_1a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfSupportedAtSplit
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteOfLocEqOne
import Definitions.hex_1e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongOfLoc
import Definitions.hex_f1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceProjMemIntegersOfIntegral
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongInvMul
import Definitions.hex_5f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactOpenCongr
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongruenceLeOpenSubgroupGL
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedNatCastAdicCompletionLeOne
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfLevel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_LocCompSplit_isIrreducible_comp_of_surjective
import Theorems.hex_65.hex_c5.Thm_GlobalTheory_LocCompSplit_exists_local
import Theorems.hex_00.hex_26.Thm_GlobalTheory_LocCompSplit_gl_map_symm_map
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_SplitComplHomeo_exists_complEquiv
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_SplitEmb_exists_hom_trivOutside_loc
import Theorems.hex_ce.hex_97.Thm_GlobalTheory_SplitLocEq_eq_of_trivOutside_of_loc_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LocCompSplit
theorem _root_.solution {n : ℕ} (π : NG.AutRep L n) (s : SplitPlace L) : ∃ σ, IsLocS π.S s σ := by
  obtain ⟨e, he1, he2⟩ := GlobalTheory.SplitEmb.exists_hom_trivOutside_loc L n s
  obtain ⟨i, hi, hi', hiL⟩ := GlobalTheory.SplitComplHomeo.exists_complEquiv L s
  obtain ⟨σ₀, T, hTi, hTm, hTe⟩ := exists_local π s e he1 he2
  let ψ : GL (Fin n) (s.w.adicCompletion L) →* GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)) :=
    Matrix.GeneralLinearGroup.map i.symm.toRingHom
  have hψc : Continuous ψ := Continuous.units_map _ (continuous_id.matrix_map hi')
  have hψs : Function.Surjective ψ := fun g => ⟨Matrix.GeneralLinearGroup.map i.toRingHom g, gl_map_symm_map i g⟩
  let σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)) :=
    ⟨σ₀.V, σ₀.ρ.comp ψ, fun v => (σ₀.smooth v).preimage hψc, isIrreducible_comp_of_surjective σ₀.ρ ψ hψs σ₀.irr⟩
  refine ⟨σ, i, T, hi, hiL, hTi, hTm, fun x hx a => ?_⟩
  show T (σ₀.ρ (ψ (Matrix.GeneralLinearGroup.map i.toRingHom (s.loc n x))) a) = _
  rw [gl_map_symm_map i, hTe, GlobalTheory.SplitLocEq.eq_of_trivOutside_of_loc_eq L n s _ _ (he1 _) hx (he2 _)]
end GlobalTheory.LocCompSplit
