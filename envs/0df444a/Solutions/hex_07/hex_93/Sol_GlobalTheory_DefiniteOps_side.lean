-- Prove2me | solution 1 for GlobalTheory.DefiniteOps.side
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:01.753308+00:00
-- url     : https://prove2.me/submissions/ec24f69a-4795-49df-aff9-22ae2f3865fe

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_76.hex_f5.Thm_GlobalTheory_DefiniteOps_exists_normalFam
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_DefiniteOps_fixed_of_mem
import Theorems.hex_23.hex_97.Thm_GlobalTheory_DefiniteOps_hkF_eq
import Theorems.hex_15.hex_fd.Thm_GlobalTheory_DefiniteOps_opOf_add
import Theorems.hex_e3.hex_75.Thm_GlobalTheory_DefiniteOps_opOf_comm
import Theorems.hex_38.hex_03.Thm_GlobalTheory_DefiniteOps_opOf_single_smul
import Theorems.hex_bd.hex_71.Thm_GlobalTheory_DefiniteOps_opOf_zero
import Theorems.hex_fe.hex_10.Thm_GlobalTheory_DefiniteOps_single_mem_adj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
theorem solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsSDFrame V β Λ 1) (ok : Pl D.host.E → Prop)
    (hok : ∀ P, ok P → ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP P)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ρ : GQ V →* Module.End ℂ W)
    (hρ : ∀ γ u u', inner ℂ (ρ γ u) (ρ γ u') = inner ℂ u u') {I : Type} [Fintype I] (y : I → Bridge.Gf V)
    (hy : Bridge.IsReps (Bridge.ratF V) (levEnv V β L).J y)
    (hfin : ∀ i, Finite (Bridge.stab (Bridge.ratF V) (levEnv V β L).J (y i))) (M : HMod (Bridge.Gf V → W))
    (hM : M.Is (Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ)
      (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J y)) :
    ∃ h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ M.H,
      (∀ P, ok P → ∀ c x, M.e (h P c x) = hkF V P c (M.e x)) ∧ NormalFam ok h := by
  refine hβ.elim fun n hn => ?_
  have hn' : IsBaseFrame V β Λ 1 := (one_pow n : (1 : ℕ) ^ n = 1) ▸ hn
  refine (exists_normalFam M _ _ hM ok (opOf (rtr (fin V) W)) (opOf_zero _) (opOf_add _) (opOf_single_smul _)
    (fun P P' hP c c' F hF => opOf_comm _ P P' c c' F (fixed_of_mem V β Λ L hn' P (hok P hP) ρ F hF))
    (fun P hP d F hF => single_mem_adj V β Λ L hn' P (hok P hP) ρ hρ y hy hfin d F hF)).imp fun h hh => ?_
  exact ⟨fun P hP c x => (hh.1 P hP c x).trans (hkF_eq V P c _).symm, hh.2⟩
