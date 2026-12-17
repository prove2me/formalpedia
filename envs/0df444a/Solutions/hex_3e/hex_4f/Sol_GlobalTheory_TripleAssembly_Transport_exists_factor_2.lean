-- Prove2me | solution 2 for GlobalTheory.TripleAssembly.Transport.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:17:01.824512+00:00
-- url     : https://prove2.me/submissions/a8c04538-75bf-44bd-9d99-04a0db8a0407

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformDarbouxModelLinearInjective
import Definitions.hex_2e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartz
import Definitions.hex_e7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilFactorizationStatement
import Definitions.hex_76.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaResidue
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_A6x2_exists_factor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_58.hex_37.Thm_Formalism_FourierDecayAlt_P_S3x4_exists_factor
import Theorems.hex_82.hex_77.Thm_Formalism_IndefR_Links_exists_factor
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_PlaceDiv_exists_factor
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_RealWeil_exists_factor
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_39.hex_33.Thm_GlobalTheory_SplitFrame_exists_factor
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_VacuumCharacter_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.Transport
theorem _root_.solution {V Q P : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup P] [Module ℂ P] (T : V →ₗ[ℂ] Q) (S : Submodule ℂ V) (hT : ∀ Φ ∈ S, T Φ = 0 → Φ = 0)
    (pD : V →ₗ[ℂ] P) : ∃ q : Q →ₗ[ℂ] P, ∀ Ψ ∈ S, q (T Ψ) = pD Ψ := by
  have hinj : Function.Injective (T.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx; exact Subtype.ext (hT x x.2 hx)
  let e := LinearEquiv.ofInjective (T.domRestrict S) hinj
  obtain ⟨q, hq⟩ := LinearMap.exists_extend ((pD.domRestrict S).comp e.symm.toLinearMap)
  refine ⟨q, fun Ψ hΨ => ?_⟩
  have h1 := LinearMap.congr_fun hq (e ⟨Ψ, hΨ⟩)
  simpa [e] using h1
