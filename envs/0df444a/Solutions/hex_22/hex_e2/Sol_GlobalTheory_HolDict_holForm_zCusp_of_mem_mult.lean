-- Prove2me | solution 1 for GlobalTheory.HolDict.holForm_zCusp_of_mem_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:49.584984+00:00
-- url     : https://prove2.me/submissions/2a2b8f5b-eba0-4a8d-9244-bcb13c1e9d10

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicTypeStatement
import Definitions.hex_46.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionCuspidalOfRapidDecayHolomorphicTypeStatement
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicity
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_CuspDecay_IsRapidDecay_bounded
import Theorems.hex_43.hex_cc.Thm_GlobalTheory_CuspDecay_isRapidDecay_of_cuspForm
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_b2.hex_d4.Thm_GlobalTheory_T_multiplicityMap_extremalVector_holomorphicType
import Theorems.hex_9c.hex_6d.Thm_GlobalTheory_T_transvectionCuspidal_of_rapidDecay_holomorphicType
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict
namespace GlobalTheory.HolDict
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (v : M.Vec), IsInfFam θ → HolShape M → WtIs M w → IsExtVec M v → ∀ (J : Set (GA D V)) (χ : GA D V → ℂ), ∀ T ∈ Mult θ M J χ, HolForm θ M w J χ (T v) ∧ ZCusp V (T v) := by
  intro hP D θ V S M w v hθ hM hw hv J χ T hT
  have h := (GlobalTheory.MultMem.mem_mult_iff D θ V S M J χ T).1 hT
  have hd := GlobalTheory.CuspDecay.isRapidDecay_of_cuspForm hP hθ (h.aut v) (h.cusp v)
  have hh := GlobalTheory.T.multiplicityMap_extremalVector_holomorphicType D θ V S M w v hθ hM hw hv J χ T h
  exact ⟨⟨(h.aut v).toIsAutFun, hd.bounded, h.lev v, hh⟩,
    GlobalTheory.T.transvectionCuspidal_of_rapidDecay_holomorphicType D θ V S M w hθ hM _ (h.aut v).toIsAutFun hh hd⟩
end GlobalTheory.HolDict
