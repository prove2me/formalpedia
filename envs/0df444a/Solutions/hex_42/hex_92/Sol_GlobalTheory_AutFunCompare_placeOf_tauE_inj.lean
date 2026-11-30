-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.placeOf_tauE_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:15.486641+00:00
-- url     : https://prove2.me/submissions/7dec886b-11c1-4570-9b10-6eee96287644

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_8d.hex_e7.Thm_GlobalTheory_AutFunCompare_emb_cc
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_7c.hex_da.Thm_Formalism_L2_Geo_mem_Psi_iff_mul_cc_notMem
import Theorems.hex_ef.hex_03.Thm_GlobalTheory_AutFunCompare_eq_or_conj_of_placeOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution {τ τ' : D.what₂.Tau} (h : placeOf D.host.F (tauE D τ) = placeOf D.host.F (tauE D τ')) :
    τ = τ' := by
  rcases eq_or_conj_of_placeOf D.sp.cm h with e | e
  · exact D.eTau.injective (Subtype.ext ((factEmb D.R D.host).1.1 e))
  · have := (factEmb D.R D.host).1.1 (e.trans (emb_cc _).symm)
    exact absurd (this ▸ (D.eTau τ).2) ((Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem _).1 (D.eTau τ').2)
end GlobalTheory.AutFunCompare
