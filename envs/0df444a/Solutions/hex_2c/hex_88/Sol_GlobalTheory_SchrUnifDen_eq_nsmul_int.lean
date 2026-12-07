-- Prove2me | solution 1 for GlobalTheory.SchrUnifDen.eq_nsmul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:43:23.091173+00:00
-- url     : https://prove2.me/submissions/57773483-c6e4-49d8-8e2b-6e88dd737e21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixStandardChar
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatCongruenceLevel
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrUnifDen
namespace GlobalTheory.SchrUnifDen
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (N : ℕ)
    (x : κ → FiniteAdeleRing (𝓞 F) F)
    (hx : ∀ k v, ∃ c ∈ v.adicCompletionIntegers F, x k v = (N : Fv F v) * c) :
    ∃ x' ∈ GlobalTheory.SchADecomp.intP F κ, x = N • x' := by
  choose c hc hxc using hx
  let X : κ → FiniteAdeleRing (𝓞 F) F := fun k =>
    RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) Filter.cofinite (fun v => ⟨c k v, hc k v⟩)
  have hX : ∀ k v, X k v = c k v := fun _ _ => rfl
  refine ⟨X, fun k _ v => hc k v, ?_⟩
  funext k
  apply RestrictedProduct.ext
  intro v
  show x k v = (N • X k) v
  rw [hxc k v, nsmul_eq_mul, ← hX k v]
  show _ = evalV F v ((N : FiniteAdeleRing (𝓞 F) F) * X k)
  rw [map_mul, map_natCast]
  rfl
end GlobalTheory.SchrUnifDen
