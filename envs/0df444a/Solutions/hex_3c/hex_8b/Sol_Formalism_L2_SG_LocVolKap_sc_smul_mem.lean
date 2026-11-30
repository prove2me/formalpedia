-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.sc_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:58:01.282052+00:00
-- url     : https://prove2.me/submissions/fe08c7be-2657-4d2c-a51a-6dc0a7de4552

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_c1.hex_a7.Thm_Formalism_L2_SG_LocVolKap_smul_eq_sc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution {n : ℕ} (Λ : Set (Fin n → E)) (d : Fv F v) (hd : d ∈ v.adicCompletionIntegers F)
    (y : Fin n → Fv F v ⊗[F] E) (hy : y ∈ latLoc (E := E) v Λ) :
    sc (E := E) v d • y ∈ latLoc (E := E) v Λ := by
  have h := Submodule.smul_mem (latLoc (E := E) v Λ) (⟨d, hd⟩ : v.adicCompletionIntegers F) hy
  rwa [smul_eq_sc] at h
end Formalism.L2.SG.LocVolKap
