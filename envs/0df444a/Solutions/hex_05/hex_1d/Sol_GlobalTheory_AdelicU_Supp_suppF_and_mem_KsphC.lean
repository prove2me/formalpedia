-- Prove2me | solution 1 for GlobalTheory.AdelicU.Supp.suppF_and_mem_KsphC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:34.917785+00:00
-- url     : https://prove2.me/submissions/ba552ca7-a709-46ca-8344-2638b8d962eb

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_AdelicU_Supp_suppF_iff_mem_range
import Theorems.hex_4e.hex_4e.Thm_GlobalTheory_AdelicU_Supp_emb_mem_KsphC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult GlobalTheory.IdemModTwo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.AdelicU.Supp
theorem _root_.solution {ε : AF D.host.F} (h : IsPlaceIdem D v ε) (g : GA D V) :
    (SuppF V (algebraMap (AF D.host.F) (AE D) ε) g ∧ g ∈ KsphC V ∅) ↔
      g ∈ (stabLoc D.sp.cm.sig V.gram (frameLat V) v).map (emb D.sp.cm.sig V.gram v) := by
  rw [suppF_iff_mem_range V h]
  exact ⟨fun ⟨⟨x, e⟩, hk⟩ => ⟨x, (emb_mem_KsphC V x).1 (e ▸ hk), e⟩,
    fun ⟨x, hx, e⟩ => ⟨⟨x, e⟩, e ▸ (emb_mem_KsphC V x).2 hx⟩⟩
end GlobalTheory.AdelicU.Supp
