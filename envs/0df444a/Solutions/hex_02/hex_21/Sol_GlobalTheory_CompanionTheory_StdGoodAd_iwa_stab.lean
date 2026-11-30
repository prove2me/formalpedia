-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.iwa_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:23.59021+00:00
-- url     : https://prove2.me/submissions/a9d4163e-fec2-44d7-8b74-e6d0235cbb41

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_fin_iff
import Theorems.hex_e0.hex_30.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_val
import Theorems.hex_43.hex_db.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_inv_val
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_symm_re
import Theorems.hex_ab.hex_91.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_mem_kGL
import Theorems.hex_63.hex_07.Thm_GlobalTheory_CompanionTheory_StdGoodAd_exists_equiv_first
import Theorems.hex_7f.hex_90.Thm_GroundTheory_Automorphic_Reduction_exists_adelicBorel_mul_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution (s : Set ι) : Iwa (stab 𝔸[K] s) ((adStd K).kGL ι) := by
  intro g
  obtain ⟨n, e, he⟩ := exists_equiv_first s
  obtain ⟨b, hb, κ, hκ, hg⟩ := exists_adelicBorel_mul_maxCompact (K := K) (re 𝔸[K] e g)
  refine ⟨re 𝔸[K] e.symm b, fun r hr c hc => ⟨?_, ?_⟩, re 𝔸[K] e.symm κ,
    re_mem_kGL _ e.symm (mem_kGL_fin_iff.2 hκ), ?_⟩
  · rw [re_val]
    exact hb (he r c hr hc)
  · rw [re_inv_val]
    exact (adelicBorel.inv_mem hb) (he r c hr hc)
  · rw [← map_mul, ← hg, re_symm_re]
end GlobalTheory.CompanionTheory.StdGoodAd
