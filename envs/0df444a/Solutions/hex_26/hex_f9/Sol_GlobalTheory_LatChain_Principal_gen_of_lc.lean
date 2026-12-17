-- Prove2me | solution 1 for GlobalTheory.LatChain.Principal.gen_of_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:12.783303+00:00
-- url     : https://prove2.me/submissions/55f9bc13-7692-494a-bcbf-c86cf8a9ed47

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_7c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupEffectiveCartierCoverStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctions
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.Principal
variable {K K' : Type} [Field K] [Field K'] {R : Subring K} {R' : Subring K'} {σ τ : Type} [Fintype σ] [Fintype τ]
namespace GlobalTheory.LatChain.Principal
theorem _root_.solution {f : σ → K} {g : τ → K} {η : K} (h : Gen R g η) (hf : ∀ s, Lc R g (f s))
    (hg : ∀ t, Lc R f (g t)) : Gen R f η := by
  obtain ⟨h0, h1, β, hβ, hη⟩ := h
  refine ⟨h0, fun s => ?_, ?_⟩
  · obtain ⟨α, hα, e⟩ := hf s
    rw [e, Finset.sum_div]
    exact sum_mem fun t _ => by rw [mul_div_assoc]; exact R.mul_mem (hα t) (h1 t)
  · choose γ hγ e using hg
    refine ⟨fun s => ∑ t, β t * γ t s, fun s => sum_mem fun t _ => R.mul_mem (hβ t) (hγ t s), ?_⟩
    rw [hη]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
end GlobalTheory.LatChain.Principal
