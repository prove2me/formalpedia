-- Prove2me | solution 1 for UpperTheory.GalN.unr_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:39.821107+00:00
-- url     : https://prove2.me/submissions/c973ba87-804b-43d6-a45b-6561bfeb71c2

import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Definitions.hex_8d.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RowRepAtGN
import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
import Theorems.hex_f5.hex_82.Thm_GlobalTheory_StringDecomp_spehLoc_eq
import Theorems.hex_32.hex_45.Thm_GlobalTheory_TameLabels_spehLoc_eq
import Theorems.hex_42.hex_40.Thm_GlobalTheory_WeilDeligne_WD_unr_sum
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace UpperTheory.GalN
theorem _root_.solution {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} {w : PlE H} :
    ∀ L : List (Part A.CG), A.unr (isoLoc N A L w) → ∀ p ∈ L, 1 ≤ p.d → A.unr (A.locG p.π w)
  | [], _, _, hp, _ => absurd hp List.not_mem_nil
  | q :: L, hun, p, hp, hd => by
    have hun' : A.unr (A.lpSum (spehLoc N A q w) (isoLoc N A L w)) := hun
    have h12 := (A.unr_sum _ _).1 hun'
    rcases List.mem_cons.1 hp with rfl | hp
    · have h := h12.1
      obtain ⟨d, hd'⟩ : ∃ d, p.d = d + 1 := ⟨p.d - 1, by omega⟩
      rw [GlobalTheory.StringDecomp.spehLoc_eq, hd', List.range_succ_eq_map] at h
      exact (A.unr_tw _ _).1 ((A.unr_sum _ _).1 h).1
    · exact solution L h12.2 p hp hd
end UpperTheory.GalN
