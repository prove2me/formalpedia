-- Prove2me | solution 1 for GlobalTheory.SelConj.sel_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:08.378525+00:00
-- url     : https://prove2.me/submissions/3d0ed161-07df-4565-ba30-afe66ce002ea

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
import Theorems.hex_21.hex_0c.Thm_GlobalTheory_SelConj_res_map
import Theorems.hex_0c.hex_23.Thm_GlobalTheory_SelConj_ur_map
import Theorems.hex_d7.hex_44.Thm_GlobalTheory_SelConj_bk_map
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (A : Formalism.GaloisCohomology.Places E Ω)
  (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (P : LocPrime l)
  (nb : ∀ w, w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (A.1 w)) O)
  (Sig : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))) {k : ℕ}
namespace GlobalTheory.SelConj
theorem _root_.solution (M M' : Formalism.ConjugateSelfDual.G E Ω →* Matrix (Fin k) (Fin k) O) (U : Matrix (Fin k) (Fin k) O)
    (h : ∀ g, M' g * U = U * M g) (x : H1 (WKG M)) (hx : x ∈ Br.selG A l P nb Sig M) :
    mapH1 (WKG M) (WKG M') (qMat (FractionRing O) U) continuous_of_discreteTopology
      (qMat_equiv M M' U h) x ∈ Br.selG A l P nb Sig M' := by
  refine (mem_Sel _ _ _ _ _).2 fun v => ?_
  have hv := (mem_Sel _ _ _ _ _).1 hx v
  refine (res_map (WKG M) (WKG M') (qMat (FractionRing O) U) continuous_of_discreteTopology
    (qMat_equiv M M' U h) (Dec (F := E) (A.1 v)).subtype continuous_subtype_val x).symm ▸ ?_
  unfold Formalism.GaloisCohomology.bkCond at hv ⊢
  split_ifs at hv ⊢ with h1 h2
  · unfold Br.LlG at hv ⊢
    split_ifs at hv ⊢ with h3
    · exact bk_map (nb v h3) P _ _ _ _ U (fun g => h g) _ _ _ hv
    · trivial
  · trivial
  · exact ur_map _ _ _ _ _ _ _ hv
end GlobalTheory.SelConj
