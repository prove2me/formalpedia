-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:21.398494+00:00
-- url     : https://prove2.me/submissions/8bc5b36a-4f30-4e22-9287-cdc0003d2e59

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_d3.hex_46.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_zero
import Theorems.hex_aa.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution {κ : Type} (s : Finset κ) (f : κ → D) (h : ∀ i ∈ s, MComps ε Φ N'' ℓ (f i)) :
    MComps ε Φ N'' ℓ (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => mcomps_add ε Φ N'') (mcomps_zero ε Φ N'') h
end Formalism.RepresentationBoundsCohomology.N1
