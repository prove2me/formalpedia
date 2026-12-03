-- Prove2me | solution 1 for Formalism.L2.G.Model.dualWeyl_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:03.507262+00:00
-- url     : https://prove2.me/submissions/ec2c0bf0-44e8-4e39-99a2-abf8b228fc6a

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_70.hex_1f.Thm_Formalism_L2_G_Model_bidet_mem_prod
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (r n : ℕ) (ν ν' : Fin n → ℕ) (hν : Antitone ν)
    (hν' : Antitone ν') : dualWeyl R r n (ν + ν') ≤ ProdSpan R r n ν ν' := by
  obtain ⟨b, hb, h2⟩ := sSBasis R r n (ν + ν')
  rw [← hb.2.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨-, -, K, sz, hsz, I, hshape, -, hbm⟩ := h2 i
  show b i ∈ ProdSpan R r n ν ν'
  rw [hbm]
  exact bidet_mem_prod R r n K sz hsz I ν ν' hν hν' hshape
end Formalism.L2.G.Model
