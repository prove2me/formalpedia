-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_sm_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:36:27.341968+00:00
-- url     : https://prove2.me/submissions/65fac06b-50cf-45ff-a189-a76bef270b76

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (S : Subring A) (τ : A →+* A) (hτ : ∀ s ∈ S, τ s ∈ S) (c : A) (hc : τ c = c)
    {N : Matrix n n A} (hN : WacSm S c N) : WacSm S c (cT τ N) := by
  intro i j
  obtain ⟨s, hs, e⟩ := hN j i
  refine ⟨τ s, hτ s hs, ?_⟩
  show τ (N j i) = _
  rw [e, map_mul, hc]
end Formalism.MainNotions.Gaps.CC.WA
