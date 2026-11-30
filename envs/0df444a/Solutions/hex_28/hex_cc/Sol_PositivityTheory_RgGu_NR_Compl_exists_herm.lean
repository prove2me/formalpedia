-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.Compl.exists_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:22.407741+00:00
-- url     : https://prove2.me/submissions/a482db21-d50c-4dbf-b0e0-802aa06078e7

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e2.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SesquilinearFlipConj
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComplementaryOf
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_12.hex_bd.Thm_UpperTheory_Reformulated_B_SesquilinearFlipConj_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.Compl
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.RgGu.NR.Compl
theorem _root_.solution {ρ : Representation ℂ G V} (h : HasSesq ρ) :
    ∃ B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ, B ≠ 0 ∧ (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      ∀ g v w, B (ρ g v) (ρ g w) = B v w :=
  _root_.UpperTheory.Reformulated.B.SesquilinearFlipConj.main h
end PositivityTheory.RgGu.NR.Compl
