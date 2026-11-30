-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.term_atPt_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:56:15.656211+00:00
-- url     : https://prove2.me/submissions/014e271d-787e-4191-9da7-dfec8d9af434

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.L2.SG.TermDef
theorem _root_.solution {u u' : D.what₂.Word} (hfin : TermsAtFinite D u u') (hsig : (VS D).SigOK)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (hrows : IsRowReps D F0 what₂) (w : Point D.host.E (D.R.rS + 1)) :
    {t : Term D u u' F0 what₂ | t.atPt w}.Finite := by
  have hfin' : ∀ Λ : {Λ // Λ ∈ what₂},
      {c : TermsOf D u' F0 Λ.1 | AtPt Λ.1 (lf D F0) (PD D Λ.1 (lf D F0) u') c w}.Finite :=
    fun Λ => hfin hsig F0 Λ.1 (hrows.1 Λ.1 Λ.2) w
  refine (Set.finite_iUnion fun Λ : {Λ // Λ ∈ what₂} =>
    (hfin' Λ).image (fun c => (⟨Λ.1, Λ.2, c⟩ : Term D u u' F0 what₂))).subset ?_
  rintro ⟨l, m, c⟩ ht
  exact Set.mem_iUnion.2 ⟨⟨l, m⟩, c, ht, rfl⟩
end Formalism.L2.SG.TermDef
