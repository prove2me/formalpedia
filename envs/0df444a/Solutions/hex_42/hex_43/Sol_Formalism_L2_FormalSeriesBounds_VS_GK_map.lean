-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.GK.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:55:39.29341+00:00
-- url     : https://prove2.me/submissions/d9042d0c-ad29-4a8b-ad0c-d51e7fe37cf5

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_b4.hex_71.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
namespace GK
theorem _root_.solution {φ : Pt C 1 dd} (hφ : IsEndo Y φ) {lam : WVO (IS I0) → C}
    (hl : ∀ w, linAct φ (eW Y p w) = lam w • eW Y p w) {κ : WVO (IS I0) → C} (h : GK Y p κ) :
    GK Y p (lam * κ) := by
  have h2 : GImg V (AA Y p) (VP.mapAt φ (EK Y p κ)) := by
    first
      | exact GImg.map (cc_AA Y p) hφ h
      | exact GImg.map hφ (cc_AA Y p) h
      | exact GImg.map hφ h
  rw [EK_map Y p hφ hl] at h2
  exact h2
end GK
end Formalism.L2.FormalSeriesBounds.VS
