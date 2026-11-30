-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_rule_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:31.205667+00:00
-- url     : https://prove2.me/submissions/0e92406b-ca44-407c-b72a-8f396bc6e85e

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Theorems.hex_77.hex_ca.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_rule_natural
import Theorems.hex_60.hex_90.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_rule_bor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {g : Rul Xo c} (hg : g ∈ sec Xo c a n) :
    cspB_rule Xo c C hC * g ∈ sec Xo c a n := by
  have hg' : _ ∧ _ := hg
  obtain ⟨hgN, hgW⟩ := hg'
  show _ ∧ _
  refine ⟨?_, ?_⟩
  · intro p q φ y z hyz
    show cspB_rule Xo c C hC q z * g q z = φ (cspB_rule Xo c C hC p y * g p y)
    rw [map_mul, ← cspB_rule_natural C hC p q φ y z hyz, ← hgN p q φ y z hyz]
  · intro p t y y' hb
    show cspB_rule Xo c C hC p y' * g p y' = wchar (ex Dw a n) t * (cspB_rule Xo c C hC p y * g p y)
    rw [cspB_rule_bor C hC p t y y' hb, hgW p t y y' hb]
    ring
end Formalism.L2.Pj.CompSplitPfB
