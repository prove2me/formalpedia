-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_Dom_add__59f54a89440b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:40.473634+00:00
-- url     : https://prove2.me/submissions/ad1734e1-940f-471d-9621-51bb91bcbe8f

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r)
namespace Formalism.L2.Pj
namespace Dom
theorem _root_.solution {a b : (E →+* ℂ) × ℕ → ℕ} {n m : ℕ} (ha : Dom a n) (hb : Dom b m) : Dom (a + b) (n + m) :=
  ⟨fun τ _ _ hij => Nat.add_le_add (ha.1 τ hij) (hb.1 τ hij), ha.2.add hb.2⟩
end Dom
end Formalism.L2.Pj
