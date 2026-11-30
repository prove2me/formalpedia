-- Prove2me | Definitions.hex_77.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefB
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_FnDefB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:07.692668+00:00
-- url     : https://prove2.me/theorems/77476fb9-d224-5d4c-91d7-f6fb37ef7de0
-- title:
--   Fn Def B
-- statement:
--   Definitions and structural lemmas for Fn Def B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefB.lean

import Definitions.hex_fa.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CBaseYPDef
import Definitions.hex_91.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
open Classical in

def toGoodR (c : Coeff l) (σ : c.F →+* ℂ) : ℂ →+* ℂ := if GoodEmb c σ then RingHom.id ℂ else starRingEnd ℂ
theorem toGoodR_apply (c : Coeff l) (σ : c.F →+* ℂ) (x : c.F) : toGoodR c σ (σ x) = goodOf c σ x := by
  unfold toGoodR goodOf
  split_ifs <;> rfl
def toGood (c : Coeff l) (σ : c.F →+* ℂ) : CAt σ →ₐ[c.F] CAt (goodOf c σ) :=
  { (toGoodR c σ : ℂ →+* ℂ) with commutes' := fun x => toGoodR_apply c σ x }
variable (Xo c) in

def LetId (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (xR : ℝ) : Prop :=
  ∀ (σ : c.F →+* ℂ), GoodEmb c σ → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n →
    ∀ (k : (U σ).Comp) (x : Frame ((U σ).X k).Ψ r), x ∈ ((U σ).X k).dom →
      ∏ i, |letNrm (U σ) xR k x i|⁻¹ ^ ex Dw a n i =
        lieFac Dw xR a * ∏ τ, ∏ j : Fin r,
          ‖dmin ((U σ).X k).Gm x τ j.succ / dmin ((U σ).X k).Gm x τ j.castSucc‖ ^ (-(laU (U σ) a n k τ j : ℝ) / 2)
end Formalism.L2.Pj


