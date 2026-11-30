-- Prove2me | Definitions.hex_62.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:37.073653+00:00
-- url     : https://prove2.me/theorems/62502c13-9865-57eb-bbfc-0ab274a2185f
-- title:
--   Fn Def E
-- statement:
--   Definitions and structural lemmas for Fn Def E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefE.lean

import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_49.hex_76.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmTieDef
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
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
section FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end FD
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
end Gen
section Core
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps CompSplitPfB
variable {D : D7} {Tc : Core D} (hL : LawsCore Tc) (j : ℕ)
variable {j} in

def CompOf (cm : ∀ σ : Tc.Q.c.F →+* ℂ, (Tc.U j σ).Comp → Comp (Tc.Q.Xo j) Tc.Q.c) : Prop :=
  ∀ (σ : Tc.Q.c.F →+* ℂ) (k : (Tc.U j σ).Comp) (x : ((Tc.U j σ).X k).dom) (q : PrimeSpectrum (CAt σ)),
    cspB_lift ((Tc.U j σ).un k x).x ((Tc.U j σ).un k x).x_over q ∈
      ((cm σ k : Comp (Tc.Q.Xo j) Tc.Q.c) : Set ((Tc.Q.Xo j).XF Tc.Q.c))
def ptAt (hj : InR D j) (hA : AllTest (Tc.Q.Xo j) Tc.Q.c) (hB : ∀ σ, GoodEmb Tc.Q.c σ → BCEx (Tc.Q.Xo j) Tc.Q.c σ)
    (h : GenFrEx (Tc.Q.Xo j) Tc.Q.c) (hb : CBaseEx (Tc.Q.Xo j) Tc.Q.c h) (Z : Comp (Tc.Q.Xo j) Tc.Q.c)
    (P : Om Z →+* ℂ) (sg : Tc.Q.c.F →+* ℂ) (hP : sgOf P = sg) : SupPtAt j (goodOf Tc.Q.c sg) :=
  hP ▸ nrmTieDefPt hL j hj hA hB h hb Z P
def FrDense (hj : InR D j) (hA : AllTest (Tc.Q.Xo j) Tc.Q.c)
    (hB : ∀ σ, GoodEmb Tc.Q.c σ → BCEx (Tc.Q.Xo j) Tc.Q.c σ) (h : GenFrEx (Tc.Q.Xo j) Tc.Q.c)
    (hb : CBaseEx (Tc.Q.Xo j) Tc.Q.c h) (cm : ∀ σ : Tc.Q.c.F →+* ℂ, (Tc.U j σ).Comp → Comp (Tc.Q.Xo j) Tc.Q.c) :
    Prop :=
  ∀ (sg : Tc.Q.c.F →+* ℂ) (Z : Comp (Tc.Q.Xo j) Tc.Q.c) (k : (Tc.U j (goodOf Tc.Q.c sg)).Comp),
    cm _ k = Z → ∀ x ∈ ((Tc.U j (goodOf Tc.Q.c sg)).X k).dom,
      x ∈ closure {x' | x' ∈ ((Tc.U j (goodOf Tc.Q.c sg)).X k).dom ∧
        ∃ (P : Om Z →+* ℂ) (hP : sgOf P = sg) (x0 : Frame ((Tc.U j (goodOf Tc.Q.c sg)).X k).Ψ D.R.r)
          (hx0 : x0 ∈ ((Tc.U j (goodOf Tc.Q.c sg)).X k).dom),
          ptAt hL j hj hA hB h hb Z P sg hP = ⟨k, ⟨x0, hx0⟩⟩ ∧
          ∃ γ ∈ ((Tc.U j (goodOf Tc.Q.c sg)).X k).Γ, lact γ x0 ∈ ((Tc.U j (goodOf Tc.Q.c sg)).X k).dom ∧
            ∃ b ∈ Bor ((Tc.U j (goodOf Tc.Q.c sg)).X k).Ψ D.R.r, x' = rmul (lact γ x0) b}
end Core
end Formalism.L2.Pj


