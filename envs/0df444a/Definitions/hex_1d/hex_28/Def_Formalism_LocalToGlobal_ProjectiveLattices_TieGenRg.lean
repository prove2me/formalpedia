-- Prove2me | Definitions.hex_1d.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenRg
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_TieGenRg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:11.91536+00:00
-- url     : https://prove2.me/theorems/1d28d34a-0408-4dfd-b2b4-cd33cf849da2
-- title:
--   Tie Gen Rg
-- statement:
--   Definitions and structural lemmas for Tie Gen Rg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGenRg.lean

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {D : D7} {T : Top D} {j : ℕ}
  {d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z)}
  {Z : Comp (T.Q.Xo j) T.Q.c} {X : ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E D.R.r}
def RatRg (R : RdData1 d Z X) (x : Frame X.Ψ D.R.r) (P : Om Z →+* ℂ) : Prop :=
  ∀ G ∈ R.WE, ∀ f (hf : f ∈ R.Rg) g (hg : g ∈ R.Rg), f ∈ AG Z G → g ∈ AG Z G → g ≠ 0 →
    R.rd ⟨f, hf⟩ x = P (ratio (Ω := Om Z) f g) * R.rd ⟨g, hg⟩ x
def genRg (R : RdData1 d Z X) : Set (Frame X.Ψ D.R.r) :=
  {x | x ∈ X.dom ∧ ∃ P ∈ PT (Ω := Om Z) T.σ₀, RatRg R x P}
open Classical in

def ptRg (R : RdData1 d Z X) (hne : Nonempty (Om Z →+* ℂ)) (x : Frame X.Ψ D.R.r) : Om Z →+* ℂ :=
  if hx : x ∈ genRg R then hx.2.choose else hne.some
end Formalism.L2.Pj


