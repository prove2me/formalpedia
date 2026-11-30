-- Prove2me | Definitions.hex_33.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_RatRgOfSecRat
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_RatRgOfSecRat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:44:21.82192+00:00
-- url     : https://prove2.me/theorems/33a75de2-dadb-54ae-9301-26993b46aa61
-- title:
--   Rat Rg Of Sec Rat
-- statement:
--   Definitions and structural lemmas for Rat Rg Of Sec Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RatRgOfSecRat.lean

import Definitions.hex_1d.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenRg
import Definitions.hex_c1.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenR
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
import Definitions.hex_91.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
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
variable {D : D7} {T : Top D}
def SecRat (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp)
    (Z : Comp (T.Q.Xo j) T.Q.c) (x : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r) (P : Om Z →+* ℂ) : Prop :=
  ∀ (u : WeightFamilies.Wt D j) (F G' : T.R j),
    F ∈ sec (T.Q.Xo j) T.Q.c (wtA u) u.n → G' ∈ sec (T.Q.Xo j) T.Q.c (wtA u) u.n → Even u.n →
    valC hG (wtA u) u.n G' Z ≠ 0 →
    rdU (T.U j T.σ₀) F (κ Z) x = P (ReciprocityTheory.ChartRestriction.G.T0.ratio (Ω := Om Z) (valC hG (wtA u) u.n F Z)
      (valC hG (wtA u) u.n G' Z)) * rdU (T.U j T.σ₀) G' (κ Z) x
def RecogRgSt {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    {d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z)}
    (κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp)
    (yP : ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P)))
    (Z : Comp (T.Q.Xo j) T.Q.c) (R : RdData1 d Z ((T.U j T.σ₀).X (κ Z))) : Prop :=
  (∀ Z', CBase hG Z' (yP Z')) → ∀ (x : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r) (hx : x ∈ ((T.U j T.σ₀).X (κ Z)).dom) (P : Om Z →+* ℂ),
    P ∈ PT (Ω := Om Z) T.σ₀ → RatRg R x P → PtIs yP Z ((T.U j T.σ₀).un (κ Z) ⟨x, hx⟩) P
def GenDenseRgSt {j : ℕ}
    {d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z)}
    {Z : Comp (T.Q.Xo j) T.Q.c} {X : ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E D.R.r} (R : RdData1 d Z X) : Prop :=
  ∃ S : ℕ → Set (Frame X.Ψ D.R.r), (∀ n, IsClosed (S n) ∧ interior (S n) = ∅) ∧ X.dom \ genRg R ⊆ ⋃ n, S n
end Formalism.L2.Pj


