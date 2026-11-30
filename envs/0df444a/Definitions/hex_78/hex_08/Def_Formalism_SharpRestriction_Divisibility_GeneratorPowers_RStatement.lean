-- Prove2me | Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:07.364144+00:00
-- url     : https://prove2.me/theorems/7808f784-9838-5b8b-8ae6-ad1f14e064aa
-- title:
--   RStatement
-- statement:
--   Definitions and structural lemmas for RStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RStatement.lean

import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
variable {D : D7}
open Classical in

def clOf {j : ℕ} (wL : WeightFamilies.Wt D j) {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if ((D.host.QS : ℕ) : 𝓞 K) ∈ la.asIdeal then (padicValNat (ringChar (𝓞 K ⧸ la.asIdeal)) D.host.QS : ℝ) * (c2 D wL : ℝ)
  else if ((D.host.q : ℕ) : 𝓞 K) ∈ la.asIdeal ∨ ((D.host.d : ℕ) : 𝓞 K) ∈ la.asIdeal then (cHalf wL : ℝ)
  else 0
def RStatement : Prop :=
  ∀ (L : SizeData₂ D) (P : ParameterChoice' D L) (Tp : ParamsT D L P) (hK : DV.KapDef D) (T : Top D) (h : LawsP T)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (nuWW : ℕ → HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    (j : ℕ) (hj : InR D j) (RR PP qmin : ℝ),
    j < D.R.m →
    (letI := T.Q.H.starRing; IntChartEx (T.Q.Xo j) T.Q.c) →
    (T.Q.l.M : ℕ) = D.host.g 0 * D.host.g 1 →
    D.host.rdE ^ 2 / (4 * D.R.f) ≤ RR →
    ((2 * D.R.f * D.R.m : ℕ) : ℝ) ^ 3 ≤ PP →
    0 < qmin → qmin ≤ ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) →
    (WeightAlgebra.DF (lR Tp hK j) : ℝ) * 2 * Real.sqrt ((2 * D.R.f * D.R.m : ℕ) : ℝ) < ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) →
    4 * WeightAlgebra.DF (lR Tp hK j) + 4 ≤ D.host.g 0 * D.host.g 1 →
    ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)),
    (∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
    ∀ (y : (recPJ h j hj).Pt la) (T' : CDVR) (io : T.Q.c.F →+* T'.Fr) (e : ℕ) (_ : OverLa la T'.V io e)
      (z : IntFr (T.Q.Xo j) T.Q.c T' io) (_ : z.IsAlg) (eta : T.G.PY j (WeightAlgebra.resCh la)) (_ : T.G.lies j la T' io z eta),
      (show T.PtA j la from y).1 = profI (T.Q.Xo j) T.Q.c (T.G.PY j (WeightAlgebra.resCh la)) e z eta →
      (recPJ h j hj).depth (runOf Tp hK (recB h.toLawsCore) hinj EX nuWW j).S.sW (lR Tp hK j) la y ≤
        (letI := T.Q.H.starRing; nuLoc z e T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn) +
          (((ramOverZ la : ℝ) * clOf (lR Tp hK j) la +
            RR * PP * (WeightAlgebra.DF (lR Tp hK j) : ℝ) ^ 2 / qmin * (recPJ h j hj).phiC la y : ℝ) : EReal)
end Formalism.MainNotions.ModuliIntegralCharts.H1


