-- Prove2me | Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:24:32.50555+00:00
-- url     : https://prove2.me/theorems/487ec6aa-3e3d-5c97-90d1-3b30d44a3629
-- title:
--   Res Ch Prime
-- statement:
--   Definitions and structural lemmas for Res Ch Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ResChPrime.lean

import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} (Q : Par D)
structure In66 : Type 1 where
  P : ModuliIntegralCharts.Prov D
  dat : ℕ → P.Dat
  Tw : ∀ j p, PointsOfFlagModel.Tower p (Q.Xo j) Q.c
  rel : ∀ j p, (P.loc (dat j) p).Pt (P.loc (dat j) p).YY → PointsOfFlagModel.Pt (Tw j p) .yy → Prop
namespace In66
variable {Q} (G : In66 Q)
abbrev PY (j p : ℕ) : Type := (G.P.loc (G.dat j) p).Pt (G.P.loc (G.dat j) p).YY
def PinDat : Prop := ∀ j, 1 ≤ j → j < D.R.m → G.P.rk (G.dat j) = D.R.r ∧ G.P.jj (G.dat j) = (D.R.sigW j).1
def PinTower : Prop := ∀ j, 1 ≤ j → j < D.R.m → ∀ p, p.Prime → PointsOfFlagModel.TowerAt (G.Tw j p)
def IsAlgPt (j : ℕ) (la : HeightOneSpectrum (𝓞 Q.c.F)) (z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy) : Prop :=
  ∃ (T : CDVR) (io : Q.c.F →+* T.Fr) (e : ℕ) (y : IntFr (Q.Xo j) Q.c T io), OverLa la T.V io e ∧
    algCls (Q.Xo j) Q.c T io y ∧ LiesOverBaseChange la (G.Tw j (WeightAlgebra.resCh la)) T io y z
def HasData : Prop := ∀ j, 1 ≤ j → j < D.R.m → ∀ la z, G.IsAlgPt j la z →
  Nonempty (DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1)
def PinPts : Prop := ∀ j, 1 ≤ j → j < D.R.m → ∀ la z, G.IsAlgPt j la z →
  (∃ η, G.rel j _ η z) ∧ ∀ η, G.rel j _ η z → (G.P.loc (G.dat j) _).fld η = PointsOfFlagModel.fld z
def PinLat : Prop := ∀ j, 1 ≤ j → j < D.R.m → ∀ la z, G.IsAlgPt j la z → ∀ η, G.rel j _ η z →
  ∀ A : DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1,
    ∃ e : (G.P.loc (G.dat j) _).Ylat η ≃ₗ[𝓞 D.host.E] A.Ylat,
      ∀ a b, A.beta (e a) (e b) = (G.P.loc (G.dat j) _).be η a b
def BaseChange : Prop := ∀ j, 1 ≤ j → j < D.R.m →
  ∀ (la : HeightOneSpectrum (𝓞 Q.c.F)) (T : CDVR) (io : Q.c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
    ∀ y : IntFr (Q.Xo j) Q.c T io, algCls (Q.Xo j) Q.c T io y →
      ∃ z, LiesOverBaseChange la (G.Tw j (WeightAlgebra.resCh la)) T io y z
def lies (j : ℕ) (la : HeightOneSpectrum (𝓞 Q.c.F)) (T : CDVR) (io : Q.c.F →+* T.Fr)
    (y : IntFr (Q.Xo j) Q.c T io) (η : G.PY j (WeightAlgebra.resCh la)) : Prop :=
  j < D.R.m → ∃ z, G.rel j (WeightAlgebra.resCh la) η z ∧ LiesOverBaseChange la (G.Tw j (WeightAlgebra.resCh la)) T io y z
end In66
variable {Q}
end Formalism.L2.Pj


