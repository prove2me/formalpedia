-- Prove2me | Definitions.hex_47.hex_78.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_PolyFr
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_PolyFr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:52.357107+00:00
-- url     : https://prove2.me/theorems/4778d0c7-8344-5be4-a7ee-55b359523f87
-- title:
--   Poly Fr
-- statement:
--   Definitions and structural lemmas for Poly Fr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/ArcWitnessExistence/PolyFr.lean

import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_b1.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
variable {D : D7}
def aAbs {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ :=
  ∑ τ, ((∑ i, w.aP τ i) + ∑ i, w.aM τ i)
def aDeg (T : Core D) {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ :=
  ∑ τ : D.host.E →+* ℂ, ∑ i : Fin ((T.Q.Dw j).mult τ), wtA w (τ, i)
def PolyFrStatement (T : Core D) : Prop :=
  LawsCore T → ∀ (j : ℕ), InR D j → AllTest (T.Q.Xo j) T.Q.c → ∀ (w : WeightFamilies.Wt D j) (K₁ : Type) [Field K₁] [Algebra T.Q.c.F K₁]
    (d : ArcDatumAt T j K₁) (F : T.R j), F ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n →
    ∃ P : MvPolynomial (ArcLt (T.Q.Dw j)) (LaurentSeries K₁),
      algebraMap _ (ArcS (T.Q.Dw j) K₁) P = evR (T.Q.Xo j) T.Q.c F d.yF ∧ P.IsHomogeneous (aDeg T w)
end Formalism.L2.Pj.QAt


