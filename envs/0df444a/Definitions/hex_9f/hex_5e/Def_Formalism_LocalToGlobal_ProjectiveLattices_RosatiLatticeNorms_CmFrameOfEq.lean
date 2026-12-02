-- Prove2me | Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T11:08:09.878868+00:00
-- url     : https://prove2.me/theorems/9f5eb202-0e06-5588-afda-42c3ef9f6a73
-- title:
--   Cm Frame Of Eq
-- statement:
--   Definitions and structural lemmas for Cm Frame Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean

import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.abelian₂
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {D : D7}
open Classical in

def LamTieSt (T : Formalism.L2.Pj.Core D) (h : LawsCore T) (j : ℕ) (w : WeightFamilies.Wt D j) (La : ℝ) (aMax : ℕ) : Prop :=
  letI := T.Q.H.starRing
  ∀ (k : (T.U j T.σ₀).Comp) (x₀ : ((T.U j T.σ₀).X k).dom) (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q)
    (L : LamLetters o) (σ₁ : o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀) (y : FrPt (T.Q.Xo j) T.Q.c o.K₁)
    (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)), LamPtClauses T j La k x₀ o L σ₁ y eY →
    ∀ F : (recB h).Cusp j w, F ∈ (recB h).Mlat j w → F ≠ 0 → rdU (T.U j T.σ₀) F.1 k x₀.1 ≠ 0 →
    ∃ (a : ∀ b, Fin (L.m b) → ℕ) (G : MvPolynomial (FrVar L.m) o.K₁), G ≠ 0 ∧ (∑ b, ∑ i, a b i) ≤ aMax ∧
      (∀ p, Step5Loc L.e o.Tl.dual o.LamL L.ℓ L.U G w.n p) ∧
      ∀ σ : o.K₁ →+* ℂ, Step5Arch L.e o.Tl.dual o.LamL L.ℓ L.U G a w.n La
        ((recB h).supN j w (σ.comp (algebraMap T.Q.c.F o.K₁)) F) σ
def laOf {T : Formalism.L2.Pj.Core D} {j : ℕ} (Xx : (T.U j T.σ₀).Comp → DataX D.host.E D.R.r) (M wf : ℝ)
    (k : (T.U j T.σ₀).Comp) : ℝ :=
  frameBasisRadius D.R.r (Xx k).p0 (fdeg D.host.E) (dE D.host.E) (Real.sqrt (epStar M (fdeg D.host.E) wf (Xx k).k0))
    (3 * frameRadius wf D.R.r / 5)
end Formalism.L2.Pj.abelian₂


