-- Prove2me | Definitions.hex_0f.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupNormFromNet
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupNormFromNet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:34.619148+00:00
-- url     : https://prove2.me/theorems/0ff0efa7-1e6a-5744-8dd8-6d87165c398a
-- title:
--   Sup Norm From Net
-- statement:
--   Definitions and structural lemmas for Sup Norm From Net, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SupNormFromNet.lean

import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def netNorm (U : Unf Xo c σ r) (la : ∀ k, Wt (U.X k).Ψ r) (NN : Finset (FPt U.X)) (P : FDSec U.X) : ℝ :=
  Real.sqrt ((NN.card : ℝ)⁻¹ * ∑ p ∈ NN, ((U.X p.1).pnorm (la p.1) (P p.1) p.2) ^ 2)
def NnOf (U : Unf Xo c σ r) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (NN : Finset (FPt U.X)) (f : Rul Xo c) : ℝ :=
  dmet n (Module.finrank ℚ E / 2) r * netNorm U (laU U a n) NN (rdU U f)
def IsNet (U : Unf Xo c σ r) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (NN : Finset (FPt U.X)) : Prop :=
  NN.Nonempty ∧ ∀ P ∈ holSub U.X (laU U a n),
    supN U.X (laU U a n) P ≤ 4 * Real.sqrt NN.card * netNorm U (laU U a n) NN P
def NetExistsSt : Prop :=
  ∃ Cn : ℝ, ∀ (D : D7) (T : Top D) (_h : LawsP T) (large₂ : SizeData₂ D) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j)
    (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → SupBoundPageRows D large₂ ka →
    ∃ NN : Finset (FPt (T.U j σ).X), IsNet (T.U j σ) (wtA ka) ka.n NN ∧
      Real.log (16 * NN.card) ≤ Cn * Zb D large₂ ^ 3
def AlgInjAtSt : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ),
    GoodEmb T.Q.c σ → ∀ (m : ℕ) (f : Fin m → T.C j ka),
      LinearIndependent T.Q.c.F f → LinearIndependent ℂ (fun i => rdU (T.U j σ) (f i : T.R j))
def NnLawsSt : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ),
    GoodEmb T.Q.c σ → ∀ NN : Finset (FPt (T.U j σ).X), IsNet (T.U j σ) (wtA ka) ka.n NN →
    (∀ f ∈ T.C j ka, 0 ≤ NnOf (T.U j σ) (wtA ka) ka.n NN f) ∧
    (∀ f ∈ T.C j ka, NnOf (T.U j σ) (wtA ka) ka.n NN f = 0 → f = 0) ∧
    (∀ (x : T.Q.c.F), ∀ f ∈ T.C j ka,
      NnOf (T.U j σ) (wtA ka) ka.n NN (x • f) = ‖σ x‖ * NnOf (T.U j σ) (wtA ka) ka.n NN f) ∧
    (∀ f ∈ T.C j ka, ∀ g ∈ T.C j ka,
      NnOf (T.U j σ) (wtA ka) ka.n NN (f + g) ≤
        NnOf (T.U j σ) (wtA ka) ka.n NN f + NnOf (T.U j σ) (wtA ka) ka.n NN g) ∧
    (∀ f ∈ T.C j ka, NnOf (T.U j σ) (wtA ka) ka.n NN f ≤ supNU (T.U j σ) (wtA ka) ka.n f)
def SupNormFromNet : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ),
    GoodEmb T.Q.c σ → ∀ NN : Finset (FPt (T.U j σ).X), IsNet (T.U j σ) (wtA ka) ka.n NN →
    ∀ f ∈ T.C j ka, supNU (T.U j σ) (wtA ka) ka.n f ^ 2 ≤ 16 * NN.card * NnOf (T.U j σ) (wtA ka) ka.n NN f ^ 2
def LogDFromNetSt : Prop :=
  AlgInjAtSt →
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ),
    GoodEmb T.Q.c σ → ∀ NN : Finset (FPt (T.U j σ).X), IsNet (T.U j σ) (wtA ka) ka.n NN →
    Module.finrank T.Q.c.F (T.C j ka) ≤ NN.card
def HermFromNetSt : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j)
    (NN : ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → Finset (FPt (T.U j σ).X)),
    (∀ σ (hσ : GoodEmb T.Q.c σ), IsNet (T.U j σ) (wtA ka) ka.n (NN σ hσ)) →
    ∃ (dH : ℕ) (Hm : Formalism.MainNotions.Gaps.SizeBoundsAlt.Herm
        (fun σ (f : T.C j ka) => NnOf (T.U j (goodOf T.Q.c σ)) (wtA ka) ka.n
          (NN (goodOf T.Q.c σ) (goodEmb_goodOf T.Q.c σ)) (f : T.R j)) dH), Hm.Conj
end ReciprocityTheory.ChartRestriction.G.PullbackSections


