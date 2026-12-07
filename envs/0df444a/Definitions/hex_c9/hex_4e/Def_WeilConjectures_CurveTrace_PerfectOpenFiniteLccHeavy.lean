-- Prove2me | Definitions.hex_c9.hex_4e.Def_WeilConjectures_CurveTrace_PerfectOpenFiniteLccHeavy
-- name    : WeilConjectures_CurveTrace_PerfectOpenFiniteLccHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:50.650314+00:00
-- url     : https://prove2.me/theorems/c94ebab7-9b8a-55d1-a273-e971d54da5d0
-- title:
--   Finiteness for the middle term of the trace sequence on an open
-- statement:
--   For a proper smooth curve, $i:Z\to X$ closed with $Z$ finite over $k$, a trivializing cover $\pi$ of a sheaf $L$ on $X\setminus Z$ killed by $n$ invertible: $H^q(X,j_!\pi_*\pi^{*}L)$ is finite (`finite_open_trace_middle`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.9 (tag 03SD): the statements of Situation 83.1 for $j_!G$, $G$ finite locally constant on a connected open, p. 155. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_62.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFiniteLcc
import Definitions.hex_a6.hex_7b.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBounds
import Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
import Theorems.hex_34.hex_a3.Thm_WeilConjectures_CurveTrace_TrivializingCover_nsmul_id_coeff
import Definitions.hex_fe.hex_62.Def_WeilConjectures_CurveTrace_LccShriekTransportHeavy2
import Definitions.hex_aa.hex_4c.Def_WeilConjectures_CurveTrace_PerfectCompactFinitePushHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness for the middle term of the trace sequence on an open -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

include c in

theorem finite_open_trace_middle {L : SmallEtaleAbelianSheaf (openCompl i).toScheme}
    (T : TrivializingCover L) (n : ℕ) (hn : (n : k) ≠ 0) (hnL : n • 𝟙 L = 0) (q : ℕ) :
    Finite (((shriek (jCompl i)).obj
      ((smallEtalePushforward T.π).obj ((smallEtalePullback T.π).obj L))).H q) := by
  have : IsFinite T.π := T.finite
  have : AlgebraicGeometry.Etale T.π := T.etale
  have : Surjective T.π := T.surjective
  have : ConnectedSpace T.U' := T.connected
  have : Nonempty (openCompl i).toScheme :=
    ⟨T.π (Classical.choice (inferInstance : Nonempty T.U'))⟩
  have : IsIntegral (openCompl i).toScheme := isIntegral_of_isOpenImmersion (jCompl i)
  have : SmoothOfRelativeDimension 1 (T.π ≫ jCompl i ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1)) _)
  have : IsIntegral T.U' := integral_of_connected_smooth_curve (T.π ≫ jCompl i ≫ c)
  obtain ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hf, B, b, hb, hba, hbd⟩ :=
    WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover c (jCompl i) T.π
  have := hC
  have := hd
  have := hs
  have := ha
  have := hf
  have := hb
  have := hbd
  have hcart := CurveExtension.compactified_isPullback T.π a (jCompl i) f haf
  have : Finite (ToType T.M) := T.finiteM
  have hM : ∀ m : ToType T.M, n • m = 0 := by
    intro m
    have h := congrArg (fun f : T.M ⟶ T.M => f.hom m) ((WeilConjectures.CurveTrace.TrivializingCover.nsmul_id_coeff T) hnL)
    simpa using h
  have hbound : Set.range a = (Set.range b)ᶜ := by rw [hba, compl_compl]
  have := finite_H_shriek_constant d b a hbound n hn T.M hM q
  let e := (shriek (jCompl i)).mapIso ((smallEtalePushforward T.π).mapIso T.iso) ≪≫
    compactFinitePushIso T.π a (jCompl i) f i (openCompl_cover i) hcart T.M
  exact ((hIso e q).trans (HFiniteEquiv f _ q)).toEquiv.finite_iff.2 this

end WeilConjectures.CurveTrace


